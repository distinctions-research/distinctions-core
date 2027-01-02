#!/usr/bin/env python3
"""Build and query source maps for the Distinctions Lean library.

No network access, Lean installation or third-party Python packages are required.
Line numbers refer to the declaration keyword, counted from one.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter, deque
from dataclasses import dataclass
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "distinctions-lean"
MAP = ROOT / "maps" / "lean"
BASE = "Distinctions"
KINDS = "theorem|lemma|def|abbrev|opaque|structure|class|inductive"
PREFIX = r"(?:@\[[^\]]*\]\s*|(?:private|protected|noncomputable|partial|unsafe)\s+)*"
DECL = re.compile(rf"({PREFIX})({KINDS})\s+([^\s(:{{\[]+)")
BLOCK = re.compile(r"(?:noncomputable\s+)?(namespace|section|end)(?:\s+(\S+))?$")
IMPORT = re.compile(r"import\s+(\S+)$")


@dataclass(frozen=True)
class Decl:
    module: str
    line: int
    name: str
    kind: str
    access: str


def source_lines(text: str):
    """Remove line comments, nested block comments and strings, preserving lines."""
    depth = 0
    quoted = False
    for n, line in enumerate(text.splitlines(), 1):
        # Most lines need no lexical processing.
        if not depth and not quoted and not any(x in line for x in ('--', '/-', '"')):
            yield n, line.strip()
            continue
        buf, i = [], 0
        while i < len(line):
            pair = line[i:i + 2]
            if quoted:
                if line[i] == '"':
                    quoted = False
                elif line[i] == "\\":
                    i += 1
            elif pair == "/-":
                depth += 1
                buf.append(" ")
                i += 1
            elif depth:
                if pair == "-/":
                    depth -= 1
                    i += 1
            elif pair == "--":
                break
            elif line[i] == '"':
                quoted = True
                buf.append(" ")
            else:
                buf.append(line[i])
            i += 1
        yield n, "".join(buf).strip()
    if depth or quoted:
        raise ValueError("unclosed comment or string")


def scan(module: str, text: str):
    """Parse the line-oriented command style of the library, not arbitrary Lean."""
    imports, declarations, scopes = set(), [], []
    for n, code in source_lines(text):
        if not code:
            continue
        if m := IMPORT.fullmatch(code):
            imports.add(m[1])
        elif code.startswith("import "):
            raise ValueError(f"{module}:{n} unsupported import {code!r}")
        elif m := BLOCK.fullmatch(code):
            kind, label = m.groups()
            if kind != "end":
                scopes.append((kind, label))
            else:
                if not scopes or scopes[-1][1] != label:
                    raise ValueError(f"{module}:{n} unmatched {code!r}, open {scopes!r}")
                scopes.pop()
        elif m := DECL.match(code):
            mods, kind, key = m.groups()
            ns = [label for cmd, label in scopes if cmd == "namespace"]
            name = key[7:] if key.startswith("_root_.") else ".".join(ns + [key])
            access = next((v for v in ("private", "protected") if v in mods.split()), "public")
            declarations.append(Decl(module, n, name, kind, access))
        elif re.match(rf"{PREFIX}(?:{KINDS})\b", code):
            raise ValueError(f"{module}:{n} unsupported declaration {code!r}")
    if any(kind == "namespace" or label for kind, label in scopes):
        raise ValueError(f"{module} unclosed scopes {scopes!r}")
    return imports, declarations


def read_library():
    paths, imports, declarations = {}, {}, []
    for p in [LIB / (BASE + ".lean"), *sorted((LIB / BASE).rglob("*.lean"))]:
        module = ".".join(p.relative_to(LIB).with_suffix("").parts)
        paths[module] = p.relative_to(ROOT).as_posix()
        imports[module], names = scan(module, p.read_text(encoding="utf-8"))
        declarations.extend(names)
    requires, users = {}, {m: set() for m in paths}
    for m, packages in imports.items():
        requires[m] = {v for v in packages if v == BASE or v.startswith(BASE + ".")}
        for v in requires[m]:
            if v not in paths:
                raise ValueError(f"{m} imports missing module {v}")
            users[v].add(m)
    missing = set(paths).difference(walk(requires, BASE))
    if missing:
        raise ValueError(f"unreachable from {BASE}: {sorted(missing)}")
    dupes = [key for key, n in Counter(d.name for d in declarations).items() if n > 1]
    if dupes:
        raise ValueError(f"Disambiguate source names before indexing: {dupes}")
    return paths, requires, users, declarations


def walk(graph, start):
    """Breadth-first predecessor tree with deterministic tie-breaking."""
    pred, todo = {start: None}, deque([start])
    while todo:
        u = todo.popleft()
        for v in sorted(graph[u]):
            if v not in pred:
                pred[v] = u
                todo.append(v)
    return pred


def fingerprint(paths):
    """Bind the proof graph to the full input set, ignoring checkout line endings."""
    digest = hashlib.sha256()
    files = [ROOT / p for p in paths.values()]
    files += [LIB / f for f in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")]
    for p in sorted(files):
        digest.update(p.relative_to(ROOT).as_posix().encode() + b"\0")
        digest.update(p.read_text(encoding="utf-8").encode() + b"\0")
    return digest.hexdigest()


def proof_data(lines, paths, declarations):
    """Project direct and helper-mediated theorem references onto source names."""
    names = {(d.module, d.name) for d in declarations if d.kind in ("theorem", "lemma")}
    refs, visible = {}, {}
    for line in lines:
        module, key, kernel, used = json.loads(line)
        if kernel in refs:
            raise ValueError(f"duplicate kernel name {kernel}")
        refs[kernel] = used
        if (module, key) in names:
            visible[kernel] = key
    missing = {k for _, k in names}.difference(visible.values())
    if missing or len(names) != len(visible):
        raise ValueError(f"source and kernel name mismatch ({len(names)}, {len(visible)}): {sorted(missing)}")
    table = {}
    for kernel, key in sorted(visible.items(), key=lambda kv: kv[1]):
        direct, indirect, seen = set(), set(), set()
        todo = list(refs[kernel])
        direct.update(visible[v] for v in todo if v in visible)
        while todo:
            v = todo.pop()
            if v in seen:
                continue
            seen.add(v)
            if v in visible:
                indirect.add(visible[v])
            else:
                # Follow only theorem auxiliaries, stopping at any named source theorem.
                todo.extend(refs[v])
        table[key] = {"direct": sorted(direct), "via_helpers": sorted(indirect - direct)}
    return {"inputs_sha256": fingerprint(paths), "kernel_theorem_count": len(refs), "theorems": table}


def proof_text(data):
    # One row per theorem keeps diffs small while preserving a plain JSON object.
    def dump(obj):
        return json.dumps(obj, ensure_ascii=False)

    entries = ",\n".join("    " + dump(k) + ": " + dump(v) for k, v in data["theorems"].items())
    return ('{\n  "inputs_sha256": ' + dump(data["inputs_sha256"]) +
            ',\n  "kernel_theorem_count": ' + str(data["kernel_theorem_count"]) +
            ',\n  "theorems": {\n' + entries + '\n  }\n}\n')


def validate_graph(data, requires, declarations):
    """Every proof edge must stay in the same module or point to a prerequisite."""
    source = {d.name: d.module for d in declarations if d.kind in ("theorem", "lemma")}
    refs = data["theorems"]
    if list(refs) != sorted(source):
        raise ValueError("Stale or unsorted theorem inventory in proofs.json")
    if data["kernel_theorem_count"] < len(refs):
        raise ValueError("Fewer kernel theorems than source theorems")
    reachable = {m: walk(requires, m) for m in requires}
    for key, row in refs.items():
        direct, via = row["direct"], row["via_helpers"]
        if direct != sorted(set(direct)) or via != sorted(set(via).difference(direct)):
            raise ValueError(f"Duplicate or unsorted theorem references in {key}")
        for target in direct + via:
            if target == key or source.get(target) not in reachable[source[key]]:
                raise ValueError(f"Impossible theorem reference from {key} to {target}")


def load_graph(paths, declarations, refresh):
    if refresh:
        return proof_data(sys.stdin, paths, declarations)
    path = MAP / "proofs.json"
    if not path.is_file():
        raise ValueError("Missing proof graph. Rebuild Lean and run --kernel with LeanProofs.lean.")
    data = json.loads(path.read_text(encoding="utf-8"))
    if data["inputs_sha256"] != fingerprint(paths):
        raise ValueError("Sources changed. Rebuild Lean and run --kernel with LeanProofs.lean.")
    return data


def tsv(header, rows):
    return "".join("\t".join(map(str, row)) + "\n" for row in [header, *rows])


def tables(paths, requires, users, declarations):
    totals = Counter(d.module for d in declarations if d.kind in ("theorem", "lemma"))
    names = ("name", "kind", "access", "module", "path", "line")
    decls = ((d.name, d.kind, d.access, d.module, paths[d.module], d.line)
             for d in sorted(declarations, key=lambda x: (x.name, x.module, x.line)))
    headings = ("module", "path", "theorems", "imports", "imported_by")
    modules = ((m, p, totals[m], " ".join(sorted(requires[m])), " ".join(sorted(users[m])))
               for m, p in sorted(paths.items()))
    topics = ((name, question, method, path, n)
              for _, _, _, question, method, name, path, n in route_rows(paths, declarations))
    return {"declarations.tsv": tsv(names, decls), "modules.tsv": tsv(headings, modules),
            "methods.tsv": tsv(("name", "question", "technique", "path", "line"), topics)}


def resolve(term, options):
    """Allow exact names or unambiguous suffixes, with a useful ambiguity message."""
    if term in options:
        return term
    choices = sorted(x for x in options if x.endswith("." + term))
    if len(choices) == 1:
        return choices[0]
    if not choices:
        raise ValueError(f"No match for {term}. Try --find with a shorter substring.")
    raise ValueError(f"Ambiguous name {term}. Use one of {', '.join(choices)}")


def neighbors(graph, key, reverse):
    if reverse:
        return sorted(k for k, vals in graph.items() if key in vals)
    return sorted(graph[key])


def route(graph, start, end):
    source, target = resolve(start, graph), resolve(end, graph)
    tree = walk(graph, source)
    if target not in tree:
        raise ValueError(f"No directed path from {source} to {target}")
    result = []
    while target is not None:
        result.append(target)
        target = tree[target]
    return list(reversed(result))


# Each route points to a public result. The generator checks names and locations.
ROUTES = {
    "When does a finite experiment give the whole story?": [
        ("Observer.RallySize", "ordinary", "How many sites suffice to match every observation through a deadline?", "Copy the backward cone. Recover all source bits with a sweep and test a single isolated bit."),
        ("Observer.RallySize", "reversible", "How small a world can reproduce one reversible experiment?", "Copy a middle slice and rewind the decisions. Two outward probes obstruct shorter periods."),
        ("Observer.RallyOddWaveSharp", "sharp", "Can one wave force the bound at every deadline?", "Read a neighbor by differencing toggles. Recover the middle interval one layer at a time."),
        ("Observer.RallyBlind", "blind", "How much changes if the ring must be ready before a private choice?", "Choose two possible sites that the shorter period identifies and shift them into view."),
        ("Observer.RallyBlind", "three_sites", "Can a fair coin expose a three-site imitation?", "Score the four pairs of world and direction and force a match on one direction."),
        ("Observer.RallyChoices", "minimax", "What are the best odds of detecting a finite ring?", "Run one reversible shift per binary coordinate of a private setting. Only one codeword can match."),
        ("Observer.RallyCarriers", "fair_side", "Why can a random side keep three quarters of a sign?", "Sum the squared integer amplitudes over both positions and average the mixed input."),
        ("Observer.RallyFormation", "formation", "When must a box contain at least one failed transaction?", "Combine the one-site overlap, endpoint independence and an envelope for exceptional samples."),
        ("Observer.RallyGasRuns", "return_law", "How often do the same two bodies meet again?", "Propagate two readers along the two crossing trails and count with Fibonacci numbers."),
        ("Observer.RallyGasMean", "mean_certificate", "How many further reunions can the first pair expect?", "Telescope a quadratic expression in consecutive Fibonacci numbers and bound the remainder."),
        ("Observer.RallyTransferStrip", "working_count", "How often is the departing pair a working reader?", "Permute the visitors through a fixed strip and count the successful exits."),
        ("Observer.RallyTransferAncestry", "successor_posterior", "Does a working successor tell us who its parent was?", "Reverse every history compatible with a specified exit pair and count the six-encounter relays."),
        ("Observer.RallyTransferTurn", "route_rates", "Can a relay turn through earlier departures and keep working?", "Propagate the conditional key distribution across the moving cut."),
        ("Observer.RallyTransferRoots", "accounting", "How many working pairs do the different parents account for?", "Multiply the density of roots by the expected number of working nodes."),
        ("Observer.RallyLostThird", "reversal", "Can the next reunion become less likely after repair?", "Condition on three returns and restored channels, then count the hidden mark values."),
        ("Observer.RallyLostReverse", "regeneration", "When does a full return restore the distribution of marks?", "Reverse complete histories and relabel the two low bits."),
        ("Observer.RallyLostMean", "means", "What controls the tail of a run of reunions?", "Use the finite transition recurrence and a geometric estimate on the residual."),
    ],
    "What can a record preserve?": [
        ("Core.FiniteProbInfo", "kl_map_le", "How much information survives a deterministic report?", "Apply log-sum on each fiber."),
        ("Forgetting.Conditional", "sufficient_iff", "When is the information loss zero?", "Check likelihood ratios within live fibers."),
        ("Records.Response", "response_rank_nullity", "How many hidden directions can be read?", "Split a linear map into its kernel and image."),
        ("Arrow.Cost", "cost_eq_zero_iff", "Which reversals cost nothing?", "Compare ordered edge laws using relative entropy."),
        ("Emergence.Information", "information_limit", "How does parity begin to carry information?", "Cancel first derivatives across placements."),
        ("Observer.Weight", "compressed_term", "When does a compressed operator commute with a record?", "Move the record projector through the encoder and decoder."),
        ("Scale.Chain", "path_bound", "Can local calibration errors accumulate?", "Transport each error by a contraction and sum the bounds."),
        ("Before.Repair", "few_bad_routes", "Can five detours tolerate two damaged inputs?", "Count the bad votes using injectivity."),
    ],
    "How do geometry and dimension follow from readout?": [
        ("Comparison.Representation", "comparison_iff", "When does a comparison admit an orthogonal model?", "Construct a cyclic space from a positive kernel."),
        ("Probe.FiniteCommuting", "finite_commuting", "Can one space reproduce both binary and remote outcomes?", "Represent subkernels by effects in finite rank."),
        ("Memory.Geometry", "geometry", "When do operational states form a ball?", "Combine boundary coverage with invariant coordinates."),
        ("Fresh.OneParameter", "one_parameter_diff", "Why is a continuous one-parameter group differentiable?", "Average near the identity and invert the average."),
        ("Marginals.Motion", "alpha_nonzero", "What forces the first marginal to depend on the other wire?", "Show that decoupled motion would preserve purity."),
        ("Intertwiner.OrbitSpan", "three_of_orbit", "How much motion must physically be available?", "Span conjugates of the available generator."),
        ("Dimension.Three", "dimension_three", "When does a skew intertwiner force dimension three?", "Prove the three-axis coordinate map is bijective."),
        ("Memory.Selection", "bit_or_three", "Which dimensions survive the reader test?", "Combine spectator control, a residual trace and the orbit argument."),
        ("Blind.Selection", "order_iff", "Can a joint test distinguish the order of locally invisible operations?", "Test commutation up to a phase on the binary fiber."),
        ("Blind.Minimax", "sharp_iff", "When can the weakest directional response attain its bound?", "Compare three basis measurements with the velocity budget."),
        ("Physics.Witness", "external_witness", "How does external prediction error constrain a Bell test?", "Use commutation of separate fragments and convert bias to error."),
    ],
    "What can move, and what does a return cost?": [
        ("Capacity.Reconstruction", "reconstruct_iff", "When is a balanced weight possible?", "Integrate gains along paths and check closed loops."),
        ("Cones.Serial", "serial_certainty", "How many steps buy certainty along a serial relay?", "Combine a per-stage constraint with an attaining allocation."),
        ("Front.Scaling", "scaled_circuit", "When must the limiting signal vanish?", "Propagate an exponential norm bound through ordered stages."),
        ("Observer.Horizon", "work_cone", "How can zero weighted work bound propagation?", "Combine commutator cuts with derivative bounds."),
        ("Closure.Ordered", "reciprocity", "When is a bilinear charge symmetric and positive?", "Swap terms in balanced triples."),
        ("Return.Charge", "half_meter", "How can a finite return meter be realized?", "Reduce damage to diagonal entries and test a scalar block."),
        ("Reverse.Return", "virial", "Which sign follows from a positive deficit?", "Compare the two terms in a virial identity."),
        ("Transport.Checks", "square", "Which endpoint factors cancel in a loop?", "Reassociate products without commuting them."),
        ("Work.Synthesis", "meter_iff", "When does a finite cosine spectrum have a unique meter?", "Separate frequencies by translation and integrate each mode."),
        ("Work.Clock", "perfect", "What does perfect depth identification with survival cost?", "Apply data processing to a labelled ensemble and its marginal."),
    ],
    "When must an apparatus carry a clock?": [
        ("Observer.ForcedClock", "forced_clock", "Can a task force a clock without asking for one?", "Combine the virtual output error with a single readout that separates all ages of one label."),
        ("Observer.ForcedClock", "width", "How much room does exact service through N steps require?", "Use positive failure at launch to count N + 1 independent orbit vectors."),
        ("Observer.ForcedClock", "first_hit_obstruction", "How soon must a finite apparatus expose a failure?", "Apply full support to the first D ages, then contradict the dimension bound."),
        ("Observer.ForcedClock", "unread_loss", "Does an unread retirement time erase the error floor?", "Pass the virtual test through a finite sum of rotating amplitudes and average over labels."),
        ("Observer.ForcedClock", "balanced_input", "Which one-call input condition is enough?", "Sum the increments before applying the common isometry."),
        ("Observer.VirtualTest", "stability", "What does the gap above minimum error measure?", "Complete separate squares on the common direction and on differences among labels."),
        ("Observer.VirtualTest", "record_cost", "Can a nearly optimal decoder keep a record of the label?", "Read the excess as a variance penalty plus a signed input correction."),
        ("Observer.AgeRecord", "residual_sq_eq", "How much of a state escapes the later span?", "Pull the span back along an isometry to the positive powers at launch."),
        ("Observer.AgeRecord", "age_readout", "How can one measurement read every permitted age?", "Construct a reverse Gram–Schmidt basis and use Parseval on the occupied span."),
        ("Observer.FirstHit", "mixture", "Which stopping laws come from a monitored return?", "Subtract consecutive survival norms in the orthogonal eigenvector expansion."),
        ("Observer.FirstHit", "all_ages", "Can a delayed first hit skip a positive age?", "One active mode survives at every finite step under the positive real part condition."),
        ("Observer.Retirement", "packet_tail", "What positive-age cost follows from a finite set of poles?", "Remove one pole with a two-output filter and telescope the energy."),
        ("Observer.Retirement", "geometric_attained", "When is the geometric loss bound sharp?", "Sum roots of unity to put all errors at multiples of the phase count."),
        ("Observer.Pace", "primitive_rigidity", "Which pace harmonic survives a primitive cycle?", "Force the low weights to vanish and propagate the slope by residue class."),
        ("Observer.Pace", "nonprimitive_example", "Can higher harmonics survive when the period is repeated?", "Support linear weights only on multiples of the chosen harmonic."),
    ],
    "What changes when the missed routes escape?": [
        ("Observer.Shutter", "missed_records_equal", "What can a hidden probe distinguish at perfect half transfer?", "Use the common stay vector to compare route-diagonal expectations."),
        ("Observer.Shutter", "mixed_zero_wrong_quarter", "How much motion is compatible with zero wrong moves?", "Positive dephasing forces each wrong route contribution to vanish separately."),
        ("Observer.Shutter", "dephased_wrong_lower", "How much dephased error does an ideal half transfer incur?", "Sum the missed-route bounds against the common stay vector."),
        ("Observer.Shutter", "optimal_attains", "Can the quarter cost be attained?", "Add one orthogonal direction to complete the four measurement vectors."),
        ("Observer.Shutter", "small_noise_construction", "What accuracy buys back a half transfer?", "Perturb the projection vectors while preserving orthogonality."),
    ],
    "Whose tests must survive the handoff?": [
        ("Observer.ProtectedReadout", "protected_cap", "Can global access undo a successor’s test?", "Derive componentwise commutation from three probability promises and isolate each missed route."),
        ("Observer.PreservedTest", "leakage_bound", "What does approximate preservation on definite inputs buy?", "Split the commutator into two orthogonal leakage terms and sum over all outcomes."),
        ("Observer.PreservedTest", "preserves_iff", "When can the present reader leave a sharp test unchanged?", "Examine forbidden outcomes on both definite sectors separately."),
        ("Observer.ThreeTests", "previous", "Can three future tests identify the preceding one?", "Use the inverse stroke relation to derive a third-order recurrence in a real algebra."),
        ("Observer.Successor", "live_of_eventual", "When do hypothetical repeated tests exclude a dark component?", "Preserve its inner product along the surviving orbit and use arbitrarily small survival."),
        ("Observer.Successor", "missed_zero", "Why can a third job eliminate a missed amplitude?", "Isolate a single route and show that its output lies in both a kernel and its orthogonal complement."),
        ("Observer.Forecast", "binary_bound", "How does timing overlap depend on actual error?", "Keep both complementary weights when applying Cauchy–Schwarz to the two output sectors."),
        ("Observer.Forecast", "binary_schedules", "When do N binary timing choices need 2^N dimensions?", "Use an exact separation witness for each pair to count orthogonal programs."),
    ],
    "How slowly must a missed route recover?": [
        ("Observer.ThreeRepair", "service", "Can ordinary jobs alone force slow repair?", "Use three consecutive readiness tests and measure the tail on the original route."),
        ("Observer.RepairLaw", "service", "Can two tests already force a long wait?", "Compare a wrong job with its delayed version and extract a contributing missed route."),
        ("Observer.RepairLaw", "finite_tail", "What if the error vanishes?", "Keep the horizon arbitrary in the finite survival inequality."),
        ("Observer.RepairLaw", "from_window", "When does a tail force a large truncated mean?", "Round the horizon down and use monotonicity of survival at earlier attempts."),
        ("Observer.ThreeRepair", "previous", "Must the output tests obey the same dynamics?", "Transport a signed combination as a symmetric form. Only the inputs obey the recurrence."),
        ("Observer.ThreeRepair", "finite", "How much does the third test cost in the error estimate?", "Price the three intertwining defects separately and reverse the stroke."),
        ("Observer.LocalRepair", "survival_identity", "Why does each alternating round count twice?", "Commute the compressed forward and reverse strokes and compare their norms."),
        ("Observer.Alternating", "paired_bound", "Why does the error grow with the square root of the round count?", "Sum removed amplitudes before moving either question through the output pairing."),
        ("Observer.Reflections", "grouped", "Can a rotation estimate exploit the actual input?", "Write the active component as a difference of successive rotations of a half-length vector."),
        ("Observer.RotationSum", "commutator_two", "How does differencing change a weighted rotation sum?", "Telescope each successive difference before summing the individual defects."),
        ("Observer.RepairTail", "survival_lower", "Does a large residual require a visible tail?", "Weight Bernoulli’s inequality by the residual in each sector before averaging."),
        ("Observer.RepairTail", "rotation_inverse", "What follows from the rotation amplitude comparison?", "Use the finite sine remainder and choose an integer order from the total error."),
        ("Observer.RepairFilter", "retained_upper", "How much signal survives equalizing two timings?", "Remove the direction of the difference and apply contractivity on its complement."),
        ("Observer.RepairFilter", "inverse_upper", "What repair rate can the proposed filters afford?", "Take the larger of the rates permitted by two separately specified error certificates."),
    ],
    "What if one unused connection is reversed?": [
        ("Observer.RawPairs", "killed", "Can a crossed miss change movement?", "The same difference must belong to two orthogonal output slots."),
        ("Observer.RawPairs", "count", "How many active pairs can fit?", "Sum all pair tests through each route and charge each weight equally."),
        ("Observer.RawService", "exact_limit", "Does perfect averaged service force equal thirds?", "Let the boundary loss approach zero before using the sharp pair count."),
        ("Observer.RawService", "lower", "How small can a moving score be with leakage?", "Carry every contrast through the launch average before minimizing the scalar product."),
        ("Observer.RawScore", "pair_tests_insufficient", "Where do pair tests give a false guarantee?", "Use weights seven, seven and one in fifteenths and test the missing contrast."),
        ("Observer.RawScore", "gram_guarantee_iff", "When is the score guaranteed to beat one sixteenth?", "Reduce the Gram inequality to a dispersion bound and exhibit the equality triple."),
    ],
    "What can a frequency comparison distinguish?": [
        ("Observer.ToneExchange", "detailed_balance_iff", "Which sign ratios survive all fundamental exchanges?", "Propagate the resonance identity without dividing by the smaller power."),
        ("Observer.ToneExchange", "pure_of_pace_exchange", "Can one exchange force a common orientation?", "Combine the two pace equations with one witnessed imbalance and a resonant triple."),
        ("Observer.ToneExchange", "two_tone_exchange_iff", "Can all three sockets use the same pulse?", "Evaluate the imaginary response of two tones at a quarter turn."),
        ("Observer.ToneExchange", "seven_phase_filter", "How can the central frequency be isolated?", "Average seven roots of unity on the specified interval of harmonics."),
        ("Observer.ToneExchange", "seven_necessary", "Can a shorter weighted phase rule do the same job?", "Propagate consecutive zero moments to contradict normalization."),
    ],
    "How much does an unknown pairing cost?": [
        ("Observer.Pairing", "overlap_eq", "What sets the overlap of two Bell strings?", "Count labelings that stay constant on each cycle of the relative permutation."),
        ("Observer.MatchingSpan", "span_bound", "How many independent Bell vectors fit around a matching?", "Replace one matrix unit by equality and count terms supported on the changed sites."),
        ("Observer.MatchingRate", "cover_iff_span", "Which lists of partners have subexponential span?", "Use Hamming covers at every fixed positive relative radius and bound the binomial sum."),
        ("Observer.MatchingCriterion", "entropy_iff_cover", "When is every mixture of matched Bell strings low in entropy?", "Bound packing by purity and bound spectral entropy by the exact span."),
        ("Observer.MatchingCriterion", "entropy_iff_span", "Must a mixture with little entropy fit a small space?", "For Bell pairings, require a uniform entropy rate bound over all weights. It controls the exact span."),
        ("Observer.MatchingCriterion", "entropy_iff_collision", "Can uniform laws detect a worst-case entropy rate?", "Test every nonempty subfamily using its uniform purity."),
        ("Observer.MixedSource", "grid_packing", "How can checkpoint spaces for different ages fit together?", "Reserve a common rate margin on a finite grid and charge the intervening children."),
        ("Observer.FlagReadout", "residual_bound", "What weight remains after reading symmetric flags?", "Bound complete positive bilinear readouts on the real ensemble and compare with coordinate readout."),
    ],
    "Can a delivery train the next reader?": [
        ("Observer.SustainCohort", "sustain", "Can one population pay, replace its members and keep serving?", "Follow every charged and spent draw, including unchanged counts, through launch and turnover."),
        ("Observer.SustainWindow", "billion", "Can work continue after every original reader leaves?", "Combine the same-run bound and the rounded risk certificate."),
        ("Observer.SustainWindow", "billion_sales", "How much work must the successors have done?", "Subtract the maximum possible credit at turnover from the remaining tolls."),
        ("Observer.SustainTail", "population", "How much capital buys a start from disorder?", "Contract the reciprocal of a shifted square until a sign first reaches fifteen sixteenths."),
        ("Observer.SustainDuration", "insolvency", "Can initial profits conceal inevitable insolvency?", "Price the squared alignment and stop at the first unpaid settlement."),
        ("Observer.SustainTariff", "residual", "What is a common sign worth in the bank?", "Complete a square around the exact noncentral drift zero."),
        ("Observer.SustainSupply", "recycled", "Can a finite stock of charges pay forever?", "Combine three times the remaining charge with the reserve."),
        ("Observer.SustainSupply", "replenish", "How many charges must cross the boundary?", "Cancel the receipts against the change in fuel."),
        ("Observer.SustainJoint", "joint", "Do turnover and income refer to the same population?", "Reorder the weighted draws and compare their averages on arbitrary tests."),
        ("Observer.SustainGate", "carry_twice", "Can an exchange train a reader and move unknown jobs reversibly?", "Track the sign seen by the inverse probe and swap the two jobs."),
        ("Observer.SustainBridge", "blind_budget", "Can blind routing cover the toll?", "Sum the guessing budget over the four equiprobable addresses."),
        ("Observer.SustainSupply", "same_reports", "Can aligned and disordered readers give the same raw reports?", "Change variables by the inverse bit mask."),
        ("Observer.SustainBridge", "gate_kernel", "Do private axes or pilot assignments change the count process?", "Project each physical transition to its count and receipt before averaging."),
        ("Observer.SustainCoverage", "all_replaced", "When will every launch occupant have left?", "Bound the expected number of remaining originals conditional on each current population."),
        ("Observer.SustainFlow", "current", "What fraction of trades earns net revenue?", "Count peer agreement and subtract the reverse transfers."),
        ("Observer.SustainFlow", "drift", "Can disorder amplify a small sign difference?", "Subtract downward from upward rates and factor the count difference."),
    ],
    "What can a successor find at a particular place?": [
        ("Observer.SustainPlacesProjection", "projected_pair", "When do two sites hold the entire surviving answer?", "Use the cubic and linear challenges on each axis and each pairwise sum."),
        ("Observer.SustainPlacesBlocks", "partial_trace", "Can a third reader keep any of the pair signal?", "Polarize the support identities and sum the four zero diagonal blocks."),
        ("Observer.SustainPlacesBracket", "outside_kernel", "What excludes a third active site?", "Use a nonzero bracket in the kernel of the exterior action."),
        ("Observer.SustainSlotSharp", "extraction_iff", "When does a passage determine both interchanges?", "Separate the two nontrivial phases and test a fixed pair at a trivial phase."),
        ("Observer.SustainSlotMean", "fixed_mean", "What does a reader fixed by every crossing see?", "Average over the complete orbit of alternating slots."),
        ("Observer.SustainSlotBias", "bias_bound", "How quickly does the readable bias fall?", "Compare the overlap with the squared norm of the orbit average."),
        ("Observer.SustainSlotBias", "completed_pair", "Can one gap retain half the original correlation?", "Keep a completed pair at the marked gap and average its two slots."),
        ("Observer.SustainEchoCertificate", "recover_noisy", "Can single stray arrivals spoil a collision record?", "Run the inverse on the observed rows while excluding simultaneous arrivals."),
        ("Observer.SustainEchoPrice", "quiet_bound", "What information does quiet traffic require?", "Control double arrivals by horizontal activity and pass to the limiting price."),
        ("Observer.SustainEchoPrice", "rigidity", "Which batches attain the finite price?", "Read the equality case of the entropy comparison."),
    ],
    "How often can a traveler use the evidence?": [
        ("Observer.SustainTripReturn", "experiment", "How many physical launches make the four turns?", "Count independent commands on the full initial cut and propagate the job through the cone."),
        ("Observer.SustainTripRoad", "return_path", "Does the same job travel the whole route?", "Follow the occupied port through each intervening flight."),
        ("Observer.SustainTripRoad", "omission", "What happens if one corner imprint is skipped?", "Compute the resulting Bell overlap for each missing operation."),
        ("Observer.SustainReunionRate", "access", "How many fresh tests precede the second return?", "Vary the upstream labels while leaving every first-trip test unchanged."),
        ("Observer.SustainReunionRate", "fare", "Can a late verdict fund a repeat trip?", "Pay for both verdicts and bound the denominator by the prefix count."),
        ("Observer.SustainReunionRank", "rank", "Which later tests are independent?", "Count fibers of the ordered binary response map."),
        ("Observer.SustainReunionAccess", "reads_failure", "Can the last turn detect missing pulses without a separate answer bit?", "Telescope the ordered parity tests."),
        ("Observer.SustainReunionAccess", "fair", "Is the final verdict still fair on arrival?", "Compare both fibers after conditioning on the earlier tests."),
        ("Observer.SustainLifetime", "bound", "How much space can a long-lived preparation occupy?", "Pack every launch and service date injectively into available positions."),
        ("Observer.SustainRoutePulse", "select", "Can a paired pulse program select exactly one period?", "Cancel all repeated-site words and retain the one endpoint pair."),
        ("Observer.SustainRouteSixteen", "impossible", "Why do 353 tours miss the full match?", "Use the four-period parity obstruction on every allowed translate."),
        ("Observer.SustainRouteSixteen", "witness", "What succeeds on tour 354?", "Combine the two allowed columns at offsets three and nine."),
    ],
    "Why do three turns force a fourth?": [
        ("Observer.WitnessTurnResult", "scale_law", "At which distances does the qubit return intact?", "At doublings from two the corner word vanishes. At every other positive span pair legal patches by an invisible perturbation."),
        ("Observer.WitnessTurnRoute", "legs", "Can the last pair of turns differ when all earlier pairs agree?", "Sum adjacent columns and shorten each leg by one."),
        ("Observer.WitnessTurnEcho", "doubling_echo", "How do four corners cancel without a clock?", "Square the commuting delay filters to remove the swap, then cancel interior terms."),
        ("Observer.WitnessTurnJob", "restoration", "Can a returning qubit retain its reference correlations?", "Act on two arbitrary coefficients and check the four imprints up to a common sign."),
        ("Observer.WitnessTurnScale", "scalar_scale", "Can another positive span satisfy the scalar return identity?", "Undo repeated squaring, then cancel a double root and evaluate at one."),
        ("Observer.WitnessTurnToggle", "scalar_toggle", "How does one failed polynomial identity give a whole trajectory?", "Read the same separating coefficient after shifting each column polynomial by the age of the visit."),
        ("Observer.WitnessTurnPopulation", "population_half", "What makes two outcomes equally frequent on a fixed itinerary?", "Turn a wired perturbation into an involution on all admissible patches."),
        ("Observer.WitnessTurn", "three_visits", "Which control changes the outcome of a six-letter capture?", "Invert the complete label tables and follow the middle control across three visits."),
    ],
    "What must a memory keep besides the answers we ask for?": [
        ("Observer.WitnessFour", "four_questions", "When do four protected questions force three axes per owner?", "Exclude a perfectly distinguishable pair with identical reports and count the signs of the surviving product."),
        ("Observer.WitnessCore", "residual", "How much separation survives repeated visits?", "Use a returning subsequence to identify the limit of decreasing distances with the distance between projected points."),
        ("Observer.WitnessSharp", "preserve", "Why does a pair of commuting sharp tests survive together?", "Positivity confines each joint outcome to its original sign sector. Subtract the two sector identities."),
        ("Observer.WitnessFour", "two_sectors", "Can unequal populations conceal a second orientation?", "Give each orientation half the weight and prepare two states with opposite answers on the joint test."),
        ("Observer.WitnessBoundary", "counterexample", "What breaks if we release one of the four questions?", "Erase the off-diagonal blocks on one side. Three questions survive and all states with matching reports merge."),
        ("Observer.WitnessComplete", "exact_reports", "When do the reports identify exactly which preparations merge?", "With every single axis protected and a faithful encoding, amplify any unreported residual to a perfectly distinguishable pair."),
    ],
    "Can a site decide how far an exchange goes?": [
        ("Observer.WitnessAccessTest", "calibrated", "When does a guarantee of one half force three quarters?", "Compare two routes and exhibit a product input for any wrong sign."),
        ("Observer.WitnessAccessProduct", "product_spectrum", "Which eigenvalues can independent residents reach?", "Inside one eigenspace restrict the commuting blocks successively and extract a single coordinate."),
        ("Observer.WitnessAccessSignal", "parity_eq", "Can two individually random signals reveal a control sign?", "Input opposite signs and sum the two joint effects of each parity."),
        ("Observer.WitnessAccessPhase", "delivered_square", "What does a successful crossed delivery force on the control?", "Transport the control across two symmetric turns and contract the crossing to show that its square is minus the identity."),
        ("Observer.WitnessAccessResident", "delivery_iff_transport", "How does an unfinished exchange reach the next pair of sites?", "Use the two direct-route square laws to rewrite equality of delivered amplitudes as transport of the control."),
        ("Observer.WitnessAccessPhase", "sign_factor", "How much freedom remains in a unitary square root of minus one?", "Factor out a commuting skew imaginary unit to obtain a self-adjoint involution."),
        ("Observer.WitnessAccessResident", "double_turn", "Must we test both changed turns together?", "Move each inserted control past the original one using the two successful single changes."),
        ("Observer.WitnessAccessCoefficients", "transported_algebra", "What can two overlapping turns do to the shared resident?", "Vary the outside indices independently to obtain commuting blocks, then extend commutation to their generated algebra."),
        ("Observer.WitnessAccess", "parity_from_jordan", "Which parity follows from preserving the given Jordan operations?", "Apply the Jordan operation twice and cancel the common term."),
        ("Observer.SustainSlotGap", "minimum_counts", "Can three pulses both split and finish the exchange?", "Exclude equal counts. The two-pulse phase must be minus one."),
        ("Observer.WitnessGasStart", "formation", "Can every transaction in a finite gas succeed?", "Bound opposite endpoint assignments and count histories that can hide a failure."),
        ("Observer.RallyGasMean", "long_runs", "Can consecutive reunions last arbitrarily long?", "Use the Fibonacci expression to bound the tail of the run length."),
        ("Observer.WitnessAccess", "ninety", "Can the listed reports exceed ninety percent of the frame bound away from three axes?", "Count the extra orthogonal sharp questions forced by renewal for two equally sized families."),
    ],
    "How often must a repaired disagreement return?": [
        ("Observer.WitnessRepairCycle", "minimum", "Which schedule minimizes the mismatch count at a uniformly chosen stopping visit?", "At a fixed integer ratio of quiet weight to launch weight, repeat that many quiet visits and two failures."),
        ("Observer.WitnessRepair", "work_preserved", "Can a public repair preserve both original jobs?", "Remove the private mask and follow the due and pending loads through their exchange."),
        ("Observer.WitnessRepairTrack", "four_labels", "How many labels does immediate agreement need?", "With one pending word fixed, the outgoing label must distinguish four discrepancies for every allowed starting label."),
        ("Observer.WitnessRepairPrice", "price", "How can we price a repair when successive controls are correlated?", "Count charges forward from marked starts and backward from quiet visits, then identify the totals by stationarity."),
        ("Observer.WitnessRepairAttainment", "realize", "Can a reversible gate realize the optimal schedule on a grid?", "Advance the label by one position at each return and follow the packet along a diagonal."),
        ("Observer.WitnessRepairRigidity", "forced", "What do three consecutive optimal costs reveal about the last visit?", "Take two differences of the totals. An average bit of zero or one fixes the bit at every marked start of positive weight."),
    ],
    "What prevents a reversible array from clearing every failure?": [
        ("Observer.WitnessMergePin", "fixed", "Why does an isolated pulse survive every binary step?", "Use the local inverse to trace a hypothetical quiet center back through its protected neighbors to launch."),
        ("Observer.WitnessMergeSeven", "compile_launch", "How do seven labels run a binary circuit from blank labels?", "Group visits in threes and iterate the encoded update when the gates ignore color orientation."),
        ("Observer.WitnessMergeIslands", "island_floor", "How often does a pulse survive a uniform launch?", "Count the three isolated nonzero colors among all initial words in the inverse neighborhood."),
        ("Observer.WitnessMergeFloor", "preparation", "Can correlations at launch buy three quiet visits?", "Charge the entropy deficit from uniform alongside visible failures and the spread of discrepancies to initially clear sites."),
        ("Observer.WitnessMergePressure", "every_step", "Can the compiled device concentrate all its failures into a few binary steps?", "Apply the three-visit bound to each step where the same pulse mask appears twice."),
        ("Observer.WitnessMergeLine", "fifo", "When must a fresh job depart exactly one queue length later?", "Compare two successive lists of distinct jobs that must all leave within the next queue length."),
        ("Observer.WitnessMergeDebt", "commonService", "How much ordering information suffices to merge two streams within a tolerance?", "For tolerance g, record every (2g+1)st job in each stream and choose a common order between the extreme profiles."),
    ],
    "Which way do the records travel through repeated meetings?": [
        ("Observer.WitnessGasRealize", "classify", "Which initial records can pass every test on a regular patch?", "Use a distinguishing link to align the two parities, reconstruct the interior and extend each allowed preparation to a full run."),
        ("Observer.WitnessGasDiamond", "choice", "Why does a square of encounters admit one consistent reading?", "Split the observed difference into two waves and use the hypothesis excluding mixed discrepancies."),
        ("Observer.WitnessGasCross", "coordinates", "Can one row and one column determine an entire wave?", "Propagate the recurrence into all four corners and count the independent entries on the cross."),
        ("Observer.WitnessGasBridge", "link_count", "How many strings of residual pairs pass the link tests under opposing choices?", "Count seven allowed pairs out of sixteen per coordinate and raise both counts to the number of tests."),
        ("Observer.WitnessGasSample", "million", "What can 53 rounds of distributed checks tell us about a million sites?", "Sum the exceptional counts for mixed squares, missing overlaps and opposing choices under the specified sampling bounds."),
        ("Observer.WitnessGasDeadline", "exact_schedule", "When do the capacity bounds at every depth guarantee a delivery schedule?", "Omit the deepest coordinates first and assign the remaining wires backwards from the deadline."),
    ],
    "Does agreement between neighbors imply a final decision?": [
        ("Observer.WitnessFormationFixation", "observers", "Can a traveler on a prescribed route eventually see a permanent sign?", "Apply the no-settling argument to each translated route and intersect the probability-one events for a countable list."),
        ("Observer.WitnessFormationFixation", "no_settling", "Why can a fixed observer keep switching as neighboring disagreements disappear?", "Use sign exchange and spatial ergodicity to rule out both invariant events of eventual settlement somewhere."),
        ("Observer.WitnessFormationRobust", "robust", "How often must a local reader disagree with its neighbor if it usually reverses under a sign flip?", "Rotate a block and flip the symbol crossing the boundary. A full turn needs a disagreement or a reversal failure."),
        ("Observer.WitnessFormationCones", "two_cones", "Can two independent views repair opposite ends more than half the time?", "When the high votes have equal probability, bound success by the chance of opposite votes."),
        ("Observer.WitnessFormationArchive", "necessary", "How much history must remain behind a single consensus bit?", "Count injective encodings of all initial signs into one displayed bit and the hidden archive."),
        ("Observer.WitnessFormationArchive", "full", "Can an odd population use every archive word with either final sign?", "Invert the parity encoding by recovering each pair from its local entries and the next correction bit."),
    ],
    "Which end is cheaper?": [
        ("Observer.ReturnPath", "paired_sum", "Can overlapping tests be averaged one at a time?", "Pair histories by flipping the current hidden bit."),
        ("Observer.ReturnTransfer", "transfer", "Why does the golden ratio bound opposing readers?", "Choose equal row sums and reciprocal off-diagonal entries."),
        ("Observer.ReturnWord", "opposing", "How often can readers at opposite ends agree on the same history?", "Pair fair words at opposite edges of each four-letter window."),
        ("Observer.ReturnTight", "sharp", "Can the weighted path bound be attained?", "Give the two launches different weights related by detailed balance."),
        ("Observer.ReturnGap", "rising", "Why does stronger preference cost more at zero error?", "Compare two secant slopes of strictly concave binary entropy."),
        ("Observer.ReturnInfo", "endpoint", "How many bits of advance information does a biased report require?", "Price the observed predictions against fair reference pairs."),
        ("Observer.ReturnStation", "neighboring", "Can neighbors disagree on which end to trust?", "Count the change in preference only on differing reports."),
        ("Observer.ReturnArrow", "alignment", "When does a connected population share a thermodynamic arrow?", "Separate the two low-cost intervals and propagate the choice along every path."),
        ("Observer.ReturnHeat", "cold_success", "How likely is a perfect run with little energy deposited?", "Use the reference weight ratio on the same reversible history."),
        ("Observer.ReturnArrow", "finite_donor", "Can a finite energy budget fund an arbitrarily long tape?", "Bound the larger endpoint cost by the smaller one plus the available change."),
        ("Observer.ReturnSeed", "bijective", "Can overlapping four-bit parities be independent?", "Recover one new letter at a time from three seed letters."),
        ("Observer.ReturnExact", "tie", "Is the strict cost threshold necessary?", "Prepare one correlated cell per cut with equal endpoint costs."),
    ],
    "When can a record return?": [
        ("Observer.ReturnErase", "direct", "How far must a gate reach to erase a moving comparison?", "Exhibit two sign arrays with the same local view below twice the delay."),
        ("Observer.ReturnHome", "read_again", "Can an earlier record reach two new readers?", "Follow each copy through an intermediate turn and compute the shared word."),
        ("Observer.ReturnHomeCycle", "borrow", "Can an occupied pair lend two clean bits?", "XOR the discrepancy into one word and uncompute the temporary signal."),
        ("Observer.ReturnHomeCycle", "test_one_cut", "Can a prepared ring return in one lap?", "Compute a single alternating sum of the launch words."),
        ("Observer.ReturnHomeCycle", "odd_ring", "Why can a prepared odd ring need four laps?", "The second lap exchanges the two coordinates."),
        ("Observer.ReturnHomeDefect", "cannot_heal", "Can repeated crossings repair an initial disagreement?", "Follow a defect around a periodic array to an arbitrarily late visit."),
        ("Observer.ReturnHomeDefect", "prepared_count", "How many launches preserve agreement?", "One free ray per origin determines every sibling record."),
        ("Observer.ReturnHomeDefect", "independent_count", "What if the origins prepare their records independently?", "Vary the neighboring record to show that the shared first words are constant."),
        ("Observer.ReturnHomeDefect", "hidden_bank", "How much hidden space does persistent agreement cost?", "Inject each initial state together with its age into the hidden bank."),
        ("Observer.ReturnHomeOrbit", "one_probe", "Can two bits certify that a whole ring has returned?", "Compare three conserved quantities and propagate the residual difference."),
        ("Observer.ReturnHomeSharp", "sharp", "How long can an arbitrary ring of records take to return?", "A single changed bit saturates the four-lap and eight-lap bounds."),
        ("Observer.ReturnEchoCalendar", "dated", "Do blank bits arrive in time to clear each record?", "Count unresolved duties on every interval and serve the latest echo first."),
        ("Observer.ReturnEchoPressure", "optimal", "Can one schedule minimize exports at every prefix?", "Charge each wait at its first selected cut."),
        ("Observer.ReturnEchoExact", "minimum_packets", "How many outgoing packets does a repeated signal require?", "Match the reversible reader bound with an explicit circuit."),
        ("Observer.ReturnEchoDelay", "delayed_rate", "How much does a late echo cost?", "Count complete blocks and bound the last incomplete one."),
        ("Observer.ReturnRoomClassify", "forty_eight", "How many fresh two-record updates are there?", "Separate the first-row permutation from the two possible orientations."),
        ("Observer.ReturnRoomDiagonals", "square", "Does each reuse give independent information?", "Recover two initial words on each long diagonal."),
        ("Observer.ReturnRoomDecoder", "sharp", "How well can a joint decoder handle a missing word?", "Compare the trace score with the column budget on orthogonal errors."),
        ("Observer.ReturnStar", "shared_orientation", "Can unnamed witnesses agree on a common past?", "Use local order up to reversal and probes odd under reversal."),
        ("Observer.ReturnRole", "unique_up_to_global_flip", "Do the link signs fix a unique orientation?", "Propagate a root choice across the path."),
    ],
    "Which job actually moves?": [
        ("Observer.ReturnCarrierSeven", "seven", "Do seven binary readouts determine a three-qubit exchange?", "Repeat an ordered pair and use the two distinct timings to recover a second column."),
        ("Observer.ReturnCarrierProfile", "two_ways", "Can the same six pulses complete an interrupted exchange in reverse order?", "Combine the central phases and preserve the initial solo angle."),
        ("Observer.ReturnRoomLoans", "forced", "When must a borrowed qubit cross to the opposite port?", "Compare the two half swaps on arbitrary labels."),
        ("Observer.ReturnRoomLoans", "bell_score", "What if a required loan crossing is omitted?", "Project the diverted exchange onto the reference pair."),
        ("Observer.ReturnRoomFrames", "service", "Why can adding a ninth job unlock a packet?", "Compare frame parities at equal encounter depths."),
        ("Observer.ReturnRoomClock", "uniform_clearance", "How many chambers buy a uniform margin?", "Bound both releases with adjacent activation inequalities."),
        ("Observer.ReturnCharges", "exit_iff", "When is a two-body swap the only separating exit?", "Recover both outgoing levels from two conserved quantities."),
        ("Observer.ReturnFlight", "ring_forced", "Does enough aggregate traffic force one job around a ring?", "Bound total hops if every trajectory misses a site."),
        ("Observer.ReturnMiss", "deadline", "How many jobs meet a deadline after a miss?", "Subtract the exact rank remaining after each prefix of hits."),
    ],
    "Which end could supply a memory?": [
        ("Observer.EncounterRecoil", "estimate", "How do two momentum cutoffs constrain the whole path?", "Apply a discrete maximum principle with a barrier decaying from both ends."),
        ("Observer.EncounterBand", "balanced", "How long can nonzero kicks stay inside both end bands?", "Use integrality on a central interval and inspect three consecutive values."),
        ("Observer.EncounterBand", "zero_ends", "What if both momentum cutoffs vanish?", "Use width zero directly at either endpoint."),
        ("Observer.EncounterEntropyBalance", "balance", "Can correlated inputs change the information balance?", "Reindex the source and the material at each position separately."),
        ("Observer.EncounterEntropyCapacity", "finite_comparison", "How does the controller limit the reservoir energy estimate?", "Bound conditional entropy row by row and insert the Gibbs identity."),
        ("Observer.EncounterDefect", "defect_gram", "What gets lost when one operation is reused?", "Expand the two histories together and retain each discarded component as a Gram matrix."),
        ("Observer.EncounterDefect", "trace_square", "What does the boundary tell us about memory overlaps?", "Use positivity of the loss and cyclicity of trace for two positive factors."),
        ("Observer.EncounterTurnSector", "scheduled_of_constraints", "What changes if only the mean phase is balanced?", "Weight the four quadratic identities before applying the mean constraint."),
        ("Observer.EncounterTurnSector", "cancellation", "Can the signed average vanish while the variance survives?", "Count the four sectors with weights one, four, three and one."),
        ("Observer.EncounterTurnDecoder", "signed_sharp", "Which directional gains maximize the worst signal?", "Use a common decoder to exclude mixed signs and equalize the two weak directions."),
    ],
    "What changes at the next encounter?": [
        ("Observer.EncounterFour", "four_return", "When do four phase visits return one vector?", "Compare conjugate overlaps whose imaginary parts are squares."),
        ("Observer.EncounterFive", "monitored", "Which inputs survive every readiness test?", "Use a cyclic shift to project the first ready space into the intersection."),
        ("Observer.EncounterRank", "sixteenth", "What fraction stays ready on five exact visits?", "Add the projections and count four excess copies of their intersection."),
        ("Observer.EncounterLoss", "telescope", "How fast can a monitored branch lose weight?", "Carry twice the squared distance from the unmeasured vector through each projection."),
        ("Observer.EncounterMoment", "moments", "What does the sign of the rounding error buy?", "Use the indicator and sixteen times the indicator minus one in weighted Cauchy–Schwarz."),
        ("Observer.EncounterFloor", "floor_of_zero", "What if no history passes all five tests?", "Combine the sampled deficit with the signed terminal rounding estimates."),
        ("Observer.EncounterDisk", "disk", "How far can the average phase move?", "Count common blind directions by rank and compress the remaining trace."),
        ("Observer.EncounterOrder", "different_arms", "Can two unequal arms evade the bound?", "Fit both normalized traces in one disk and retain both squares in the error."),
        ("Observer.EncounterCone", "one_layer", "How much error remains with at most twelve spins per arm?", "Check the finite deficit table and use the smaller guaranteed fraction."),
        ("Observer.EncounterCycleOptimal", "minimal", "Can another five-step permutation waste fewer labels?", "Count readiness along the full periodic orbit."),
        ("Observer.EncounterCyclePacking", "six_best", "When should one six-cycle be put back?", "Test the remainder modulo four against the space for pairs."),
        ("Observer.EncounterCycleBounds", "six_bounds", "How much does fitting whole cycles cost?", "Weight the eleven-copy remainder by the magnetic dimension in each sector."),
        ("Observer.EncounterCycleExample", "comparison", "Which visit counts win at sixteen spins?", "Evaluate the binomial multiplicities and both ordered error tables as integers."),
        ("Observer.EncounterCycleSuccessor", "successor", "Where can a displaced label sit after flight?", "Index the reserved positions at the other mass and check the signed transfer."),
        ("Observer.EncounterAngularTight", "least", "How many angular modes carry two triplets?", "Rule out smaller rotation representations and construct the four-mode embedding."),
        ("Observer.EncounterAngularHistory", "recover", "When does a carried record return?", "Iterate the conversion on its operating space with arbitrary signs."),
        ("Observer.EncounterAngularScore", "losses", "Why does matching the separate states miss an error?", "Count angles outside the operating space after replacing one or both records."),
        ("Observer.EncounterAngularReadout", "identify", "Can two scores identify the two lost weights?", "Use the trade for their sum and the change on straight passage for their product."),
        ("Observer.EncounterLoanMarks", "classify", "Which binary marks can miss a trade?", "Force a mark that always trades and apply exchange symmetry."),
        ("Observer.EncounterLoanFront", "deadline_iff", "Can arbitrary opposing marks actually reach a ray?", "Reverse the earlier crossings from a complete assignment at the cut."),
        ("Observer.EncounterLoanLaws", "three_quarters", "How often does a uniform launch trade?", "Transport the complete assignment through a permutation and count the one miss."),
        ("Observer.EncounterLoanOverlap", "reciprocal", "Can adjacent collisions borrow from each other?", "Route opposite factors of the two jobs in two stages and restore the lenders."),
        ("Observer.EncounterPartnerCartesian", "cartesian", "Can the two promises occur in a tensor space?", "Contract the diagonal unit tensors in nine and eighty-one dimensions."),
        ("Observer.EncounterPartnerStation", "stationary", "What does perfect fresh transfer leave on return?", "Identify the saturated row space and project the distributed vector."),
        ("Observer.EncounterPartnerOptimum", "optimum", "What is the best joint guarantee on the two promises?", "Bound every contraction and rotate one of the successful rows to the bisector."),
        ("Observer.EncounterTrafficFresh", "first_compulsory", "Which turn occurs at a first meeting?", "Reduce the infinite past by drift and intersect first rival dates with the turn table."),
        ("Observer.EncounterTrafficGaps", "sharp", "How long can a job wait for a new core or opponent?", "Check every starting phase including windows that cross a period."),
    ],
    "When does a moving record arrive in time?": [
        ("Observer.MotionRankGate", "operates", "When does comparing the two pairs of flags serve both streams?", "Infer opposite rare colors and gaps of three to five from every sliding window."),
        ("Observer.MotionRankGate", "forced", "Could a scheduler skip an equal-color encounter?", "Center five contacts on the only available partner of that color."),
        ("Observer.RenewalCell", "two_ticks", "Where does the bit go while its register is empty?", "Encode the bit in the order of two unequal trits and follow a possible exchange."),
        ("Observer.RenewalLocal", "translates", "Can the 25-site rule recognize its own blocks?", "Use a gap of five and prove the same rule applies after a joint translation."),
        ("Observer.RenewalTrain", "parallel", "How do the packets return together on a line?", "Recover each block boundary and apply the same two local permutations."),
        ("Observer.RenewalWindow", "legal_step", "Do windows straddling two blocks survive the rewrite?", "Check the unchanged margins and the windows inside each block."),
        ("Observer.RenewalDeadline", "snapshot_gap", "Can a moving reader miss a mark present in every picture?", "Move the mark across the scan just after the reader passes its destination."),
        ("Observer.RenewalDeadline", "deadlines", "How can both streams meet every five-contact deadline?", "Fit a complete epoch in one scan and keep both ends of a mobile pair in the same epoch in the other."),
        ("Observer.RenewalCode", "conserved", "How many marks remain in a moving block?", "Count fixed and mobile positions in every codeword."),
        ("Observer.RenewalShift", "local_applyAt", "How far away can a mark affect an update?", "Bound the boundary search and compare the four samples under independent shifts."),
        ("Observer.RenewalShift", "undo_shifted_row", "Can the block update run backwards at an arbitrary origin?", "Invert on encoded rows and transport both equations under a shift."),
        ("Observer.RenewalCycle", "cycle", "Can the current encounter trigger a reversible receipt?", "Read the lower color at a detected start and follow two pulses across six contacts."),
        ("Observer.RenewalCycle", "returns", "Does the packet pair come back on later cycles?", "Induct over even pulse counts and allow new switch values everywhere."),
        ("Observer.RenewalTrace", "obstruction", "Why can five successive cores all be old?", "Force the two flanking trades and trace a single job through three lower visits."),
        ("Observer.RenewalStale", "every_cycle", "Can choosing different switches save freshness?", "Find a rightward move in each block on launch or receipt and apply the rank trace."),
    ],
    "What can occupied material carry between two visits?": [
        ("Observer.RenewalAccess", "necessary", "Why must the store fit two copies of its input space?", "A common receiver unitary preserves cross inner products. Different projective actions force orthogonal writes."),
        ("Observer.RenewalAccessGate", "criterion", "Can a qubit receiver use exactly twice the admissible dimension?", "Reflect about the old subspace on the one component of the qubit."),
        ("Observer.RenewalVisitOrder", "second_visit", "What changes if the receiver comes back?", "Cancel the occupied intermediary with two additions to the receiver."),
        ("Observer.RenewalVisitOrder", "temporary_swap", "What changes if the sender can temporarily leave its register?", "Swap the controlling bit through the intermediary and restore both."),
        ("Observer.BorrowSector", "criterion", "Which part of a possible exchange limits the write?", "Project to the two signs and pair isometric copies of the old space."),
        ("Observer.BorrowPacket", "packet_criterion", "How much space survives an unknown packet order?", "Count one antisymmetric direction per unordered pair and helper value."),
        ("Observer.BorrowLaunch", "reversible", "Can a single unitary perform both launches?", "Extend the coherent sum of orthogonal writes to the ambient wire."),
        ("Observer.BorrowThreshold", "minimum", "Why can width three work for one exchange duty and fail for another?", "Compare the words legal in both orders with the closure under reversal of packet order."),
        ("Observer.BorrowThreshold", "weight_four", "Does a four-site packet suffice at fixed weight?", "Split by total weight and compare the available signed dimensions in each sector."),
        ("Observer.RenewalCut", "coherent_iff", "When can independent pending bits share the old state space?", "Count the dimensions indexed by every admissible input and its pending string."),
        ("Observer.RenewalCut", "full_stock", "What if the old labels already fill the output space?", "Each old input uses one slot before it makes its first request."),
        ("Observer.RenewalCutRate", "rigid_over_time", "Can changing the busy sites reduce the cost at equality?", "Sum the slack in the supporting inequality over inputs and cuts."),
        ("Observer.RenewalCutSites", "density", "How expensive is a positive density of independent requests?", "Double count site incidences and apply the mean bound."),
    ],
    "What does the work reveal about its preparation?": [
        ("Observer.MotionRank", "two_thirds", "How many ranks ever need the singlet?", "Two exempt ranks give a period. Opposed spacing keeps such exceptions three ranks apart."),
        ("Observer.MotionRankSharp", "sharp", "Is the two-thirds bound attainable?", "Align the reflected period-three stocks and count the exempt residue class."),
        ("Observer.MotionRankHistory", "exact_support", "Does a second visit to a rank cost another singlet?", "Intersect the distinct commuting projections after pulling the intervening motions back."),
        ("Observer.MotionRankWindow", "no_uniform", "How soon must a compulsory rank appear?", "Move the first spacing defect beyond a proposed observation window."),
        ("Observer.MotionRankTorque", "matching", "What local correction restores the protected relation?", "Compare singlet coordinates and force the residual rotation to be scalar."),
        ("Observer.RefillGeometry", "measurement", "How does the unreported port erase interference?", "Sum the four sign patterns and read the three trine coefficients."),
        ("Observer.RefillSwap", "swap_formula", "How does an exchange act on the two-dimensional plane?", "Compress the transposition to the plane of coefficients with zero sum."),
        ("Observer.RefillOverlap", "ratios", "Can a logical rotation hide the port mismatch?", "Test two directions with unequal absolute overlap."),
        ("Observer.RefillAddress", "optimum", "How large must a perfect four-port address be?", "Separate all address vectors and use the known-port inverse to attain the bound."),
        ("Observer.RefillFidelity", "optimum_fidelity", "How much of a quantum job survives a hidden port?", "Bound every finite decoder by completeness and prepare the three projected directions."),
        ("Observer.RefillReport", "report_optimum", "What is one fixed pair-of-ports report worth?", "Align the two reports by a rotation and attain the common bound by polar correction."),
        ("Observer.WriterOmissionContact", "repeated", "How much old work survives a missed middle operation?", "Square the common writer and bound the trace of the product of two reflections."),
        ("Observer.WriterOmissionContact", "four_visits", "When does the writer return in four visits?", "Use containment of the transported negative spaces at equality."),
        ("Observer.WriterOmissionAngle", "minimum_arc", "How wide an arc covers the phases at optimal omission fidelity?", "Use all four quarter turns for the lower bound and rotate the square by an eighth turn."),
        ("Observer.RenewalParity", "encode_bijective", "Which data determine a whole grid of signs?", "Give the top and left boundary once and one parity for each square."),
        ("Observer.RenewalParity", "field_card", "How many patches have a prescribed parity pattern?", "Count the two free edges with their shared corner counted once."),
        ("Observer.RenewalParityPath", "path_bijective", "Does one monotone crossing determine the grid if all parities are known?", "Subtract two grids and propagate zero differences along the route."),
        ("Observer.RenewalParityPath", "fair_mixture", "Can fair readings along one path conceal arbitrary square statistics?", "Count the extensions of each partial record before mixing parity patterns."),
        ("Observer.RenewalParityPath", "mirror_weight", "Can reflecting the grid change a weight based on the odd-square count?", "Transpose the parity array and interchange the two finite sums."),
    ],
    "How much quantum memory has to wait for the first fault?": [
        ("Observer.FirstExperiment", "select", "Can the program for one history be mixed?", "Sum the four error tests and choose one vector of positive weight."),
        ("Observer.FirstSliceErase", "gram", "Which slices of the write have equal Gram matrices?", "Apply privacy to every pair of program basis vectors, including the off-diagonal blocks."),
        ("Observer.FirstPadding", "padded", "What if the common slice space has rank below two?", "Complete the paired orthogonal ranges and give the unused coefficient zero weight."),
        ("Observer.FirstPrograms", "plane", "Can each pulse history use a different logical plane?", "Factor both letters through common orthogonal planes and preserve the program inner products."),
        ("Observer.FirstCornerCost", "price", "Can cancellation make the last diagonal cheaper?", "Use a matrix that tests every available product at unit cost and the diagonal at three."),
        ("Observer.FirstCornerBounds", "sharp", "How much mass can escape the two corners?", "Saturate all fourteen visible entries in the product inequalities simultaneously."),
        ("Observer.FirstDecisionSite", "site_alignment", "Why should a leading vector follow a reset?", "Bound the two wrong outcomes with one effect and project away from the larger corner."),
        ("Observer.FirstService", "choose", "Can two histories swap the names of the words?", "Opposite orders would bring orthogonal write vectors too close on the selected arc."),
        ("Observer.FirstOverlap", "overlap", "How does the separation of the resets constrain the programs?", "Compare both orders and invert two bounded two by two matrices."),
        ("Observer.FirstPair", "pair", "Which comparisons use the same answer measurement?", "Rotate both states and the effect and carry the overlap through both comparisons."),
        ("Observer.FirstPackingArc", "five", "How many pulse counts fit in a quarter turn?", "Use the bounds on the fractional rotation to find a visit every five steps."),
        ("Observer.FirstPackingGolden", "golden", "What forces large dimension at a single date?", "Order the selected phases and bound the sum of squared inner products in each Gram row."),
        ("Observer.FirstReplacement", "reduce", "How do mixed histories enter the physical test?", "Combine the common write, change of coordinates and one binary measurement."),
        ("Observer.FirstReplacement", "dimension", "What must a coherent register retain before the first replacement?", "Embed only the selected vectors at each date and choose a date before the overlap bound deteriorates."),
        ("Observer.FirstReplacement", "perfect", "How much space is needed if every first repair is exact?", "Take the final date and count the orthogonal programs."),
    ],
    "When does a missing report cost a mistake?": [
        ("Observer.Deadline", "both_flags", "Can a perfect repair suppress one of the two flags?", "Check the two possible assignments of letters to the matched words."),
        ("Observer.DeadlineLower", "lower", "What can an adversary charge on a missed edge?", "Separate fallible stations from perfect ones and spend at least two units of potential."),
        ("Observer.DeadlinePolicy", "attaining", "How can two stations share a mistake budget without feedback?", "Compare the flags while both can pay and protect the station whose allowance runs out."),
        ("Observer.DeadlineOptimal", "asymmetric", "Which unequal caps suffice with known initial laws?", "Match a pair of local strategies to the lower bound on total slack plus its smaller part."),
        ("Observer.DeadlineOptimal", "unknown", "Why does the first lost report cost less?", "Use an initial discovery code that cannot toggle the other law."),
        ("Observer.DeadlineOptimal", "three", "Does moving one report change the answer in three visits?", "Compare two calendars with the same number of timely reports."),
        ("Observer.DeadlineGame", "tight", "Does the relaxed budget game give the physical binary optimum?", "Characterize both feasible regions by the same potential."),
        ("Observer.DeadlinePressure", "pressure", "When must a station be perfect now?", "Show that one fallible first job would allow two errors and leave too little for later deadlines."),
        ("Observer.DeadlineCollision", "two_laws", "Can a wrong answer look like a perfect one?", "Reset opposite sites under opposite laws and preserve the observed flag."),
        ("Observer.DeadlineThree", "needs_late", "Can just one station forget the missed flag?", "Force identical local observations under two laws that both require a perfect repair."),
        ("Observer.DeadlineThree", "three_fresh", "What do three missed flags cost with current reports alone?", "Use the third-visit contradiction for necessity and restart discovery for sufficiency."),
        ("Observer.DeadlineBit", "cover", "What can one binary report select?", "Fix the receiver observations. If two different continuations are required, every other report must use one of them."),
        ("Observer.DeadlineFork", "fork", "Can the receiver face both possible laws after the same mistake?", "Choose the last flag using a perfect partner and preserve both local observations."),
        ("Observer.DeadlineLast", "flags_under", "Can a perfect code protect the partner by staying quiet?", "Use complementary equal words to realize either flag under either law."),
        ("Observer.DeadlineChannel", "reuse", "Can a binary message preserve who still has credit?", "Force reuse of a continuation that must already distinguish two laws."),
        ("Observer.DeadlineChannel", "separation", "Can a better one-bit code replace both flags?", "Apply the reuse argument twice even with an informed helper. Compare to the two-flag distributed policy."),
        ("Observer.DeadlineFresh", "fresh_unknown", "When can the receivers discard a late flag?", "Restart discovery after each of at most two chargeable misses."),
    ],
    "How often should a repair test the current rule?": [
        ("Observer.ProbeScale", "cutoff", "At which departure does the next block length double?", "Invert the integer square root and the dyadic rounding together."),
        ("Observer.ProbeScale", "seed", "Are there enough ordinary directions for another probe?", "Bound the next block length by twice the current length and count binary strings."),
        ("Observer.ProbeBudget", "uniform", "What is the average cost before and after a probe?", "Count all locations against the same set of disagreements."),
        ("Observer.ProbePath", "update", "Can two detections spend the same switch?", "Count changes between successive sample positions on the fixed path."),
        ("Observer.ProbePotential", "reserve_step", "How can the budget cover either result of the probe?", "Use the square roots of elapsed time and detection count in a single potential."),
        ("Observer.ProbeRun", "run_rate", "How costly is the adaptive square root probe schedule?", "Average over each full block and charge only the available slots of the final block."),
    ],
    "Can an occupied carrier accept another bit?": [
        ("Observer.TransferRank", "rank_trace", "What does low output rank cost in Bell fidelity?", "Project onto the range before applying Cauchy to the trace."),
        ("Observer.TransferBound", "tradeoff", "Which pairs of channels obey the readout bound?", "Sum the costs in complementary sectors using the joint output on the identity."),
        ("Observer.TransferDecision", "best", "Can a general binary decision beat every projection?", "Choose the positive spectral subspace of the output difference."),
        ("Observer.TransferDecision", "odd_miss", "Can a carrier of odd dimension take a perfect bit?", "Count the ranks on either side of the best decision and charge the missing dimension."),
        ("Observer.TransferBell", "perfect", "What survives a perfect write?", "Apply the odd dimension obstruction and evaluate the recovery bound at zero error."),
        ("Observer.TransferBell", "optimum", "How well can the old Bell pair survive a new bit?", "Bound all common decoders and give a rotation attaining the bound at every accuracy."),
        ("Observer.TransferEven", "boundary", "Does every even dimension attain the curve?", "Factor off a qubit and transport the rotation across an equivalence of basis labels."),
        ("Observer.PartnerChangeParity", "parity_tensor", "What does a perfect parity output force?", "Apply unitarity in each parity sector before changing the local coordinates."),
        ("Observer.PartnerChangeLayout", "fixed_layout", "Can one bound a whole rearrangement from its loops?", "Expand both assignments in shared coordinates and close each alternating chain."),
        ("Observer.PartnerChangeOptimum", "selector", "How much coherence survives a change of partners?", "Optimize one relative phase and saturate each cycle bound by controlled flips."),
    ],
    "Who can certify how a pair formed?": [
        ("Observer.FormationExchange", "paired", "Which spin swaps remember the incoming status?", "Multiply the signed exchange sums and cancel terms shared by the two odd inputs."),
        ("Observer.FormationExchangeSector", "split", "Which subspaces carry evidence of one parent?", "Separate the antisymmetric triplet pair from the two mixed sectors."),
        ("Observer.FormationExchangeCensus", "single", "Does the certificate identify the parent?", "Compress both one-parent alternatives to the same half-projector."),
        ("Observer.FormationYield", "joint_read", "How often can a joint reader be certain?", "Count fixed strings to normalize the rank-three projection and its overlap."),
        ("Observer.FormationRead", "ceiling", "How confident can separated readers be?", "Turn the two swaps into positive rank-one forms by partial transpose."),
        ("Observer.FormationYield", "sharp", "Can a local comparison keep every true case?", "Compare four orthogonal labels and compute the two posterior weights."),
        ("Observer.FormationYield", "maximum", "How often can local readers exclude a single parent?", "Apply the partial transpose bound to the complementary answer."),
        ("Observer.FormationYield", "robust", "What if the reader excludes a few true cases?", "Keep the discarded mass in the complement inequality."),
        ("Observer.FormationSpectral", "spectral_bound", "Can more shared dimensions beat a joint reader?", "Separate the two nonnegative losses at eigenvalues zero and one."),
        ("Observer.FormationResource", "crossing", "How does transposition act on a shared pair?", "Expand its contraction and cross the second ancillary indices."),
        ("Observer.ResourceBound", "bound", "How much can crossed labels contribute?", "Pair off-diagonal terms and use positivity on sums and differences."),
        ("Observer.FormationConfidence", "frontier", "How does shared entanglement limit correct reports?", "Combine the triplet budget with the spectral cap and the two probability bounds."),
        ("Observer.FormationConfidence", "endpoints", "When can a Bell pair give certainty?", "Intersect the middle line with the diagonal and the full single-parent mass."),
        ("Observer.FormationConfidence", "approximate", "What persists under errors in both frequencies?", "Propagate frequency errors through the three linear bounds before conditioning."),
        ("Observer.FormationPPT", "supply_valid", "How can a fair coin make both answers PPT?", "Use the desired effect on the entangled line and split the ancillary swap into two sectors after transposition."),
        ("Observer.FormationPPT", "effective", "Why does the auxiliary coin leave the data unchanged?", "Contract the test with the supplied pair and cancel the orthogonal contribution."),
        ("Observer.FormationOptimum", "optimum", "Which enlarged PPT measurement achieves each confidence?", "Interpolate the transpose budget, construct both test matrices and match the upper bound at fixed report rate."),
        ("Observer.FormationOptimum", "decision", "What is the best yes or no accuracy?", "Count correct rejections as well as correct flags and choose the first corner of the curve."),
        ("Observer.FormationCurve", "maximum", "Which subset comparisons attain the curve?", "Count the selected antisymmetric lines and outside letters, then randomize between adjacent corners."),
    ],
    "How do local contacts change what a memory shows?": [
        ("Observer.MemorySwitch", "contact_count", "What makes two lags agree more often?", "Enumerate the resting and engaged positions of two latches and an outside job."),
        ("Observer.MemorySwitch", "threshold", "Can a single extra latch position cross the threshold?", "Compare the squared excess counts with twice the squared baseline."),
        ("Observer.MemorySwitchCluster", "connection", "When does spin correlation equal connectivity?", "Flip a free component to cancel all contributions from disconnected endpoints."),
        ("Observer.MemorySwitchSignal", "signal", "What does a delivered letter reveal at a distant site?", "Calibrate the local response and replace both endpoint correlations by connected weights."),
        ("Observer.MemorySwitchTape", "reversal", "When does a tape preserve microscopic reversal?", "Reflect the moving tape across the contact and use the local reversal identity."),
        ("Observer.PersistenceGradient", "switch", "What reverses the order of two exchanges?", "Transpose the position index of the squared difference."),
        ("Observer.PersistenceGradient", "ppt", "What limits a reversed two-step gradient?", "Move the transpose to the state and bound the direct two-step difference by four one-step costs."),
        ("Observer.PersistenceGradientWitness", "separation", "How far is a positive witness from all PPT states?", "Rescale the witness into a test effect and apply the trace distance bound."),
    ],
    "Which writes have to depend on history?": [
        ("Observer.CollisionCut", "factor", "Where is the writer inside one repeated collision?", "Invert a reader with fixed next input on its range and compare the two basis tests with the plus test."),
        ("Observer.PerfectVisit", "matched", "What words permit perfect repair for a known reset?", "Combine orthogonality of the reset outputs with diagonal and cross terms of private erasure."),
        ("Observer.QuantumDate", "same_next", "Can opposite inputs leave identical conditional supports?", "Reset opposite sites and span over both unseen components for each reported answer."),
        ("Observer.QuantumHistory", "limits", "Do zero-weight histories affect the count?", "Sum squared norms of the hidden components and identify the occupied span."),
        ("Observer.QuantumSchedule", "asymmetric", "What if the laws have unequal budgets?", "Charge any unmatched fixed date to both single-law budgets and matched dates to paired runs."),
        ("Observer.CollisionSchedule", "calendar", "How many fixed dates can a collision have?", "Complete every possible prefix to transfer the record cap to the remaining budget."),
        ("Observer.MovingCode", "fixed_site", "Can both local rays move in a product code?", "Compare cross terms from pairs of histories and use agreement with a third history."),
        ("Observer.MovingCode", "circles", "How far can the unfixed ray move?", "Compute the oriented volume of three Bloch vectors from a cyclic product of overlaps."),
    ],
    "Can one gate meet the quantum minimum?": [
        ("Observer.LearnerGate", "adaptive_gate", "How can a machine remember without losing reversibility?", "Save a receipt on a private tape and extend the occupied columns to a permutation."),
        ("Observer.LearnerQuantum", "clean_superposition", "Does clean service preserve superpositions?", "Expand the permutation isometry and factor out the answer for each address."),
        ("Observer.LearnerHistory", "physical_count", "How many dates change on reachable addresses?", "Project the tape histories to three controller states."),
        ("Observer.LearnerBlocks", "realizes", "Is the permutation a quantum collision?", "Reindex the inner product of the two input columns by the full wire permutation."),
        ("Observer.LearnerTests", "erase_line", "What can a reference learn from the private tape?", "Test pairs of arbitrary amplitudes on the incoming line and use distinct outgoing words."),
        ("Observer.LearnerExposure", "after_line", "How many directions survive a reset of the constructed learner?", "Evaluate both reset components on a basis vector and span the surviving line."),
        ("Observer.LearnerOptimal", "minimum", "What is the exact quantum price of a calendar?", "Identify reachable lines with tape addresses and optimize over every qualified finite collision."),
        ("Observer.LearnerPaths", "all_words", "Which extra faults still respect the mistake cap?", "Propagate zeros for products of local Kraus components preserving a common ray."),
        ("Observer.LearnerReversal", "microreversible", "Can the learner admit time reversal?", "Double the private space and exchange the two sectors away from the empty tape."),
        ("Observer.LearnerSpectrum", "realization", "Can a fixed Hamiltonian perform the collision?", "Resolve the finite permutation into frequencies and differentiate the resulting unitary group."),
    ],
    "Can a reader share a hidden arrival?": [
        ("Observer.ServiceGate", "reversible", "Can the prescribed columns be part of a reversible unitary?", "Pair a subspace with its reversed output and complete the orthogonal complement."),
        ("Observer.ServiceGateTrigger", "tagged", "How much can a reverse trigger change the output?", "Telescope the difference along the nominal search path."),
        ("Observer.ServiceGateSharing", "public", "What does each recipient see?", "Trace the symmetric sharing amplitudes over two indices, retaining the old memory blocks."),
        ("Observer.ServiceGateSharing", "sharing_gate", "How do the service columns and ordinary motion coexist?", "Embed the private slices in reserved storage and extend the specified isometry."),
        ("Observer.ServiceGateQueue", "stationary", "Can a moving queue exclude its reversed trigger?", "Reflect the register and choose distinct letters at exchanged positions."),
        ("Observer.ServiceGateBudget", "of_entropy", "Can the real Bell width pay for complex superpositions?", "Lift a real basis of the occupied span and bound the dimension of its complex span."),
        ("Observer.ServiceGateRank", "counting", "How many parent directions can one age need?", "Discard coordinate registers, enlarge the old slots, then sum over entry dates."),
        ("Observer.ServiceGatePacking", "packed_gate", "How can a private reader undo the embedding?", "Reserve an orthonormal family of private columns and invert it on its image."),
        ("Observer.ServiceGateLeak", "rank_fraction", "Can a smaller trigger activate with large probability?", "Sum the tracial ray probabilities over an orthonormal basis of the tested space."),
        ("Observer.ServiceGateAges", "age_gate", "Can every service age share one decoder?", "Allocate both child coordinates and telescope the norm error through the ordinary queue."),
        ("Observer.ServiceGateWindow", "scan", "How long must a uniform register wait for the trigger?", "Count incompatible overlaps and bound the second moment of the number of occurrences."),
    ],
    "When must a repair learn from the past?": [
        ("Observer.NoiseWord", "criterion", "How many noise operations suffice to contract all directions?", "Count the dimensions preserved by every word up to a fixed length."),
        ("Observer.NoiseQubit", "three_qubit", "Why do three qubit operations suffice?", "Use Kraus products to rule out a channel that preserves only a plane."),
        ("Observer.NoiseWordExample", "shortest_contraction", "Can a qubit really need three operations?", "Dephase, rotate by Hadamard, then dephase again. Check every shorter word."),
        ("Observer.ResetRank", "one_order", "Which two dimensions escape one order of reset tests?", "Solve for the two free entries of a complex cross matrix."),
        ("Observer.ResetRank", "both_orders", "When do all sixteen dimensions become visible?", "Apply both test orders to one common matrix, then solve for the remaining two entries."),
        ("Observer.ResetAlternatives", "at_most_two", "How many laws pass all the paired matrix tests?", "Trace against inverse Gram matrices and count orthogonal columns."),
        ("Observer.Scheduled", "minimum", "How many dates require a history-dependent encoding?", "Pair adversarial inputs on scheduled dates and construct a three-state policy."),
        ("Observer.Scheduled", "clock_threshold", "What if the response also follows a fixed schedule?", "Force one shared mistake across each pair of histories and alternate the guesses in two blocks."),
    ],
    "What does it take to prepare the apparatus?": [
        ("Observer.Formation", "kl_le_loss", "How does Hellinger loss control relative entropy?", "Use a common tangent and a second moment to keep the logarithmic correction."),
        ("Observer.FormationRecovery", "formation", "How does a recovery guarantee constrain preparation?", "Interpolate to a nonnegative coefficient before applying the fidelity triangle."),
        ("Observer.FormationException", "no_linear_bound", "When does a linear entropy bound fail?", "Compare binary entropy near zero with the cost of mixing two positive eigenvalues."),
        ("Observer.ColdSupply", "weighted_identity", "How much energy does a mismatch between two routes cost?", "Separate the anchor profile from the squared differences along each route."),
        ("Observer.ColdSupply", "sine_rigidity", "Which states attain the two-route energy bound?", "Take out the sine profile. Each remaining vector must agree with its neighbor and be fixed by its contact."),
        ("Observer.ColdTime", "first_hit", "Which spectral bounds set the time of a correlation drop?", "Use the first two energy-change moments to bracket the first crossing."),
        ("Observer.PhaseFilter", "average", "How does a phase register suppress coherent returns?", "Average over more roots of unity than there are steps to isolate unmarked histories."),
        ("Observer.QuietBranch", "balance", "How far can a sequence of missed triggers move the state?", "Subtract a real multiple of the surviving branch from the nominal state and telescope the orthogonal splits."),
        ("Observer.MarkedReturn", "accounting", "How tight is the error bound after phase averaging?", "Telescope the missed projections at half amplitude and keep both remainder terms."),
    ],
    "What can a single return test?": [
        ("Observer.Receiver", "projection_loss", "What amplitude did the receiver actually lose?", "Write the shortfall as a sum of squared residuals in the message blocks."),
        ("Observer.Receiver", "mode_stationary", "Does one persistent ray fix a marginal?", "Use the zero projection loss separately on each message."),
        ("Observer.Receiver", "matched_receiver", "Which receiver can maintain a full rank reference?", "Factor the persistent matrix and solve for the receiving blocks in that frame."),
        ("Observer.Receiver", "wrong_adjoint", "Can a normalized receiver double the input weight?", "Test the misplaced adjoint on a two-level reset channel."),
        ("Observer.ReturnLoss", "persistence_iff_span", "Which directions must two paths agree on to avoid any loss?", "Telescope escaped squared norms and extend equality over the orbit span."),
        ("Observer.ReturnLoss", "orbit_error_sum_sq", "What controls the displacement of a returning packet?", "Use isometry and sum Cauchy–Schwarz estimates over the observed orbit."),
        ("Observer.DarkPort", "time_average_bound", "How often must a coupled failure port be occupied?", "Use the nearest energy gap and average the normalized mode bounds under a dephasing identity."),
        ("Observer.DarkPort", "two_dark_lines", "When do two dark energy lines force an affine contact to vanish?", "Evaluate the affine operator on two distinct eigenvalues."),
    ],
    "How much data determines an action?": [
        ("Observer.Inverse", "two_times", "When do two samples identify a continuous additive action?", "Use independent times to exclude a cyclic equality subgroup."),
        ("Observer.Inverse", "error", "How do residual errors affect iterative reconstruction?", "Separate geometric decay from the amplified data error."),
        ("Front.Position", "position_rank", "Can mean position distinguish every binary state?", "Recover three coordinates or exhibit a missed antipodal pair."),
        ("Flight.Minimum", "three_fail", "Why do three sizes leave blind frequencies?", "Fit three integer resonances on a future light cone."),
        ("Flight.Stability", "stable_on_compact", "Can four sizes recover a coefficient in the presence of error?", "Remove the zero singularity and bound the decoder on a compact set."),
    ],
    "How can a spectral channel be excluded?": [
        ("Radiation.Basis", "all_screens", "Does shear cancellation depend on the transverse basis?", "Split a transverse vector and handle the collapsed axis separately."),
        ("Radiation.Silence", "silence", "When does silence eliminate measured sector weight?", "Lift a witness to an open patch and use positive measure."),
        ("Front.Retarded", "finite_speed", "Do two finite speed limits allow different responses away from contact?", "Eliminate a polynomial ambiguity on an exterior patch."),
        ("Gravity.Ward", "gauge", "Which symbol shifts are invisible?", "Expand the divergence and cancel the contracted terms."),
        ("Observer.Residues", "noHidden", "Can nonnegative channels cancel a positive signal?", "Separate products with strictly positive factors."),
        ("Collision.Matrix", "certificate", "What do the tested rows imply?", "Verify an integer combination of rows in the kernel."),
    ],
    "What can be optimized or counted exactly?": [
        ("BeforeObservers.Maintenance", "maintenance_peak", "Which support reaches the maintenance maximum?", "Concentrate graph weights on a largest clique."),
        ("Autonomy.Intervals", "optimal_intervals", "Where should a fixed budget of splits be placed?", "Rewrite the interval objective in terms of boundary counts."),
        ("Formation.FirstPassage", "aligned_duration", "How long does the four-slot chain take?", "Sum the first-hit law using a geometric survival bound."),
        ("Fifty.Expected", "expected_prices", "Can randomization lower the audit cost in the two examples?", "Compare decision trees on almost every random tape."),
        ("TwoDeletions.Uniform", "bracket", "How tightly can two-deletion certificates be bounded?", "Compare a lower construction with a uniform pruning bound."),
    ],
}


def route_rows(paths, declarations):
    lookup = {(d.module, d.name.rsplit(".", 1)[-1]): d for d in declarations
              if d.kind in ("theorem", "lemma") and d.access == "public"}
    for heading, rows in ROUTES.items():
        for suffix, key, question, method in rows:
            module = BASE + "." + suffix
            if (module, key) not in lookup:
                raise ValueError(f"Update missing map entry {suffix} {key}")
            d = lookup[(module, key)]
            yield heading, suffix, key, question, method, d.name, paths[module], d.line


def check_edges(graph, pairs):
    for a, b in pairs:
        if b not in graph[a]:
            raise ValueError(f"Map needs revision. Missing edge {a} to {b}")


def guide(paths, requires, declarations, data):
    rows = list(route_rows(paths, declarations))
    proof = data["theorems"]
    check_edges(requires, [(BASE + ".Work." + a, BASE + ".Work." + b) for a, b in [
        ("Gram", "Modes"), ("Synthesis", "Modes"), ("Modes", "Gradient"), ("Gradient", "Meter")]])
    chain = ["silence", "orbit_nonzero", "patch", "every_shell", "bright_energy"]
    check_edges({k: v["direct"] for k, v in proof.items()},
                [("Distinctions.Radiation." + a, "Distinctions.Radiation." + b)
                 for a, b in zip(chain, chain[1:])])
    clock_edges = [
        ("ForcedClock.first_hit_obstruction", "FirstHit.all_ages"),
        ("ForcedClock.first_hit_obstruction", "ForcedClock.prefix_loss"),
        ("ForcedClock.prefix_loss", "ForcedClock.width"),
        ("ForcedClock.width", "AgeRecord.dimension_bound"),
        ("ForcedClock.width", "ForcedClock.some_label"),
        ("ForcedClock.forced_clock", "ForcedClock.some_label"),
        ("ForcedClock.forced_clock", "AgeRecord.age_readout"),
        ("ForcedClock.some_label", "ForcedClock.mean_bound"),
        ("ForcedClock.unread_loss", "ForcedClock.mean_bound"),
        ("ForcedClock.unread_loss", "Retirement.weighted_lower_bound"),
        ("ForcedClock.mean_bound", "VirtualTest.error_bound"),
    ]
    check_edges({k: v["direct"] for k, v in proof.items()},
                [(BASE + ".Observer." + a, BASE + ".Observer." + b) for a, b in clock_edges])
    direct = sum(len(v["direct"]) for v in proof.values())
    helper = sum(len(v["via_helpers"]) for v in proof.values())
    body = [f"""# Explore the Lean proofs

This index covers the [shared library](../../distinctions-lean/README.md).
For earlier projects, see [the foundations map](../FOUNDATIONS.md).
Choose a question below or search the [techniques table](methods.tsv). Each result link
opens its declaration at the first line.
Read the variables and assumptions above it as well. A named theorem can still require an
experimental hypothesis, an external bound or a finite-dimensional model.

**{len(proof):,} named theorems and lemmas** in {len(paths)-1} source modules.
The kernel also sees {data["kernel_theorem_count"]-len(proof):,} additional theorem
declarations, including generated helpers. These counts include private results.
[Declarations](declarations.tsv) also lists definitions, structures, inductive types and
abbreviations. [Module relationships](modules.tsv) includes the import-only root.
[Theorem relationships](proofs.json) records {direct:,} direct references and {helper:,}
additional pairs connected through generated proof helpers.

## Reading the arrows

An arrow goes from a result to something it uses. These two maps answer different questions.

**Which theorems does the proof use?** This selected chain follows direct references in the
elaborated proof terms. Each step highlights one ingredient of a proof that can also use other premises.

```mermaid
flowchart TD
    A["silence"] --> B["orbit_nonzero"]
    B --> C["patch"]
    C --> D["every_shell"]
    D --> E["bright_energy"]
```

Read upward to reconstruct the argument. A nonzero energy witness yields two detector
tests on a shell. Full support, continuity and the zero-fee conditions force nonzero
payment on that shell. Exact silence then excludes the tested measure.

For example, [the shell witness](../../distinctions-lean/Distinctions/Radiation/Shell.lean)
produces a nonzero value in every positive radial interval. The next
[continuity argument](../../distinctions-lean/Distinctions/Radiation/Patch.lean) makes it
visible on a set of positive measure under the full-support hypothesis. A single nonzero
point would be insufficient for a continuous distribution.

**Where does the clock enter?** Each arrow here is checked against the proof terms
when this page is generated. The [worked example](../../Books/CLOCKS.md)
explains the assumptions that enter at each fork.

```mermaid
flowchart TD
{chr(10).join('    ' + a.split('.')[-1] + ' --> ' + b.split('.')[-1] for a, b in clock_edges)}
```

Read the three starting points separately. The first-hit obstruction needs
a stopping law with full support. The age readout uses exact service.
The quantitative unread loss uses a geometric law and a phase budget.

**Which files do I need?** The arrows below are direct imports in the return-meter library.
A file import alone says nothing about which proof terms use a specific result.

```mermaid
flowchart TD
    A["Work.Synthesis"] --> C["Work.Modes"]
    B["Work.Gram"] --> C
    C --> D["Work.Gradient"]
    D --> E["Work.Meter"]
```

Start with [the public contract checks](../../distinctions-lean/Distinctions/Checks/Contracts.lean)
to see how application hypotheses are tested in Lean.
"""]
    for title in ROUTES:
        body += [f"## {title}\n", "| Question | Lean result | Technique |", "| --- | --- | --- |"]
        for heading, _, key, question, method, _, path, n in rows:
            if heading == title:
                body.append(f"| {question} | [`{key}`](../../{path}#L{n}) | {method} |")
        body.append("")
    body.append("""## Search from the repository root

These commands run on the Python standard library. Module and theorem arguments can be
full names or unique dotted suffixes. Search results include the repository path and line.

```sh
python3 tools/index_lean.py --find dimension_three
python3 tools/index_lean.py --topic "data processing"
python3 tools/index_lean.py --imports Memory.Selection
python3 tools/index_lean.py --used-by Flight.Windows
python3 tools/index_lean.py --module-path Work.Clock Core.FiniteProbInfo
python3 tools/index_lean.py --proof Radiation.silence
python3 tools/index_lean.py --cited-by Blind.order_iff
python3 tools/index_lean.py --path Radiation.silence Radiation.bright_energy
```

- **Search.** Join the methods and declarations tables by `name`. These are the keys in the
  `theorems` object of the proof graph. Paths are relative to the repository root. The
  question and technique descriptions are curated reading suggestions. To connect a paper
  to a proof, match `declaration` in the [systems table](../systems.tsv) to `name` in
  the declarations table. The `lean_scope` column describes what the proof covers.
- **Source locations.** The scanner follows the library’s line-oriented declaration style,
  including namespaces, sections, nested comments and private names. Line numbers start at one.
  Anonymous examples, instances and generated declarations have no source rows. Private names
  are local search labels. They cannot be imported as a public API.
- **Imports.** The two final columns of the module table contain space-separated direct
  module names within this project. External packages are outside this table.
- **Theorem references.** The [Lean exporter](../../tools/LeanProofs.lean) inspects the proof
  expression of every theorem in the compiled library. `direct` lists named project theorem
  constants in that expression. `via_helpers` adds first named theorems reached by following
  only generated theorem helpers. An edge present both ways is listed once under `direct`.
  The map omits references through definitions, type-only dependencies and upstream libraries.
  It records how this proof was written. It cannot tell whether a different proof could avoid
  a premise. Use the library’s dependency audit and kernel replay for verification.

## Refresh and check

For a fast consistency check run `python3 tools/index_lean.py --check`. It checks the source
inventory, input digest, selected diagram edges and generated files. To verify the proof graph
itself, rebuild Lean and compare a fresh export. Start in the repository root with the pinned
dependencies available.

```sh
cd distinctions-lean
lake build
lake env lean --run ../tools/LeanProofs.lean | python3 ../tools/index_lean.py --kernel --check
```

Remove `--check` from the last command to regenerate after a source edit. To change the reading
paths, edit `ROUTES` in [the generator](../../tools/index_lean.py) and run it with no options.
""")
    return "\n".join(body)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    queries = parser.add_mutually_exclusive_group()
    queries.add_argument("--check", action="store_true", help="fail on stale or missing files")
    queries.add_argument("--find", metavar="TEXT", help="search declaration and module names")
    queries.add_argument("--topic", metavar="TEXT", help="search questions, methods and featured results")
    queries.add_argument("--imports", metavar="MODULE", help="show direct local imports")
    queries.add_argument("--used-by", metavar="MODULE", help="show direct local importers")
    queries.add_argument("--proof", metavar="THEOREM", help="show referenced project theorems")
    queries.add_argument("--cited-by", metavar="THEOREM", help="show project theorems using this theorem")
    queries.add_argument("--module-path", nargs=2, metavar=("FROM", "TO"), help="find a shortest local import path")
    queries.add_argument("--path", nargs=2, metavar=("FROM", "TO"), help="find a shortest theorem reference path")
    parser.add_argument("--kernel", action="store_true", help="read fresh LeanProofs.lean output from stdin")
    args = parser.parse_args()
    paths, requires, users, declarations = read_library()
    index = {d.name: d for d in declarations}

    def location(d):
        return f"{paths[d.module]}:{d.line}"

    if args.kernel and any((args.find, args.topic, args.module_path, args.imports, args.used_by,
                            args.proof, args.cited_by, args.path)):
        parser.error("--kernel only supports regeneration or --check")
    if args.find:
        needle = args.find.casefold()
        found = [d for d in declarations if needle in d.name.casefold() or needle in d.module.casefold()]
        for d in found:
            print(d.name, d.kind, d.access, location(d), sep="\t")
        return 0 if found else 1
    if args.topic:
        found = False
        for heading, _, key, question, method, name, path, n in route_rows(paths, declarations):
            if args.topic.casefold() in " ".join([heading, question, method, name]).casefold():
                print(name, question, method, f"{path}:{n}", sep="\t")
                found = True
        return 0 if found else 1
    if args.module_path:
        for m in route(requires, *args.module_path):
            print(m, paths[m], sep="\t")
        return 0
    if args.imports or args.used_by:
        graph = requires if args.imports else users
        module = resolve(args.imports or args.used_by, graph)
        for neighbor in sorted(graph[module]):
            print(neighbor, paths[neighbor], sep="\t")
        return 0

    data = load_graph(paths, declarations, args.kernel)
    validate_graph(data, requires, declarations)
    if args.proof or args.cited_by or args.path:
        graph = {k: row["direct"] + row["via_helpers"] for k, row in data["theorems"].items()}
        if args.path:
            names = route(graph, *args.path)
            pairs = zip(names, names[1:])
        else:
            key = resolve(args.proof or args.cited_by, graph)
            links = neighbors(graph, key, args.cited_by)
            pairs = ((v, key) if args.cited_by else (key, v) for v in links)
        if args.path and len(names) == 1:
            print(names[0], location(index[names[0]]), sep="\t")
        for source, target in pairs:
            label = "direct" if target in data["theorems"][source]["direct"] else "via_helpers"
            print(source, label, target, location(index[source if args.cited_by else target]), sep="\t")
        return 0

    files = tables(paths, requires, users, declarations)
    files["proofs.json"] = proof_text(data)
    files["README.md"] = guide(paths, requires, declarations, data)
    if args.check:
        stale = [f for f, expected in files.items() if not (MAP / f).is_file()
                 or (MAP / f).read_text(encoding="utf-8") != expected]
        if stale:
            raise ValueError(f"Stale files in maps/lean: {', '.join(stale)}")
    else:
        MAP.mkdir(parents=True, exist_ok=True)
        for filename, text in files.items():
            (MAP / filename).write_bytes(text.encode("utf-8"))
    print(f"{len(paths)-1} source modules plus root, {len(declarations)} named declarations, "
          f"{len(data['theorems'])} named proofs")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError) as exc:
        sys.exit(str(exc))
