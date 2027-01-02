# Verification guide for the vacancy, the repair clock and the waiting problem

Matthew Houston and the Distinctions collaboration · Lean XXIX · 1 January 2027

Start with [Two local comparisons certify a change of every mobile partner](Lean_to_Common_World_XXVIII.md). Section 1 gives the certificate. Section 5 asks how long a prepared job can run on the same sites once a surface has formed.

For the latest additions see [finite witness identities](WitnessBit.md), [work and receipts](Headline.lean), [uniform sources](UniformService.lean), [dense gas](DenseForce.lean), [continuation](ContinuationBound.lean), [carrying a past](PastCarry.lean) and [scheduling](WorkService.lean). The [companion guide](../Formation/README.md) separates the finite identities from the limiting arguments.

**Lean 4.19.0 and Std** · 182 proof modules · 2,709 named proofs, including private lemmas · 7,561 declarations replayed, including generated theorems. Seven modules add 169 named proofs to the previous edition. The [index](THEOREMS.tsv) reports transitive dependencies. [Verified output](VERIFIED.txt) gives the build record.

## How to reproduce the checks

Use Python 3.11 or newer with Lean 4.19.0 on PATH. From this folder run

~~~sh
sha256sum -c --quiet SHA256SUMS
python3 -B check.py --examples
python3 -B gate_check.py | cmp - GATE.txt
python3 -B check.py --new
python3 -B check.py
~~~

The examples include the [matching, marks and pulses](renewal_check.py) and the [42-state graph](file_check.py). Their joint output must match [REPLAY28.txt](REPLAY28.txt) byte for byte. The new build includes its earlier dependencies. The last command checks all 182 modules, compiles with warnings treated as errors, audits dependencies, replays the declarations in a fresh kernel and compares the named proofs with the index. It rejects proof placeholders and additional axioms. The standard dependencies that occur are Classical.choice, Quot.sound and propext. No Mathlib installation is required here.

For the optional wave experiments, run `python3 -B renewal_wave.py --full` with NumPy and SciPy. The largest calculation uses a cycle with 16,773,120 amplitudes. [Recorded output](NUMERICS.txt) gives floating-point comparisons. These numbers can vary in the last digits and are outside the exact replay.

## What follows from which assumptions?

| Question | Checked statements | What remains supplied |
|---|---|---|
| Can two local reports certify complete turnover? | [Receiver.sound](LocalWitness.lean) uses the two possible displacements. [Completion.valid](CompletionGate.lean) certifies a change relative to launch. | One vacancy, preserved order, a compatible four-color convention and a valid comparison. A quiet gate need not mean that a partner stayed. |
| Is a second clock needed to control a reversible payload? | [The transfer rule](CompletionGate.lean) telescopes along paths that reverse and acts only at the two boundary claimants. | A modified coupling, an occupied payload and its inverse operation. Exit undoes entry. |
| When must the two signal speeds agree? | [The mass bound](Cone.md) and [joint implication](FinalChain.lean) combine local reception with single-cone selection and the signed matching. | Shell concentration, the physical readout formula and the two-field dispersion relation. |
| Can the moving table support repeated readings? | [Packet arithmetic](PacketBudget.lean), [history bound](RenewalAudit.lean) and [geometry](Vacancy.md) apply to both signed branches of a real launch. | The Fourier estimate, the prepared packet and the prescribed coarse tests. The staggered material is inactive. |
| Can a job use that table? | [LXVII assembly](R67Chain.lean) proves the deck, register, reflection and matrix implications. [MatchingBridge](MatchingBridge.lean) identifies each recipient, the vacancy and the chart. [Strip.robust](SafeStrip.lean) proves that one source keeps all its recipients through an entire neighborhood of either launch. | A timed excitation and special old registers. The long-time work bound is analytical. Passage of an active job through complete replacement remains open. |
| Can a sorted file be reached but remain partly invisible? | [Sorting and local tests](Encounter.md) and [integer certificate](BlockedFile.lean) for the invisible weight 54/1483. [Waiting bounds](Waiting.md) give the finite rank cost of availability. | The Hamiltonian interpretation and spectral averaging. Existence of a legal path alone does not force complete quantum reception. |
| Can a repair clock distinguish every date? | [The public repair streams](Shared.md) and [finite ring](SharedCycle.lean) return after a circuit, with a parity correction at half a circuit. | An external date beyond the public period requires more evidence. |

## Reusing the earlier results

Follow [repaired paths](Earlier.md), [direction](Direction.md), [maintenance](Drive.md), [the resident reader](Reader.md), [slow records](Slow.md) and [comparisons](Comparison.md) in order. Each earlier count describes its own stage. Use the index here for the cumulative set. A short file name is meaningful within this build. Older independent projects can have modules with the same name.

The [source ledger](SOURCES.tsv) records input archive hashes. Adaptations of four shared-past files remove diagnostic commands. For LXVII the six files have an R67 prefix, the Renewal namespace becomes R67, a dihedral associativity lemma has a distinct name, and the diagnostic print is omitted. In particular, dihedral reflection histories and the four-dimensional root lattice are separate constructions.

Matthew Houston set the broad direction. ChatGPT Astra 6.3 led the mathematics, posed most technical questions and refined them as it tested candidate answers. It developed and checked the extensions. Gemini Neon reviewed the work and helped coordinate the project. The research note identifies the paper inputs and separates finite proofs, written estimates and numerical controls.
