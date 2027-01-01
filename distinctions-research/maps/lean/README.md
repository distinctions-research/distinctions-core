# Explore the Lean proofs

This index covers the [shared library](../../distinctions-lean/README.md).
For earlier projects, see [the foundations map](../FOUNDATIONS.md).
Choose a question below or search the [techniques table](methods.tsv). Each result link
opens its declaration at the first line.
Read the variables and assumptions above it as well. A named theorem can still require an
experimental hypothesis, an external bound or a finite-dimensional model.

**7,109 named theorems and lemmas** in 858 source modules.
The kernel also sees 8,869 additional theorem
declarations, including generated helpers. These counts include private results.
[Declarations](declarations.tsv) also lists definitions, structures, inductive types and
abbreviations. [Module relationships](modules.tsv) includes the import-only root.
[Theorem relationships](proofs.json) records 9,779 direct references and 76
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
    first_hit_obstruction --> all_ages
    first_hit_obstruction --> prefix_loss
    prefix_loss --> width
    width --> dimension_bound
    width --> some_label
    forced_clock --> some_label
    forced_clock --> age_readout
    some_label --> mean_bound
    unread_loss --> mean_bound
    unread_loss --> weighted_lower_bound
    mean_bound --> error_bound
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

## When does a finite experiment give the whole story?

| Question | Lean result | Technique |
| --- | --- | --- |
| How many sites suffice to match every observation through a deadline? | [`ordinary`](../../distinctions-lean/Distinctions/Observer/RallySize.lean#L27) | Copy the backward cone. Recover all source bits with a sweep and test a single isolated bit. |
| How small a world can reproduce one reversible experiment? | [`reversible`](../../distinctions-lean/Distinctions/Observer/RallySize.lean#L46) | Copy a middle slice and rewind the decisions. Two outward probes obstruct shorter periods. |
| Can one wave force the bound at every deadline? | [`sharp`](../../distinctions-lean/Distinctions/Observer/RallyOddWaveSharp.lean#L91) | Read a neighbor by differencing toggles. Recover the middle interval one layer at a time. |
| How much changes if the ring must be ready before a private choice? | [`blind`](../../distinctions-lean/Distinctions/Observer/RallyBlind.lean#L157) | Choose two possible sites that the shorter period identifies and shift them into view. |
| Can a fair coin expose a three-site imitation? | [`three_sites`](../../distinctions-lean/Distinctions/Observer/RallyBlind.lean#L348) | Score the four pairs of world and direction and force a match on one direction. |
| What are the best odds of detecting a finite ring? | [`minimax`](../../distinctions-lean/Distinctions/Observer/RallyChoices.lean#L151) | Run one reversible shift per binary coordinate of a private setting. Only one codeword can match. |
| Why can a random side keep three quarters of a sign? | [`fair_side`](../../distinctions-lean/Distinctions/Observer/RallyCarriers.lean#L92) | Sum the squared integer amplitudes over both positions and average the mixed input. |
| When must a box contain at least one failed transaction? | [`formation`](../../distinctions-lean/Distinctions/Observer/RallyFormation.lean#L80) | Combine the one-site overlap, endpoint independence and an envelope for exceptional samples. |
| How often do the same two bodies meet again? | [`return_law`](../../distinctions-lean/Distinctions/Observer/RallyGasRuns.lean#L195) | Propagate two readers along the two crossing trails and count with Fibonacci numbers. |
| How many further reunions can the first pair expect? | [`mean_certificate`](../../distinctions-lean/Distinctions/Observer/RallyGasMean.lean#L60) | Telescope a quadratic expression in consecutive Fibonacci numbers and bound the remainder. |
| How often is the departing pair a working reader? | [`working_count`](../../distinctions-lean/Distinctions/Observer/RallyTransferStrip.lean#L126) | Permute the visitors through a fixed strip and count the successful exits. |
| Does a working successor tell us who its parent was? | [`successor_posterior`](../../distinctions-lean/Distinctions/Observer/RallyTransferAncestry.lean#L125) | Reverse every history compatible with a specified exit pair and count the six-encounter relays. |
| Can a relay turn through earlier departures and keep working? | [`route_rates`](../../distinctions-lean/Distinctions/Observer/RallyTransferTurn.lean#L220) | Propagate the conditional key distribution across the moving cut. |
| How many working pairs do the different parents account for? | [`accounting`](../../distinctions-lean/Distinctions/Observer/RallyTransferRoots.lean#L135) | Multiply the density of roots by the expected number of working nodes. |
| Can the next reunion become less likely after repair? | [`reversal`](../../distinctions-lean/Distinctions/Observer/RallyLostThird.lean#L108) | Condition on three returns and restored channels, then count the hidden mark values. |
| When does a full return restore the distribution of marks? | [`regeneration`](../../distinctions-lean/Distinctions/Observer/RallyLostReverse.lean#L175) | Reverse complete histories and relabel the two low bits. |
| What controls the tail of a run of reunions? | [`means`](../../distinctions-lean/Distinctions/Observer/RallyLostMean.lean#L127) | Use the finite transition recurrence and a geometric estimate on the residual. |

## What can a record preserve?

| Question | Lean result | Technique |
| --- | --- | --- |
| How much information survives a deterministic report? | [`kl_map_le`](../../distinctions-lean/Distinctions/Core/FiniteProbInfo.lean#L168) | Apply log-sum on each fiber. |
| When is the information loss zero? | [`sufficient_iff`](../../distinctions-lean/Distinctions/Forgetting/Conditional.lean#L79) | Check likelihood ratios within live fibers. |
| How many hidden directions can be read? | [`response_rank_nullity`](../../distinctions-lean/Distinctions/Records/Response.lean#L188) | Split a linear map into its kernel and image. |
| Which reversals cost nothing? | [`cost_eq_zero_iff`](../../distinctions-lean/Distinctions/Arrow/Cost.lean#L110) | Compare ordered edge laws using relative entropy. |
| How does parity begin to carry information? | [`information_limit`](../../distinctions-lean/Distinctions/Emergence/Information.lean#L103) | Cancel first derivatives across placements. |
| When does a compressed operator commute with a record? | [`compressed_term`](../../distinctions-lean/Distinctions/Observer/Weight.lean#L13) | Move the record projector through the encoder and decoder. |
| Can local calibration errors accumulate? | [`path_bound`](../../distinctions-lean/Distinctions/Scale/Chain.lean#L38) | Transport each error by a contraction and sum the bounds. |
| Can five detours tolerate two damaged inputs? | [`few_bad_routes`](../../distinctions-lean/Distinctions/Before/Repair.lean#L16) | Count the bad votes using injectivity. |

## How do geometry and dimension follow from readout?

| Question | Lean result | Technique |
| --- | --- | --- |
| When does a comparison admit an orthogonal model? | [`comparison_iff`](../../distinctions-lean/Distinctions/Comparison/Representation.lean#L129) | Construct a cyclic space from a positive kernel. |
| Can one space reproduce both binary and remote outcomes? | [`finite_commuting`](../../distinctions-lean/Distinctions/Probe/FiniteCommuting.lean#L39) | Represent subkernels by effects in finite rank. |
| When do operational states form a ball? | [`geometry`](../../distinctions-lean/Distinctions/Memory/Geometry.lean#L59) | Combine boundary coverage with invariant coordinates. |
| Why is a continuous one-parameter group differentiable? | [`one_parameter_diff`](../../distinctions-lean/Distinctions/Fresh/OneParameter.lean#L15) | Average near the identity and invert the average. |
| What forces the first marginal to depend on the other wire? | [`alpha_nonzero`](../../distinctions-lean/Distinctions/Marginals/Motion.lean#L49) | Show that decoupled motion would preserve purity. |
| How much motion must physically be available? | [`three_of_orbit`](../../distinctions-lean/Distinctions/Intertwiner/OrbitSpan.lean#L66) | Span conjugates of the available generator. |
| When does a skew intertwiner force dimension three? | [`dimension_three`](../../distinctions-lean/Distinctions/Dimension/Three.lean#L99) | Prove the three-axis coordinate map is bijective. |
| Which dimensions survive the reader test? | [`bit_or_three`](../../distinctions-lean/Distinctions/Memory/Selection.lean#L41) | Combine spectator control, a residual trace and the orbit argument. |
| Can a joint test distinguish the order of locally invisible operations? | [`order_iff`](../../distinctions-lean/Distinctions/Blind/Selection.lean#L35) | Test commutation up to a phase on the binary fiber. |
| When can the weakest directional response attain its bound? | [`sharp_iff`](../../distinctions-lean/Distinctions/Blind/Minimax.lean#L148) | Compare three basis measurements with the velocity budget. |
| How does external prediction error constrain a Bell test? | [`external_witness`](../../distinctions-lean/Distinctions/Physics/Witness.lean#L56) | Use commutation of separate fragments and convert bias to error. |

## What can move, and what does a return cost?

| Question | Lean result | Technique |
| --- | --- | --- |
| When is a balanced weight possible? | [`reconstruct_iff`](../../distinctions-lean/Distinctions/Capacity/Reconstruction.lean#L64) | Integrate gains along paths and check closed loops. |
| How many steps buy certainty along a serial relay? | [`serial_certainty`](../../distinctions-lean/Distinctions/Cones/Serial.lean#L32) | Combine a per-stage constraint with an attaining allocation. |
| When must the limiting signal vanish? | [`scaled_circuit`](../../distinctions-lean/Distinctions/Front/Scaling.lean#L36) | Propagate an exponential norm bound through ordered stages. |
| How can zero weighted work bound propagation? | [`work_cone`](../../distinctions-lean/Distinctions/Observer/Horizon.lean#L525) | Combine commutator cuts with derivative bounds. |
| When is a bilinear charge symmetric and positive? | [`reciprocity`](../../distinctions-lean/Distinctions/Closure/Ordered.lean#L42) | Swap terms in balanced triples. |
| How can a finite return meter be realized? | [`half_meter`](../../distinctions-lean/Distinctions/Return/Charge.lean#L59) | Reduce damage to diagonal entries and test a scalar block. |
| Which sign follows from a positive deficit? | [`virial`](../../distinctions-lean/Distinctions/Reverse/Return.lean#L59) | Compare the two terms in a virial identity. |
| Which endpoint factors cancel in a loop? | [`square`](../../distinctions-lean/Distinctions/Transport/Checks.lean#L11) | Reassociate products without commuting them. |
| When does a finite cosine spectrum have a unique meter? | [`meter_iff`](../../distinctions-lean/Distinctions/Work/Synthesis.lean#L43) | Separate frequencies by translation and integrate each mode. |
| What does perfect depth identification with survival cost? | [`perfect`](../../distinctions-lean/Distinctions/Work/Clock.lean#L149) | Apply data processing to a labelled ensemble and its marginal. |

## When must an apparatus carry a clock?

| Question | Lean result | Technique |
| --- | --- | --- |
| Can a task force a clock without asking for one? | [`forced_clock`](../../distinctions-lean/Distinctions/Observer/ForcedClock.lean#L90) | Combine the virtual output error with a single readout that separates all ages of one label. |
| How much room does exact service through N steps require? | [`width`](../../distinctions-lean/Distinctions/Observer/ForcedClock.lean#L102) | Use positive failure at launch to count N + 1 independent orbit vectors. |
| How soon must a finite apparatus expose a failure? | [`first_hit_obstruction`](../../distinctions-lean/Distinctions/Observer/ForcedClock.lean#L134) | Apply full support to the first D ages, then contradict the dimension bound. |
| Does an unread retirement time erase the error floor? | [`unread_loss`](../../distinctions-lean/Distinctions/Observer/ForcedClock.lean#L152) | Pass the virtual test through a finite sum of rotating amplitudes and average over labels. |
| Which one-call input condition is enough? | [`balanced_input`](../../distinctions-lean/Distinctions/Observer/ForcedClock.lean#L47) | Sum the increments before applying the common isometry. |
| What does the gap above minimum error measure? | [`stability`](../../distinctions-lean/Distinctions/Observer/VirtualTest.lean#L119) | Complete separate squares on the common direction and on differences among labels. |
| Can a nearly optimal decoder keep a record of the label? | [`record_cost`](../../distinctions-lean/Distinctions/Observer/VirtualTest.lean#L173) | Read the excess as a variance penalty plus a signed input correction. |
| How much of a state escapes the later span? | [`residual_sq_eq`](../../distinctions-lean/Distinctions/Observer/AgeRecord.lean#L174) | Pull the span back along an isometry to the positive powers at launch. |
| How can one measurement read every permitted age? | [`age_readout`](../../distinctions-lean/Distinctions/Observer/AgeRecord.lean#L251) | Construct a reverse Gram–Schmidt basis and use Parseval on the occupied span. |
| Which stopping laws come from a monitored return? | [`mixture`](../../distinctions-lean/Distinctions/Observer/FirstHit.lean#L76) | Subtract consecutive survival norms in the orthogonal eigenvector expansion. |
| Can a delayed first hit skip a positive age? | [`all_ages`](../../distinctions-lean/Distinctions/Observer/FirstHit.lean#L89) | One active mode survives at every finite step under the positive real part condition. |
| What positive-age cost follows from a finite set of poles? | [`packet_tail`](../../distinctions-lean/Distinctions/Observer/Retirement.lean#L172) | Remove one pole with a two-output filter and telescope the energy. |
| When is the geometric loss bound sharp? | [`geometric_attained`](../../distinctions-lean/Distinctions/Observer/Retirement.lean#L403) | Sum roots of unity to put all errors at multiples of the phase count. |
| Which pace harmonic survives a primitive cycle? | [`primitive_rigidity`](../../distinctions-lean/Distinctions/Observer/Pace.lean#L103) | Force the low weights to vanish and propagate the slope by residue class. |
| Can higher harmonics survive when the period is repeated? | [`nonprimitive_example`](../../distinctions-lean/Distinctions/Observer/Pace.lean#L129) | Support linear weights only on multiples of the chosen harmonic. |

## What changes when the missed routes escape?

| Question | Lean result | Technique |
| --- | --- | --- |
| What can a hidden probe distinguish at perfect half transfer? | [`missed_records_equal`](../../distinctions-lean/Distinctions/Observer/Shutter.lean#L166) | Use the common stay vector to compare route-diagonal expectations. |
| How much motion is compatible with zero wrong moves? | [`mixed_zero_wrong_quarter`](../../distinctions-lean/Distinctions/Observer/Shutter.lean#L323) | Positive dephasing forces each wrong route contribution to vanish separately. |
| How much dephased error does an ideal half transfer incur? | [`dephased_wrong_lower`](../../distinctions-lean/Distinctions/Observer/Shutter.lean#L277) | Sum the missed-route bounds against the common stay vector. |
| Can the quarter cost be attained? | [`optimal_attains`](../../distinctions-lean/Distinctions/Observer/Shutter.lean#L448) | Add one orthogonal direction to complete the four measurement vectors. |
| What accuracy buys back a half transfer? | [`small_noise_construction`](../../distinctions-lean/Distinctions/Observer/Shutter.lean#L485) | Perturb the projection vectors while preserving orthogonality. |

## Whose tests must survive the handoff?

| Question | Lean result | Technique |
| --- | --- | --- |
| Can global access undo a successor’s test? | [`protected_cap`](../../distinctions-lean/Distinctions/Observer/ProtectedReadout.lean#L40) | Derive componentwise commutation from three probability promises and isolate each missed route. |
| What does approximate preservation on definite inputs buy? | [`leakage_bound`](../../distinctions-lean/Distinctions/Observer/PreservedTest.lean#L47) | Split the commutator into two orthogonal leakage terms and sum over all outcomes. |
| When can the present reader leave a sharp test unchanged? | [`preserves_iff`](../../distinctions-lean/Distinctions/Observer/PreservedTest.lean#L88) | Examine forbidden outcomes on both definite sectors separately. |
| Can three future tests identify the preceding one? | [`previous`](../../distinctions-lean/Distinctions/Observer/ThreeTests.lean#L45) | Use the inverse stroke relation to derive a third-order recurrence in a real algebra. |
| When do hypothetical repeated tests exclude a dark component? | [`live_of_eventual`](../../distinctions-lean/Distinctions/Observer/Successor.lean#L59) | Preserve its inner product along the surviving orbit and use arbitrarily small survival. |
| Why can a third job eliminate a missed amplitude? | [`missed_zero`](../../distinctions-lean/Distinctions/Observer/Successor.lean#L173) | Isolate a single route and show that its output lies in both a kernel and its orthogonal complement. |
| How does timing overlap depend on actual error? | [`binary_bound`](../../distinctions-lean/Distinctions/Observer/Forecast.lean#L48) | Keep both complementary weights when applying Cauchy–Schwarz to the two output sectors. |
| When do N binary timing choices need 2^N dimensions? | [`binary_schedules`](../../distinctions-lean/Distinctions/Observer/Forecast.lean#L91) | Use an exact separation witness for each pair to count orthogonal programs. |

## How slowly must a missed route recover?

| Question | Lean result | Technique |
| --- | --- | --- |
| Can ordinary jobs alone force slow repair? | [`service`](../../distinctions-lean/Distinctions/Observer/ThreeRepair.lean#L110) | Use three consecutive readiness tests and measure the tail on the original route. |
| Can two tests already force a long wait? | [`service`](../../distinctions-lean/Distinctions/Observer/RepairLaw.lean#L208) | Compare a wrong job with its delayed version and extract a contributing missed route. |
| What if the error vanishes? | [`finite_tail`](../../distinctions-lean/Distinctions/Observer/RepairLaw.lean#L88) | Keep the horizon arbitrary in the finite survival inequality. |
| When does a tail force a large truncated mean? | [`from_window`](../../distinctions-lean/Distinctions/Observer/RepairLaw.lean#L151) | Round the horizon down and use monotonicity of survival at earlier attempts. |
| Must the output tests obey the same dynamics? | [`previous`](../../distinctions-lean/Distinctions/Observer/ThreeRepair.lean#L44) | Transport a signed combination as a symmetric form. Only the inputs obey the recurrence. |
| How much does the third test cost in the error estimate? | [`finite`](../../distinctions-lean/Distinctions/Observer/ThreeRepair.lean#L80) | Price the three intertwining defects separately and reverse the stroke. |
| Why does each alternating round count twice? | [`survival_identity`](../../distinctions-lean/Distinctions/Observer/LocalRepair.lean#L99) | Commute the compressed forward and reverse strokes and compare their norms. |
| Why does the error grow with the square root of the round count? | [`paired_bound`](../../distinctions-lean/Distinctions/Observer/Alternating.lean#L130) | Sum removed amplitudes before moving either question through the output pairing. |
| Can a rotation estimate exploit the actual input? | [`grouped`](../../distinctions-lean/Distinctions/Observer/Reflections.lean#L137) | Write the active component as a difference of successive rotations of a half-length vector. |
| How does differencing change a weighted rotation sum? | [`commutator_two`](../../distinctions-lean/Distinctions/Observer/RotationSum.lean#L117) | Telescope each successive difference before summing the individual defects. |
| Does a large residual require a visible tail? | [`survival_lower`](../../distinctions-lean/Distinctions/Observer/RepairTail.lean#L166) | Weight Bernoulli’s inequality by the residual in each sector before averaging. |
| What follows from the rotation amplitude comparison? | [`rotation_inverse`](../../distinctions-lean/Distinctions/Observer/RepairTail.lean#L330) | Use the finite sine remainder and choose an integer order from the total error. |
| How much signal survives equalizing two timings? | [`retained_upper`](../../distinctions-lean/Distinctions/Observer/RepairFilter.lean#L98) | Remove the direction of the difference and apply contractivity on its complement. |
| What repair rate can the proposed filters afford? | [`inverse_upper`](../../distinctions-lean/Distinctions/Observer/RepairFilter.lean#L333) | Take the larger of the rates permitted by two separately specified error certificates. |

## What if one unused connection is reversed?

| Question | Lean result | Technique |
| --- | --- | --- |
| Can a crossed miss change movement? | [`killed`](../../distinctions-lean/Distinctions/Observer/RawPairs.lean#L55) | The same difference must belong to two orthogonal output slots. |
| How many active pairs can fit? | [`count`](../../distinctions-lean/Distinctions/Observer/RawPairs.lean#L103) | Sum all pair tests through each route and charge each weight equally. |
| Does perfect averaged service force equal thirds? | [`exact_limit`](../../distinctions-lean/Distinctions/Observer/RawService.lean#L109) | Let the boundary loss approach zero before using the sharp pair count. |
| How small can a moving score be with leakage? | [`lower`](../../distinctions-lean/Distinctions/Observer/RawService.lean#L121) | Carry every contrast through the launch average before minimizing the scalar product. |
| Where do pair tests give a false guarantee? | [`pair_tests_insufficient`](../../distinctions-lean/Distinctions/Observer/RawScore.lean#L301) | Use weights seven, seven and one in fifteenths and test the missing contrast. |
| When is the score guaranteed to beat one sixteenth? | [`gram_guarantee_iff`](../../distinctions-lean/Distinctions/Observer/RawScore.lean#L352) | Reduce the Gram inequality to a dispersion bound and exhibit the equality triple. |

## What can a frequency comparison distinguish?

| Question | Lean result | Technique |
| --- | --- | --- |
| Which sign ratios survive all fundamental exchanges? | [`detailed_balance_iff`](../../distinctions-lean/Distinctions/Observer/ToneExchange.lean#L171) | Propagate the resonance identity without dividing by the smaller power. |
| Can one exchange force a common orientation? | [`pure_of_pace_exchange`](../../distinctions-lean/Distinctions/Observer/ToneExchange.lean#L215) | Combine the two pace equations with one witnessed imbalance and a resonant triple. |
| Can all three sockets use the same pulse? | [`two_tone_exchange_iff`](../../distinctions-lean/Distinctions/Observer/ToneExchange.lean#L283) | Evaluate the imaginary response of two tones at a quarter turn. |
| How can the central frequency be isolated? | [`seven_phase_filter`](../../distinctions-lean/Distinctions/Observer/ToneExchange.lean#L397) | Average seven roots of unity on the specified interval of harmonics. |
| Can a shorter weighted phase rule do the same job? | [`seven_necessary`](../../distinctions-lean/Distinctions/Observer/ToneExchange.lean#L405) | Propagate consecutive zero moments to contradict normalization. |

## How much does an unknown pairing cost?

| Question | Lean result | Technique |
| --- | --- | --- |
| What sets the overlap of two Bell strings? | [`overlap_eq`](../../distinctions-lean/Distinctions/Observer/Pairing.lean#L136) | Count labelings that stay constant on each cycle of the relative permutation. |
| How many independent Bell vectors fit around a matching? | [`span_bound`](../../distinctions-lean/Distinctions/Observer/MatchingSpan.lean#L218) | Replace one matrix unit by equality and count terms supported on the changed sites. |
| Which lists of partners have subexponential span? | [`cover_iff_span`](../../distinctions-lean/Distinctions/Observer/MatchingRate.lean#L202) | Use Hamming covers at every fixed positive relative radius and bound the binomial sum. |
| When is every mixture of matched Bell strings low in entropy? | [`entropy_iff_cover`](../../distinctions-lean/Distinctions/Observer/MatchingCriterion.lean#L45) | Bound packing by purity and bound spectral entropy by the exact span. |
| Must a mixture with little entropy fit a small space? | [`entropy_iff_span`](../../distinctions-lean/Distinctions/Observer/MatchingCriterion.lean#L50) | For Bell pairings, require a uniform entropy rate bound over all weights. It controls the exact span. |
| Can uniform laws detect a worst-case entropy rate? | [`entropy_iff_collision`](../../distinctions-lean/Distinctions/Observer/MatchingCriterion.lean#L54) | Test every nonempty subfamily using its uniform purity. |
| How can checkpoint spaces for different ages fit together? | [`grid_packing`](../../distinctions-lean/Distinctions/Observer/MixedSource.lean#L100) | Reserve a common rate margin on a finite grid and charge the intervening children. |
| What weight remains after reading symmetric flags? | [`residual_bound`](../../distinctions-lean/Distinctions/Observer/FlagReadout.lean#L171) | Bound complete positive bilinear readouts on the real ensemble and compare with coordinate readout. |

## Can a delivery train the next reader?

| Question | Lean result | Technique |
| --- | --- | --- |
| Can one population pay, replace its members and keep serving? | [`sustain`](../../distinctions-lean/Distinctions/Observer/SustainCohort.lean#L169) | Follow every charged and spent draw, including unchanged counts, through launch and turnover. |
| Can work continue after every original reader leaves? | [`billion`](../../distinctions-lean/Distinctions/Observer/SustainWindow.lean#L13) | Combine the same-run bound and the rounded risk certificate. |
| How much work must the successors have done? | [`billion_sales`](../../distinctions-lean/Distinctions/Observer/SustainWindow.lean#L22) | Subtract the maximum possible credit at turnover from the remaining tolls. |
| How much capital buys a start from disorder? | [`population`](../../distinctions-lean/Distinctions/Observer/SustainTail.lean#L70) | Contract the reciprocal of a shifted square until a sign first reaches fifteen sixteenths. |
| Can initial profits conceal inevitable insolvency? | [`insolvency`](../../distinctions-lean/Distinctions/Observer/SustainDuration.lean#L72) | Price the squared alignment and stop at the first unpaid settlement. |
| What is a common sign worth in the bank? | [`residual`](../../distinctions-lean/Distinctions/Observer/SustainTariff.lean#L15) | Complete a square around the exact noncentral drift zero. |
| Can a finite stock of charges pay forever? | [`recycled`](../../distinctions-lean/Distinctions/Observer/SustainSupply.lean#L51) | Combine three times the remaining charge with the reserve. |
| How many charges must cross the boundary? | [`replenish`](../../distinctions-lean/Distinctions/Observer/SustainSupply.lean#L57) | Cancel the receipts against the change in fuel. |
| Do turnover and income refer to the same population? | [`joint`](../../distinctions-lean/Distinctions/Observer/SustainJoint.lean#L86) | Reorder the weighted draws and compare their averages on arbitrary tests. |
| Can an exchange train a reader and move unknown jobs reversibly? | [`carry_twice`](../../distinctions-lean/Distinctions/Observer/SustainGate.lean#L66) | Track the sign seen by the inverse probe and swap the two jobs. |
| Can blind routing cover the toll? | [`blind_budget`](../../distinctions-lean/Distinctions/Observer/SustainBridge.lean#L257) | Sum the guessing budget over the four equiprobable addresses. |
| Can aligned and disordered readers give the same raw reports? | [`same_reports`](../../distinctions-lean/Distinctions/Observer/SustainSupply.lean#L71) | Change variables by the inverse bit mask. |
| Do private axes or pilot assignments change the count process? | [`gate_kernel`](../../distinctions-lean/Distinctions/Observer/SustainBridge.lean#L97) | Project each physical transition to its count and receipt before averaging. |
| When will every launch occupant have left? | [`all_replaced`](../../distinctions-lean/Distinctions/Observer/SustainCoverage.lean#L494) | Bound the expected number of remaining originals conditional on each current population. |
| What fraction of trades earns net revenue? | [`current`](../../distinctions-lean/Distinctions/Observer/SustainFlow.lean#L70) | Count peer agreement and subtract the reverse transfers. |
| Can disorder amplify a small sign difference? | [`drift`](../../distinctions-lean/Distinctions/Observer/SustainFlow.lean#L75) | Subtract downward from upward rates and factor the count difference. |

## What can a successor find at a particular place?

| Question | Lean result | Technique |
| --- | --- | --- |
| When do two sites hold the entire surviving answer? | [`projected_pair`](../../distinctions-lean/Distinctions/Observer/SustainPlacesProjection.lean#L66) | Use the cubic and linear challenges on each axis and each pairwise sum. |
| Can a third reader keep any of the pair signal? | [`partial_trace`](../../distinctions-lean/Distinctions/Observer/SustainPlacesBlocks.lean#L76) | Polarize the support identities and sum the four zero diagonal blocks. |
| What excludes a third active site? | [`outside_kernel`](../../distinctions-lean/Distinctions/Observer/SustainPlacesBracket.lean#L48) | Use a nonzero bracket in the kernel of the exterior action. |
| When does a passage determine both interchanges? | [`extraction_iff`](../../distinctions-lean/Distinctions/Observer/SustainSlotSharp.lean#L120) | Separate the two nontrivial phases and test a fixed pair at a trivial phase. |
| What does a reader fixed by every crossing see? | [`fixed_mean`](../../distinctions-lean/Distinctions/Observer/SustainSlotMean.lean#L91) | Average over the complete orbit of alternating slots. |
| How quickly does the readable bias fall? | [`bias_bound`](../../distinctions-lean/Distinctions/Observer/SustainSlotBias.lean#L78) | Compare the overlap with the squared norm of the orbit average. |
| Can one gap retain half the original correlation? | [`completed_pair`](../../distinctions-lean/Distinctions/Observer/SustainSlotBias.lean#L86) | Keep a completed pair at the marked gap and average its two slots. |
| Can single stray arrivals spoil a collision record? | [`recover_noisy`](../../distinctions-lean/Distinctions/Observer/SustainEchoCertificate.lean#L84) | Run the inverse on the observed rows while excluding simultaneous arrivals. |
| What information does quiet traffic require? | [`quiet_bound`](../../distinctions-lean/Distinctions/Observer/SustainEchoPrice.lean#L170) | Control double arrivals by horizontal activity and pass to the limiting price. |
| Which batches attain the finite price? | [`rigidity`](../../distinctions-lean/Distinctions/Observer/SustainEchoPrice.lean#L196) | Read the equality case of the entropy comparison. |

## How often can a traveler use the evidence?

| Question | Lean result | Technique |
| --- | --- | --- |
| How many physical launches make the four turns? | [`experiment`](../../distinctions-lean/Distinctions/Observer/SustainTripReturn.lean#L115) | Count independent commands on the full initial cut and propagate the job through the cone. |
| Does the same job travel the whole route? | [`return_path`](../../distinctions-lean/Distinctions/Observer/SustainTripRoad.lean#L153) | Follow the occupied port through each intervening flight. |
| What happens if one corner imprint is skipped? | [`omission`](../../distinctions-lean/Distinctions/Observer/SustainTripRoad.lean#L188) | Compute the resulting Bell overlap for each missing operation. |
| How many fresh tests precede the second return? | [`access`](../../distinctions-lean/Distinctions/Observer/SustainReunionRate.lean#L127) | Vary the upstream labels while leaving every first-trip test unchanged. |
| Can a late verdict fund a repeat trip? | [`fare`](../../distinctions-lean/Distinctions/Observer/SustainReunionRate.lean#L136) | Pay for both verdicts and bound the denominator by the prefix count. |
| Which later tests are independent? | [`rank`](../../distinctions-lean/Distinctions/Observer/SustainReunionRank.lean#L119) | Count fibers of the ordered binary response map. |
| Can the last turn detect missing pulses without a separate answer bit? | [`reads_failure`](../../distinctions-lean/Distinctions/Observer/SustainReunionAccess.lean#L72) | Telescope the ordered parity tests. |
| Is the final verdict still fair on arrival? | [`fair`](../../distinctions-lean/Distinctions/Observer/SustainReunionAccess.lean#L64) | Compare both fibers after conditioning on the earlier tests. |
| How much space can a long-lived preparation occupy? | [`bound`](../../distinctions-lean/Distinctions/Observer/SustainLifetime.lean#L132) | Pack every launch and service date injectively into available positions. |
| Can a paired pulse program select exactly one period? | [`select`](../../distinctions-lean/Distinctions/Observer/SustainRoutePulse.lean#L330) | Cancel all repeated-site words and retain the one endpoint pair. |
| Why do 353 tours miss the full match? | [`impossible`](../../distinctions-lean/Distinctions/Observer/SustainRouteSixteen.lean#L95) | Use the four-period parity obstruction on every allowed translate. |
| What succeeds on tour 354? | [`witness`](../../distinctions-lean/Distinctions/Observer/SustainRouteSixteen.lean#L103) | Combine the two allowed columns at offsets three and nine. |

## Why do three turns force a fourth?

| Question | Lean result | Technique |
| --- | --- | --- |
| At which distances does the qubit return intact? | [`scale_law`](../../distinctions-lean/Distinctions/Observer/WitnessTurnResult.lean#L31) | At doublings from two the corner word vanishes. At every other positive span pair legal patches by an invisible perturbation. |
| Can the last pair of turns differ when all earlier pairs agree? | [`legs`](../../distinctions-lean/Distinctions/Observer/WitnessTurnRoute.lean#L49) | Sum adjacent columns and shorten each leg by one. |
| How do four corners cancel without a clock? | [`doubling_echo`](../../distinctions-lean/Distinctions/Observer/WitnessTurnEcho.lean#L95) | Square the commuting delay filters to remove the swap, then cancel interior terms. |
| Can a returning qubit retain its reference correlations? | [`restoration`](../../distinctions-lean/Distinctions/Observer/WitnessTurnJob.lean#L38) | Act on two arbitrary coefficients and check the four imprints up to a common sign. |
| Can another positive span satisfy the scalar return identity? | [`scalar_scale`](../../distinctions-lean/Distinctions/Observer/WitnessTurnScale.lean#L88) | Undo repeated squaring, then cancel a double root and evaluate at one. |
| How does one failed polynomial identity give a whole trajectory? | [`scalar_toggle`](../../distinctions-lean/Distinctions/Observer/WitnessTurnToggle.lean#L63) | Read the same separating coefficient after shifting each column polynomial by the age of the visit. |
| What makes two outcomes equally frequent on a fixed itinerary? | [`population_half`](../../distinctions-lean/Distinctions/Observer/WitnessTurnPopulation.lean#L124) | Turn a wired perturbation into an involution on all admissible patches. |
| Which control changes the outcome of a six-letter capture? | [`three_visits`](../../distinctions-lean/Distinctions/Observer/WitnessTurn.lean#L144) | Invert the complete label tables and follow the middle control across three visits. |

## What must a memory keep besides the answers we ask for?

| Question | Lean result | Technique |
| --- | --- | --- |
| When do four protected questions force three axes per owner? | [`four_questions`](../../distinctions-lean/Distinctions/Observer/WitnessFour.lean#L78) | Exclude a perfectly distinguishable pair with identical reports and count the signs of the surviving product. |
| How much separation survives repeated visits? | [`residual`](../../distinctions-lean/Distinctions/Observer/WitnessCore.lean#L121) | Use a returning subsequence to identify the limit of decreasing distances with the distance between projected points. |
| Why does a pair of commuting sharp tests survive together? | [`preserve`](../../distinctions-lean/Distinctions/Observer/WitnessSharp.lean#L101) | Positivity confines each joint outcome to its original sign sector. Subtract the two sector identities. |
| Can unequal populations conceal a second orientation? | [`two_sectors`](../../distinctions-lean/Distinctions/Observer/WitnessFour.lean#L40) | Give each orientation half the weight and prepare two states with opposite answers on the joint test. |
| What breaks if we release one of the four questions? | [`counterexample`](../../distinctions-lean/Distinctions/Observer/WitnessBoundary.lean#L55) | Erase the off-diagonal blocks on one side. Three questions survive and all states with matching reports merge. |
| When do the reports identify exactly which preparations merge? | [`exact_reports`](../../distinctions-lean/Distinctions/Observer/WitnessComplete.lean#L57) | With every single axis protected and a faithful encoding, amplify any unreported residual to a perfectly distinguishable pair. |

## Can a site decide how far an exchange goes?

| Question | Lean result | Technique |
| --- | --- | --- |
| When does a guarantee of one half force three quarters? | [`calibrated`](../../distinctions-lean/Distinctions/Observer/WitnessAccessTest.lean#L24) | Compare two routes and exhibit a product input for any wrong sign. |
| Which eigenvalues can independent residents reach? | [`product_spectrum`](../../distinctions-lean/Distinctions/Observer/WitnessAccessProduct.lean#L121) | Inside one eigenspace restrict the commuting blocks successively and extract a single coordinate. |
| Can two individually random signals reveal a control sign? | [`parity_eq`](../../distinctions-lean/Distinctions/Observer/WitnessAccessSignal.lean#L171) | Input opposite signs and sum the two joint effects of each parity. |
| What does a successful crossed delivery force on the control? | [`delivered_square`](../../distinctions-lean/Distinctions/Observer/WitnessAccessPhase.lean#L37) | Transport the control across two symmetric turns and contract the crossing to show that its square is minus the identity. |
| How does an unfinished exchange reach the next pair of sites? | [`delivery_iff_transport`](../../distinctions-lean/Distinctions/Observer/WitnessAccessResident.lean#L20) | Use the two direct-route square laws to rewrite equality of delivered amplitudes as transport of the control. |
| How much freedom remains in a unitary square root of minus one? | [`sign_factor`](../../distinctions-lean/Distinctions/Observer/WitnessAccessPhase.lean#L17) | Factor out a commuting skew imaginary unit to obtain a self-adjoint involution. |
| Must we test both changed turns together? | [`double_turn`](../../distinctions-lean/Distinctions/Observer/WitnessAccessResident.lean#L46) | Move each inserted control past the original one using the two successful single changes. |
| What can two overlapping turns do to the shared resident? | [`transported_algebra`](../../distinctions-lean/Distinctions/Observer/WitnessAccessCoefficients.lean#L69) | Vary the outside indices independently to obtain commuting blocks, then extend commutation to their generated algebra. |
| Which parity follows from preserving the given Jordan operations? | [`parity_from_jordan`](../../distinctions-lean/Distinctions/Observer/WitnessAccess.lean#L877) | Apply the Jordan operation twice and cancel the common term. |
| Can three pulses both split and finish the exchange? | [`minimum_counts`](../../distinctions-lean/Distinctions/Observer/SustainSlotGap.lean#L66) | Exclude equal counts. The two-pulse phase must be minus one. |
| Can every transaction in a finite gas succeed? | [`formation`](../../distinctions-lean/Distinctions/Observer/WitnessGasStart.lean#L113) | Bound opposite endpoint assignments and count histories that can hide a failure. |
| Can consecutive reunions last arbitrarily long? | [`long_runs`](../../distinctions-lean/Distinctions/Observer/RallyGasMean.lean#L78) | Use the Fibonacci expression to bound the tail of the run length. |
| Can the listed reports exceed ninety percent of the frame bound away from three axes? | [`ninety`](../../distinctions-lean/Distinctions/Observer/WitnessAccess.lean#L757) | Count the extra orthogonal sharp questions forced by renewal for two equally sized families. |

## How often must a repaired disagreement return?

| Question | Lean result | Technique |
| --- | --- | --- |
| Which schedule minimizes the mismatch count at a uniformly chosen stopping visit? | [`minimum`](../../distinctions-lean/Distinctions/Observer/WitnessRepairCycle.lean#L169) | At a fixed integer ratio of quiet weight to launch weight, repeat that many quiet visits and two failures. |
| Can a public repair preserve both original jobs? | [`work_preserved`](../../distinctions-lean/Distinctions/Observer/WitnessRepair.lean#L233) | Remove the private mask and follow the due and pending loads through their exchange. |
| How many labels does immediate agreement need? | [`four_labels`](../../distinctions-lean/Distinctions/Observer/WitnessRepairTrack.lean#L24) | With one pending word fixed, the outgoing label must distinguish four discrepancies for every allowed starting label. |
| How can we price a repair when successive controls are correlated? | [`price`](../../distinctions-lean/Distinctions/Observer/WitnessRepairPrice.lean#L70) | Count charges forward from marked starts and backward from quiet visits, then identify the totals by stationarity. |
| Can a reversible gate realize the optimal schedule on a grid? | [`realize`](../../distinctions-lean/Distinctions/Observer/WitnessRepairAttainment.lean#L96) | Advance the label by one position at each return and follow the packet along a diagonal. |
| What do three consecutive optimal costs reveal about the last visit? | [`forced`](../../distinctions-lean/Distinctions/Observer/WitnessRepairRigidity.lean#L51) | Take two differences of the totals. An average bit of zero or one fixes the bit at every marked start of positive weight. |

## What prevents a reversible array from clearing every failure?

| Question | Lean result | Technique |
| --- | --- | --- |
| Why does an isolated pulse survive every binary step? | [`fixed`](../../distinctions-lean/Distinctions/Observer/WitnessMergePin.lean#L60) | Use the local inverse to trace a hypothetical quiet center back through its protected neighbors to launch. |
| How do seven labels run a binary circuit from blank labels? | [`compile_launch`](../../distinctions-lean/Distinctions/Observer/WitnessMergeSeven.lean#L386) | Group visits in threes and iterate the encoded update when the gates ignore color orientation. |
| How often does a pulse survive a uniform launch? | [`island_floor`](../../distinctions-lean/Distinctions/Observer/WitnessMergeIslands.lean#L60) | Count the three isolated nonzero colors among all initial words in the inverse neighborhood. |
| Can correlations at launch buy three quiet visits? | [`preparation`](../../distinctions-lean/Distinctions/Observer/WitnessMergeFloor.lean#L63) | Charge the entropy deficit from uniform alongside visible failures and the spread of discrepancies to initially clear sites. |
| Can the compiled device concentrate all its failures into a few binary steps? | [`every_step`](../../distinctions-lean/Distinctions/Observer/WitnessMergePressure.lean#L44) | Apply the three-visit bound to each step where the same pulse mask appears twice. |
| When must a fresh job depart exactly one queue length later? | [`fifo`](../../distinctions-lean/Distinctions/Observer/WitnessMergeLine.lean#L340) | Compare two successive lists of distinct jobs that must all leave within the next queue length. |
| How much ordering information suffices to merge two streams within a tolerance? | [`commonService`](../../distinctions-lean/Distinctions/Observer/WitnessMergeDebt.lean#L428) | For tolerance g, record every (2g+1)st job in each stream and choose a common order between the extreme profiles. |

## Which way do the records travel through repeated meetings?

| Question | Lean result | Technique |
| --- | --- | --- |
| Which initial records can pass every test on a regular patch? | [`classify`](../../distinctions-lean/Distinctions/Observer/WitnessGasRealize.lean#L118) | Use a distinguishing link to align the two parities, reconstruct the interior and extend each allowed preparation to a full run. |
| Why does a square of encounters admit one consistent reading? | [`choice`](../../distinctions-lean/Distinctions/Observer/WitnessGasDiamond.lean#L112) | Split the observed difference into two waves and use the hypothesis excluding mixed discrepancies. |
| Can one row and one column determine an entire wave? | [`coordinates`](../../distinctions-lean/Distinctions/Observer/WitnessGasCross.lean#L118) | Propagate the recurrence into all four corners and count the independent entries on the cross. |
| How many strings of residual pairs pass the link tests under opposing choices? | [`link_count`](../../distinctions-lean/Distinctions/Observer/WitnessGasBridge.lean#L84) | Count seven allowed pairs out of sixteen per coordinate and raise both counts to the number of tests. |
| What can 53 rounds of distributed checks tell us about a million sites? | [`million`](../../distinctions-lean/Distinctions/Observer/WitnessGasSample.lean#L125) | Sum the exceptional counts for mixed squares, missing overlaps and opposing choices under the specified sampling bounds. |
| When do the capacity bounds at every depth guarantee a delivery schedule? | [`exact_schedule`](../../distinctions-lean/Distinctions/Observer/WitnessGasDeadline.lean#L92) | Omit the deepest coordinates first and assign the remaining wires backwards from the deadline. |

## Does agreement between neighbors imply a final decision?

| Question | Lean result | Technique |
| --- | --- | --- |
| Can a traveler on a prescribed route eventually see a permanent sign? | [`observers`](../../distinctions-lean/Distinctions/Observer/WitnessFormationFixation.lean#L154) | Apply the no-settling argument to each translated route and intersect the probability-one events for a countable list. |
| Why can a fixed observer keep switching as neighboring disagreements disappear? | [`no_settling`](../../distinctions-lean/Distinctions/Observer/WitnessFormationFixation.lean#L122) | Use sign exchange and spatial ergodicity to rule out both invariant events of eventual settlement somewhere. |
| How often must a local reader disagree with its neighbor if it usually reverses under a sign flip? | [`robust`](../../distinctions-lean/Distinctions/Observer/WitnessFormationRobust.lean#L29) | Rotate a block and flip the symbol crossing the boundary. A full turn needs a disagreement or a reversal failure. |
| Can two independent views repair opposite ends more than half the time? | [`two_cones`](../../distinctions-lean/Distinctions/Observer/WitnessFormationCones.lean#L63) | When the high votes have equal probability, bound success by the chance of opposite votes. |
| How much history must remain behind a single consensus bit? | [`necessary`](../../distinctions-lean/Distinctions/Observer/WitnessFormationArchive.lean#L54) | Count injective encodings of all initial signs into one displayed bit and the hidden archive. |
| Can an odd population use every archive word with either final sign? | [`full`](../../distinctions-lean/Distinctions/Observer/WitnessFormationArchive.lean#L39) | Invert the parity encoding by recovering each pair from its local entries and the next correction bit. |

## Which end is cheaper?

| Question | Lean result | Technique |
| --- | --- | --- |
| Can overlapping tests be averaged one at a time? | [`paired_sum`](../../distinctions-lean/Distinctions/Observer/ReturnPath.lean#L39) | Pair histories by flipping the current hidden bit. |
| Why does the golden ratio bound opposing readers? | [`transfer`](../../distinctions-lean/Distinctions/Observer/ReturnTransfer.lean#L82) | Choose equal row sums and reciprocal off-diagonal entries. |
| How often can readers at opposite ends agree on the same history? | [`opposing`](../../distinctions-lean/Distinctions/Observer/ReturnWord.lean#L111) | Pair fair words at opposite edges of each four-letter window. |
| Can the weighted path bound be attained? | [`sharp`](../../distinctions-lean/Distinctions/Observer/ReturnTight.lean#L127) | Give the two launches different weights related by detailed balance. |
| Why does stronger preference cost more at zero error? | [`rising`](../../distinctions-lean/Distinctions/Observer/ReturnGap.lean#L39) | Compare two secant slopes of strictly concave binary entropy. |
| How many bits of advance information does a biased report require? | [`endpoint`](../../distinctions-lean/Distinctions/Observer/ReturnInfo.lean#L69) | Price the observed predictions against fair reference pairs. |
| Can neighbors disagree on which end to trust? | [`neighboring`](../../distinctions-lean/Distinctions/Observer/ReturnStation.lean#L52) | Count the change in preference only on differing reports. |
| When does a connected population share a thermodynamic arrow? | [`alignment`](../../distinctions-lean/Distinctions/Observer/ReturnArrow.lean#L67) | Separate the two low-cost intervals and propagate the choice along every path. |
| How likely is a perfect run with little energy deposited? | [`cold_success`](../../distinctions-lean/Distinctions/Observer/ReturnHeat.lean#L52) | Use the reference weight ratio on the same reversible history. |
| Can a finite energy budget fund an arbitrarily long tape? | [`finite_donor`](../../distinctions-lean/Distinctions/Observer/ReturnArrow.lean#L102) | Bound the larger endpoint cost by the smaller one plus the available change. |
| Can overlapping four-bit parities be independent? | [`bijective`](../../distinctions-lean/Distinctions/Observer/ReturnSeed.lean#L43) | Recover one new letter at a time from three seed letters. |
| Is the strict cost threshold necessary? | [`tie`](../../distinctions-lean/Distinctions/Observer/ReturnExact.lean#L84) | Prepare one correlated cell per cut with equal endpoint costs. |

## When can a record return?

| Question | Lean result | Technique |
| --- | --- | --- |
| How far must a gate reach to erase a moving comparison? | [`direct`](../../distinctions-lean/Distinctions/Observer/ReturnErase.lean#L61) | Exhibit two sign arrays with the same local view below twice the delay. |
| Can an earlier record reach two new readers? | [`read_again`](../../distinctions-lean/Distinctions/Observer/ReturnHome.lean#L174) | Follow each copy through an intermediate turn and compute the shared word. |
| Can an occupied pair lend two clean bits? | [`borrow`](../../distinctions-lean/Distinctions/Observer/ReturnHomeCycle.lean#L17) | XOR the discrepancy into one word and uncompute the temporary signal. |
| Can a prepared ring return in one lap? | [`test_one_cut`](../../distinctions-lean/Distinctions/Observer/ReturnHomeCycle.lean#L91) | Compute a single alternating sum of the launch words. |
| Why can a prepared odd ring need four laps? | [`odd_ring`](../../distinctions-lean/Distinctions/Observer/ReturnHomeCycle.lean#L104) | The second lap exchanges the two coordinates. |
| Can repeated crossings repair an initial disagreement? | [`cannot_heal`](../../distinctions-lean/Distinctions/Observer/ReturnHomeDefect.lean#L77) | Follow a defect around a periodic array to an arbitrarily late visit. |
| How many launches preserve agreement? | [`prepared_count`](../../distinctions-lean/Distinctions/Observer/ReturnHomeDefect.lean#L144) | One free ray per origin determines every sibling record. |
| What if the origins prepare their records independently? | [`independent_count`](../../distinctions-lean/Distinctions/Observer/ReturnHomeDefect.lean#L169) | Vary the neighboring record to show that the shared first words are constant. |
| How much hidden space does persistent agreement cost? | [`hidden_bank`](../../distinctions-lean/Distinctions/Observer/ReturnHomeDefect.lean#L188) | Inject each initial state together with its age into the hidden bank. |
| Can two bits certify that a whole ring has returned? | [`one_probe`](../../distinctions-lean/Distinctions/Observer/ReturnHomeOrbit.lean#L108) | Compare three conserved quantities and propagate the residual difference. |
| How long can an arbitrary ring of records take to return? | [`sharp`](../../distinctions-lean/Distinctions/Observer/ReturnHomeSharp.lean#L128) | A single changed bit saturates the four-lap and eight-lap bounds. |
| Do blank bits arrive in time to clear each record? | [`dated`](../../distinctions-lean/Distinctions/Observer/ReturnEchoCalendar.lean#L131) | Count unresolved duties on every interval and serve the latest echo first. |
| Can one schedule minimize exports at every prefix? | [`optimal`](../../distinctions-lean/Distinctions/Observer/ReturnEchoPressure.lean#L160) | Charge each wait at its first selected cut. |
| How many outgoing packets does a repeated signal require? | [`minimum_packets`](../../distinctions-lean/Distinctions/Observer/ReturnEchoExact.lean#L80) | Match the reversible reader bound with an explicit circuit. |
| How much does a late echo cost? | [`delayed_rate`](../../distinctions-lean/Distinctions/Observer/ReturnEchoDelay.lean#L118) | Count complete blocks and bound the last incomplete one. |
| How many fresh two-record updates are there? | [`forty_eight`](../../distinctions-lean/Distinctions/Observer/ReturnRoomClassify.lean#L115) | Separate the first-row permutation from the two possible orientations. |
| Does each reuse give independent information? | [`square`](../../distinctions-lean/Distinctions/Observer/ReturnRoomDiagonals.lean#L97) | Recover two initial words on each long diagonal. |
| How well can a joint decoder handle a missing word? | [`sharp`](../../distinctions-lean/Distinctions/Observer/ReturnRoomDecoder.lean#L54) | Compare the trace score with the column budget on orthogonal errors. |
| Can unnamed witnesses agree on a common past? | [`shared_orientation`](../../distinctions-lean/Distinctions/Observer/ReturnStar.lean#L510) | Use local order up to reversal and probes odd under reversal. |
| Do the link signs fix a unique orientation? | [`unique_up_to_global_flip`](../../distinctions-lean/Distinctions/Observer/ReturnRole.lean#L62) | Propagate a root choice across the path. |

## Which job actually moves?

| Question | Lean result | Technique |
| --- | --- | --- |
| Do seven binary readouts determine a three-qubit exchange? | [`seven`](../../distinctions-lean/Distinctions/Observer/ReturnCarrierSeven.lean#L39) | Repeat an ordered pair and use the two distinct timings to recover a second column. |
| Can the same six pulses complete an interrupted exchange in reverse order? | [`two_ways`](../../distinctions-lean/Distinctions/Observer/ReturnCarrierProfile.lean#L105) | Combine the central phases and preserve the initial solo angle. |
| When must a borrowed qubit cross to the opposite port? | [`forced`](../../distinctions-lean/Distinctions/Observer/ReturnRoomLoans.lean#L76) | Compare the two half swaps on arbitrary labels. |
| What if a required loan crossing is omitted? | [`bell_score`](../../distinctions-lean/Distinctions/Observer/ReturnRoomLoans.lean#L110) | Project the diverted exchange onto the reference pair. |
| Why can adding a ninth job unlock a packet? | [`service`](../../distinctions-lean/Distinctions/Observer/ReturnRoomFrames.lean#L90) | Compare frame parities at equal encounter depths. |
| How many chambers buy a uniform margin? | [`uniform_clearance`](../../distinctions-lean/Distinctions/Observer/ReturnRoomClock.lean#L97) | Bound both releases with adjacent activation inequalities. |
| When is a two-body swap the only separating exit? | [`exit_iff`](../../distinctions-lean/Distinctions/Observer/ReturnCharges.lean#L83) | Recover both outgoing levels from two conserved quantities. |
| Does enough aggregate traffic force one job around a ring? | [`ring_forced`](../../distinctions-lean/Distinctions/Observer/ReturnFlight.lean#L193) | Bound total hops if every trajectory misses a site. |
| How many jobs meet a deadline after a miss? | [`deadline`](../../distinctions-lean/Distinctions/Observer/ReturnMiss.lean#L50) | Subtract the exact rank remaining after each prefix of hits. |

## Which end could supply a memory?

| Question | Lean result | Technique |
| --- | --- | --- |
| How do two momentum cutoffs constrain the whole path? | [`estimate`](../../distinctions-lean/Distinctions/Observer/EncounterRecoil.lean#L59) | Apply a discrete maximum principle with a barrier decaying from both ends. |
| How long can nonzero kicks stay inside both end bands? | [`balanced`](../../distinctions-lean/Distinctions/Observer/EncounterBand.lean#L46) | Use integrality on a central interval and inspect three consecutive values. |
| What if both momentum cutoffs vanish? | [`zero_ends`](../../distinctions-lean/Distinctions/Observer/EncounterBand.lean#L56) | Use width zero directly at either endpoint. |
| Can correlated inputs change the information balance? | [`balance`](../../distinctions-lean/Distinctions/Observer/EncounterEntropyBalance.lean#L81) | Reindex the source and the material at each position separately. |
| How does the controller limit the reservoir energy estimate? | [`finite_comparison`](../../distinctions-lean/Distinctions/Observer/EncounterEntropyCapacity.lean#L56) | Bound conditional entropy row by row and insert the Gibbs identity. |
| What gets lost when one operation is reused? | [`defect_gram`](../../distinctions-lean/Distinctions/Observer/EncounterDefect.lean#L115) | Expand the two histories together and retain each discarded component as a Gram matrix. |
| What does the boundary tell us about memory overlaps? | [`trace_square`](../../distinctions-lean/Distinctions/Observer/EncounterDefect.lean#L158) | Use positivity of the loss and cyclicity of trace for two positive factors. |
| What changes if only the mean phase is balanced? | [`scheduled_of_constraints`](../../distinctions-lean/Distinctions/Observer/EncounterTurnSector.lean#L50) | Weight the four quadratic identities before applying the mean constraint. |
| Can the signed average vanish while the variance survives? | [`cancellation`](../../distinctions-lean/Distinctions/Observer/EncounterTurnSector.lean#L58) | Count the four sectors with weights one, four, three and one. |
| Which directional gains maximize the worst signal? | [`signed_sharp`](../../distinctions-lean/Distinctions/Observer/EncounterTurnDecoder.lean#L93) | Use a common decoder to exclude mixed signs and equalize the two weak directions. |

## What changes at the next encounter?

| Question | Lean result | Technique |
| --- | --- | --- |
| When do four phase visits return one vector? | [`four_return`](../../distinctions-lean/Distinctions/Observer/EncounterFour.lean#L78) | Compare conjugate overlaps whose imaginary parts are squares. |
| Which inputs survive every readiness test? | [`monitored`](../../distinctions-lean/Distinctions/Observer/EncounterFive.lean#L64) | Use a cyclic shift to project the first ready space into the intersection. |
| What fraction stays ready on five exact visits? | [`sixteenth`](../../distinctions-lean/Distinctions/Observer/EncounterRank.lean#L75) | Add the projections and count four excess copies of their intersection. |
| How fast can a monitored branch lose weight? | [`telescope`](../../distinctions-lean/Distinctions/Observer/EncounterLoss.lean#L55) | Carry twice the squared distance from the unmeasured vector through each projection. |
| What does the sign of the rounding error buy? | [`moments`](../../distinctions-lean/Distinctions/Observer/EncounterMoment.lean#L37) | Use the indicator and sixteen times the indicator minus one in weighted Cauchy–Schwarz. |
| What if no history passes all five tests? | [`floor_of_zero`](../../distinctions-lean/Distinctions/Observer/EncounterFloor.lean#L56) | Combine the sampled deficit with the signed terminal rounding estimates. |
| How far can the average phase move? | [`disk`](../../distinctions-lean/Distinctions/Observer/EncounterDisk.lean#L46) | Count common blind directions by rank and compress the remaining trace. |
| Can two unequal arms evade the bound? | [`different_arms`](../../distinctions-lean/Distinctions/Observer/EncounterOrder.lean#L34) | Fit both normalized traces in one disk and retain both squares in the error. |
| How much error remains with at most twelve spins per arm? | [`one_layer`](../../distinctions-lean/Distinctions/Observer/EncounterCone.lean#L78) | Check the finite deficit table and use the smaller guaranteed fraction. |
| Can another five-step permutation waste fewer labels? | [`minimal`](../../distinctions-lean/Distinctions/Observer/EncounterCycleOptimal.lean#L100) | Count readiness along the full periodic orbit. |
| When should one six-cycle be put back? | [`six_best`](../../distinctions-lean/Distinctions/Observer/EncounterCyclePacking.lean#L128) | Test the remainder modulo four against the space for pairs. |
| How much does fitting whole cycles cost? | [`six_bounds`](../../distinctions-lean/Distinctions/Observer/EncounterCycleBounds.lean#L71) | Weight the eleven-copy remainder by the magnetic dimension in each sector. |
| Which visit counts win at sixteen spins? | [`comparison`](../../distinctions-lean/Distinctions/Observer/EncounterCycleExample.lean#L25) | Evaluate the binomial multiplicities and both ordered error tables as integers. |
| Where can a displaced label sit after flight? | [`successor`](../../distinctions-lean/Distinctions/Observer/EncounterCycleSuccessor.lean#L77) | Index the reserved positions at the other mass and check the signed transfer. |
| How many angular modes carry two triplets? | [`least`](../../distinctions-lean/Distinctions/Observer/EncounterAngularTight.lean#L91) | Rule out smaller rotation representations and construct the four-mode embedding. |
| When does a carried record return? | [`recover`](../../distinctions-lean/Distinctions/Observer/EncounterAngularHistory.lean#L60) | Iterate the conversion on its operating space with arbitrary signs. |
| Why does matching the separate states miss an error? | [`losses`](../../distinctions-lean/Distinctions/Observer/EncounterAngularScore.lean#L55) | Count angles outside the operating space after replacing one or both records. |
| Can two scores identify the two lost weights? | [`identify`](../../distinctions-lean/Distinctions/Observer/EncounterAngularReadout.lean#L32) | Use the trade for their sum and the change on straight passage for their product. |
| Which binary marks can miss a trade? | [`classify`](../../distinctions-lean/Distinctions/Observer/EncounterLoanMarks.lean#L78) | Force a mark that always trades and apply exchange symmetry. |
| Can arbitrary opposing marks actually reach a ray? | [`deadline_iff`](../../distinctions-lean/Distinctions/Observer/EncounterLoanFront.lean#L119) | Reverse the earlier crossings from a complete assignment at the cut. |
| How often does a uniform launch trade? | [`three_quarters`](../../distinctions-lean/Distinctions/Observer/EncounterLoanLaws.lean#L91) | Transport the complete assignment through a permutation and count the one miss. |
| Can adjacent collisions borrow from each other? | [`reciprocal`](../../distinctions-lean/Distinctions/Observer/EncounterLoanOverlap.lean#L45) | Route opposite factors of the two jobs in two stages and restore the lenders. |
| Can the two promises occur in a tensor space? | [`cartesian`](../../distinctions-lean/Distinctions/Observer/EncounterPartnerCartesian.lean#L53) | Contract the diagonal unit tensors in nine and eighty-one dimensions. |
| What does perfect fresh transfer leave on return? | [`stationary`](../../distinctions-lean/Distinctions/Observer/EncounterPartnerStation.lean#L49) | Identify the saturated row space and project the distributed vector. |
| What is the best joint guarantee on the two promises? | [`optimum`](../../distinctions-lean/Distinctions/Observer/EncounterPartnerOptimum.lean#L55) | Bound every contraction and rotate one of the successful rows to the bisector. |
| Which turn occurs at a first meeting? | [`first_compulsory`](../../distinctions-lean/Distinctions/Observer/EncounterTrafficFresh.lean#L65) | Reduce the infinite past by drift and intersect first rival dates with the turn table. |
| How long can a job wait for a new core or opponent? | [`sharp`](../../distinctions-lean/Distinctions/Observer/EncounterTrafficGaps.lean#L35) | Check every starting phase including windows that cross a period. |

## When does a moving record arrive in time?

| Question | Lean result | Technique |
| --- | --- | --- |
| When does comparing the two pairs of flags serve both streams? | [`operates`](../../distinctions-lean/Distinctions/Observer/MotionRankGate.lean#L151) | Infer opposite rare colors and gaps of three to five from every sliding window. |
| Could a scheduler skip an equal-color encounter? | [`forced`](../../distinctions-lean/Distinctions/Observer/MotionRankGate.lean#L179) | Center five contacts on the only available partner of that color. |
| Where does the bit go while its register is empty? | [`two_ticks`](../../distinctions-lean/Distinctions/Observer/RenewalCell.lean#L51) | Encode the bit in the order of two unequal trits and follow a possible exchange. |
| Can the 25-site rule recognize its own blocks? | [`translates`](../../distinctions-lean/Distinctions/Observer/RenewalLocal.lean#L54) | Use a gap of five and prove the same rule applies after a joint translation. |
| How do the packets return together on a line? | [`parallel`](../../distinctions-lean/Distinctions/Observer/RenewalTrain.lean#L69) | Recover each block boundary and apply the same two local permutations. |
| Do windows straddling two blocks survive the rewrite? | [`legal_step`](../../distinctions-lean/Distinctions/Observer/RenewalWindow.lean#L40) | Check the unchanged margins and the windows inside each block. |
| Can a moving reader miss a mark present in every picture? | [`snapshot_gap`](../../distinctions-lean/Distinctions/Observer/RenewalDeadline.lean#L45) | Move the mark across the scan just after the reader passes its destination. |
| How can both streams meet every five-contact deadline? | [`deadlines`](../../distinctions-lean/Distinctions/Observer/RenewalDeadline.lean#L34) | Fit a complete epoch in one scan and keep both ends of a mobile pair in the same epoch in the other. |
| How many marks remain in a moving block? | [`conserved`](../../distinctions-lean/Distinctions/Observer/RenewalCode.lean#L47) | Count fixed and mobile positions in every codeword. |
| How far away can a mark affect an update? | [`local_applyAt`](../../distinctions-lean/Distinctions/Observer/RenewalShift.lean#L61) | Bound the boundary search and compare the four samples under independent shifts. |
| Can the block update run backwards at an arbitrary origin? | [`undo_shifted_row`](../../distinctions-lean/Distinctions/Observer/RenewalShift.lean#L84) | Invert on encoded rows and transport both equations under a shift. |
| Can the current encounter trigger a reversible receipt? | [`cycle`](../../distinctions-lean/Distinctions/Observer/RenewalCycle.lean#L67) | Read the lower color at a detected start and follow two pulses across six contacts. |
| Does the packet pair come back on later cycles? | [`returns`](../../distinctions-lean/Distinctions/Observer/RenewalCycle.lean#L56) | Induct over even pulse counts and allow new switch values everywhere. |
| Why can five successive cores all be old? | [`obstruction`](../../distinctions-lean/Distinctions/Observer/RenewalTrace.lean#L71) | Force the two flanking trades and trace a single job through three lower visits. |
| Can choosing different switches save freshness? | [`every_cycle`](../../distinctions-lean/Distinctions/Observer/RenewalStale.lean#L78) | Find a rightward move in each block on launch or receipt and apply the rank trace. |

## What can occupied material carry between two visits?

| Question | Lean result | Technique |
| --- | --- | --- |
| Why must the store fit two copies of its input space? | [`necessary`](../../distinctions-lean/Distinctions/Observer/RenewalAccess.lean#L49) | A common receiver unitary preserves cross inner products. Different projective actions force orthogonal writes. |
| Can a qubit receiver use exactly twice the admissible dimension? | [`criterion`](../../distinctions-lean/Distinctions/Observer/RenewalAccessGate.lean#L76) | Reflect about the old subspace on the one component of the qubit. |
| What changes if the receiver comes back? | [`second_visit`](../../distinctions-lean/Distinctions/Observer/RenewalVisitOrder.lean#L25) | Cancel the occupied intermediary with two additions to the receiver. |
| What changes if the sender can temporarily leave its register? | [`temporary_swap`](../../distinctions-lean/Distinctions/Observer/RenewalVisitOrder.lean#L30) | Swap the controlling bit through the intermediary and restore both. |
| Which part of a possible exchange limits the write? | [`criterion`](../../distinctions-lean/Distinctions/Observer/BorrowSector.lean#L105) | Project to the two signs and pair isometric copies of the old space. |
| How much space survives an unknown packet order? | [`packet_criterion`](../../distinctions-lean/Distinctions/Observer/BorrowPacket.lean#L118) | Count one antisymmetric direction per unordered pair and helper value. |
| Can a single unitary perform both launches? | [`reversible`](../../distinctions-lean/Distinctions/Observer/BorrowLaunch.lean#L68) | Extend the coherent sum of orthogonal writes to the ambient wire. |
| Why can width three work for one exchange duty and fail for another? | [`minimum`](../../distinctions-lean/Distinctions/Observer/BorrowThreshold.lean#L65) | Compare the words legal in both orders with the closure under reversal of packet order. |
| Does a four-site packet suffice at fixed weight? | [`weight_four`](../../distinctions-lean/Distinctions/Observer/BorrowThreshold.lean#L105) | Split by total weight and compare the available signed dimensions in each sector. |
| When can independent pending bits share the old state space? | [`coherent_iff`](../../distinctions-lean/Distinctions/Observer/RenewalCut.lean#L52) | Count the dimensions indexed by every admissible input and its pending string. |
| What if the old labels already fill the output space? | [`full_stock`](../../distinctions-lean/Distinctions/Observer/RenewalCut.lean#L96) | Each old input uses one slot before it makes its first request. |
| Can changing the busy sites reduce the cost at equality? | [`rigid_over_time`](../../distinctions-lean/Distinctions/Observer/RenewalCutRate.lean#L108) | Sum the slack in the supporting inequality over inputs and cuts. |
| How expensive is a positive density of independent requests? | [`density`](../../distinctions-lean/Distinctions/Observer/RenewalCutSites.lean#L35) | Double count site incidences and apply the mean bound. |

## What does the work reveal about its preparation?

| Question | Lean result | Technique |
| --- | --- | --- |
| How many ranks ever need the singlet? | [`two_thirds`](../../distinctions-lean/Distinctions/Observer/MotionRank.lean#L116) | Two exempt ranks give a period. Opposed spacing keeps such exceptions three ranks apart. |
| Is the two-thirds bound attainable? | [`sharp`](../../distinctions-lean/Distinctions/Observer/MotionRankSharp.lean#L60) | Align the reflected period-three stocks and count the exempt residue class. |
| Does a second visit to a rank cost another singlet? | [`exact_support`](../../distinctions-lean/Distinctions/Observer/MotionRankHistory.lean#L98) | Intersect the distinct commuting projections after pulling the intervening motions back. |
| How soon must a compulsory rank appear? | [`no_uniform`](../../distinctions-lean/Distinctions/Observer/MotionRankWindow.lean#L102) | Move the first spacing defect beyond a proposed observation window. |
| What local correction restores the protected relation? | [`matching`](../../distinctions-lean/Distinctions/Observer/MotionRankTorque.lean#L47) | Compare singlet coordinates and force the residual rotation to be scalar. |
| How does the unreported port erase interference? | [`measurement`](../../distinctions-lean/Distinctions/Observer/RefillGeometry.lean#L127) | Sum the four sign patterns and read the three trine coefficients. |
| How does an exchange act on the two-dimensional plane? | [`swap_formula`](../../distinctions-lean/Distinctions/Observer/RefillSwap.lean#L46) | Compress the transposition to the plane of coefficients with zero sum. |
| Can a logical rotation hide the port mismatch? | [`ratios`](../../distinctions-lean/Distinctions/Observer/RefillOverlap.lean#L44) | Test two directions with unequal absolute overlap. |
| How large must a perfect four-port address be? | [`optimum`](../../distinctions-lean/Distinctions/Observer/RefillAddress.lean#L142) | Separate all address vectors and use the known-port inverse to attain the bound. |
| How much of a quantum job survives a hidden port? | [`optimum_fidelity`](../../distinctions-lean/Distinctions/Observer/RefillFidelity.lean#L192) | Bound every finite decoder by completeness and prepare the three projected directions. |
| What is one fixed pair-of-ports report worth? | [`report_optimum`](../../distinctions-lean/Distinctions/Observer/RefillReport.lean#L62) | Align the two reports by a rotation and attain the common bound by polar correction. |
| How much old work survives a missed middle operation? | [`repeated`](../../distinctions-lean/Distinctions/Observer/WriterOmissionContact.lean#L55) | Square the common writer and bound the trace of the product of two reflections. |
| When does the writer return in four visits? | [`four_visits`](../../distinctions-lean/Distinctions/Observer/WriterOmissionContact.lean#L96) | Use containment of the transported negative spaces at equality. |
| How wide an arc covers the phases at optimal omission fidelity? | [`minimum_arc`](../../distinctions-lean/Distinctions/Observer/WriterOmissionAngle.lean#L70) | Use all four quarter turns for the lower bound and rotate the square by an eighth turn. |
| Which data determine a whole grid of signs? | [`encode_bijective`](../../distinctions-lean/Distinctions/Observer/RenewalParity.lean#L58) | Give the top and left boundary once and one parity for each square. |
| How many patches have a prescribed parity pattern? | [`field_card`](../../distinctions-lean/Distinctions/Observer/RenewalParity.lean#L83) | Count the two free edges with their shared corner counted once. |
| Does one monotone crossing determine the grid if all parities are known? | [`path_bijective`](../../distinctions-lean/Distinctions/Observer/RenewalParityPath.lean#L120) | Subtract two grids and propagate zero differences along the route. |
| Can fair readings along one path conceal arbitrary square statistics? | [`fair_mixture`](../../distinctions-lean/Distinctions/Observer/RenewalParityPath.lean#L181) | Count the extensions of each partial record before mixing parity patterns. |
| Can reflecting the grid change a weight based on the odd-square count? | [`mirror_weight`](../../distinctions-lean/Distinctions/Observer/RenewalParityPath.lean#L207) | Transpose the parity array and interchange the two finite sums. |

## How much quantum memory has to wait for the first fault?

| Question | Lean result | Technique |
| --- | --- | --- |
| Can the program for one history be mixed? | [`select`](../../distinctions-lean/Distinctions/Observer/FirstExperiment.lean#L41) | Sum the four error tests and choose one vector of positive weight. |
| Which slices of the write have equal Gram matrices? | [`gram`](../../distinctions-lean/Distinctions/Observer/FirstSliceErase.lean#L27) | Apply privacy to every pair of program basis vectors, including the off-diagonal blocks. |
| What if the common slice space has rank below two? | [`padded`](../../distinctions-lean/Distinctions/Observer/FirstPadding.lean#L64) | Complete the paired orthogonal ranges and give the unused coefficient zero weight. |
| Can each pulse history use a different logical plane? | [`plane`](../../distinctions-lean/Distinctions/Observer/FirstPrograms.lean#L37) | Factor both letters through common orthogonal planes and preserve the program inner products. |
| Can cancellation make the last diagonal cheaper? | [`price`](../../distinctions-lean/Distinctions/Observer/FirstCornerCost.lean#L43) | Use a matrix that tests every available product at unit cost and the diagonal at three. |
| How much mass can escape the two corners? | [`sharp`](../../distinctions-lean/Distinctions/Observer/FirstCornerBounds.lean#L65) | Saturate all fourteen visible entries in the product inequalities simultaneously. |
| Why should a leading vector follow a reset? | [`site_alignment`](../../distinctions-lean/Distinctions/Observer/FirstDecisionSite.lean#L70) | Bound the two wrong outcomes with one effect and project away from the larger corner. |
| Can two histories swap the names of the words? | [`choose`](../../distinctions-lean/Distinctions/Observer/FirstService.lean#L61) | Opposite orders would bring orthogonal write vectors too close on the selected arc. |
| How does the separation of the resets constrain the programs? | [`overlap`](../../distinctions-lean/Distinctions/Observer/FirstOverlap.lean#L73) | Compare both orders and invert two bounded two by two matrices. |
| Which comparisons use the same answer measurement? | [`pair`](../../distinctions-lean/Distinctions/Observer/FirstPair.lean#L45) | Rotate both states and the effect and carry the overlap through both comparisons. |
| How many pulse counts fit in a quarter turn? | [`five`](../../distinctions-lean/Distinctions/Observer/FirstPackingArc.lean#L52) | Use the bounds on the fractional rotation to find a visit every five steps. |
| What forces large dimension at a single date? | [`golden`](../../distinctions-lean/Distinctions/Observer/FirstPackingGolden.lean#L19) | Order the selected phases and bound the sum of squared inner products in each Gram row. |
| How do mixed histories enter the physical test? | [`reduce`](../../distinctions-lean/Distinctions/Observer/FirstReplacement.lean#L27) | Combine the common write, change of coordinates and one binary measurement. |
| What must a coherent register retain before the first replacement? | [`dimension`](../../distinctions-lean/Distinctions/Observer/FirstReplacement.lean#L108) | Embed only the selected vectors at each date and choose a date before the overlap bound deteriorates. |
| How much space is needed if every first repair is exact? | [`perfect`](../../distinctions-lean/Distinctions/Observer/FirstReplacement.lean#L121) | Take the final date and count the orthogonal programs. |

## When does a missing report cost a mistake?

| Question | Lean result | Technique |
| --- | --- | --- |
| Can a perfect repair suppress one of the two flags? | [`both_flags`](../../distinctions-lean/Distinctions/Observer/Deadline.lean#L72) | Check the two possible assignments of letters to the matched words. |
| What can an adversary charge on a missed edge? | [`lower`](../../distinctions-lean/Distinctions/Observer/DeadlineLower.lean#L60) | Separate fallible stations from perfect ones and spend at least two units of potential. |
| How can two stations share a mistake budget without feedback? | [`attaining`](../../distinctions-lean/Distinctions/Observer/DeadlinePolicy.lean#L90) | Compare the flags while both can pay and protect the station whose allowance runs out. |
| Which unequal caps suffice with known initial laws? | [`asymmetric`](../../distinctions-lean/Distinctions/Observer/DeadlineOptimal.lean#L19) | Match a pair of local strategies to the lower bound on total slack plus its smaller part. |
| Why does the first lost report cost less? | [`unknown`](../../distinctions-lean/Distinctions/Observer/DeadlineOptimal.lean#L91) | Use an initial discovery code that cannot toggle the other law. |
| Does moving one report change the answer in three visits? | [`three`](../../distinctions-lean/Distinctions/Observer/DeadlineOptimal.lean#L102) | Compare two calendars with the same number of timely reports. |
| Does the relaxed budget game give the physical binary optimum? | [`tight`](../../distinctions-lean/Distinctions/Observer/DeadlineGame.lean#L38) | Characterize both feasible regions by the same potential. |
| When must a station be perfect now? | [`pressure`](../../distinctions-lean/Distinctions/Observer/DeadlinePressure.lean#L41) | Show that one fallible first job would allow two errors and leave too little for later deadlines. |
| Can a wrong answer look like a perfect one? | [`two_laws`](../../distinctions-lean/Distinctions/Observer/DeadlineCollision.lean#L15) | Reset opposite sites under opposite laws and preserve the observed flag. |
| Can just one station forget the missed flag? | [`needs_late`](../../distinctions-lean/Distinctions/Observer/DeadlineThree.lean#L44) | Force identical local observations under two laws that both require a perfect repair. |
| What do three missed flags cost with current reports alone? | [`three_fresh`](../../distinctions-lean/Distinctions/Observer/DeadlineThree.lean#L92) | Use the third-visit contradiction for necessity and restart discovery for sufficiency. |
| What can one binary report select? | [`cover`](../../distinctions-lean/Distinctions/Observer/DeadlineBit.lean#L39) | Fix the receiver observations. If two different continuations are required, every other report must use one of them. |
| Can the receiver face both possible laws after the same mistake? | [`fork`](../../distinctions-lean/Distinctions/Observer/DeadlineFork.lean#L34) | Choose the last flag using a perfect partner and preserve both local observations. |
| Can a perfect code protect the partner by staying quiet? | [`flags_under`](../../distinctions-lean/Distinctions/Observer/DeadlineLast.lean#L32) | Use complementary equal words to realize either flag under either law. |
| Can a binary message preserve who still has credit? | [`reuse`](../../distinctions-lean/Distinctions/Observer/DeadlineChannel.lean#L44) | Force reuse of a continuation that must already distinguish two laws. |
| Can a better one-bit code replace both flags? | [`separation`](../../distinctions-lean/Distinctions/Observer/DeadlineChannel.lean#L137) | Apply the reuse argument twice even with an informed helper. Compare to the two-flag distributed policy. |
| When can the receivers discard a late flag? | [`fresh_unknown`](../../distinctions-lean/Distinctions/Observer/DeadlineFresh.lean#L143) | Restart discovery after each of at most two chargeable misses. |

## How often should a repair test the current rule?

| Question | Lean result | Technique |
| --- | --- | --- |
| At which departure does the next block length double? | [`cutoff`](../../distinctions-lean/Distinctions/Observer/ProbeScale.lean#L24) | Invert the integer square root and the dyadic rounding together. |
| Are there enough ordinary directions for another probe? | [`seed`](../../distinctions-lean/Distinctions/Observer/ProbeScale.lean#L79) | Bound the next block length by twice the current length and count binary strings. |
| What is the average cost before and after a probe? | [`uniform`](../../distinctions-lean/Distinctions/Observer/ProbeBudget.lean#L42) | Count all locations against the same set of disagreements. |
| Can two detections spend the same switch? | [`update`](../../distinctions-lean/Distinctions/Observer/ProbePath.lean#L43) | Count changes between successive sample positions on the fixed path. |
| How can the budget cover either result of the probe? | [`reserve_step`](../../distinctions-lean/Distinctions/Observer/ProbePotential.lean#L20) | Use the square roots of elapsed time and detection count in a single potential. |
| How costly is the adaptive square root probe schedule? | [`run_rate`](../../distinctions-lean/Distinctions/Observer/ProbeRun.lean#L105) | Average over each full block and charge only the available slots of the final block. |

## Can an occupied carrier accept another bit?

| Question | Lean result | Technique |
| --- | --- | --- |
| What does low output rank cost in Bell fidelity? | [`rank_trace`](../../distinctions-lean/Distinctions/Observer/TransferRank.lean#L54) | Project onto the range before applying Cauchy to the trace. |
| Which pairs of channels obey the readout bound? | [`tradeoff`](../../distinctions-lean/Distinctions/Observer/TransferBound.lean#L95) | Sum the costs in complementary sectors using the joint output on the identity. |
| Can a general binary decision beat every projection? | [`best`](../../distinctions-lean/Distinctions/Observer/TransferDecision.lean#L66) | Choose the positive spectral subspace of the output difference. |
| Can a carrier of odd dimension take a perfect bit? | [`odd_miss`](../../distinctions-lean/Distinctions/Observer/TransferDecision.lean#L94) | Count the ranks on either side of the best decision and charge the missing dimension. |
| What survives a perfect write? | [`perfect`](../../distinctions-lean/Distinctions/Observer/TransferBell.lean#L57) | Apply the odd dimension obstruction and evaluate the recovery bound at zero error. |
| How well can the old Bell pair survive a new bit? | [`optimum`](../../distinctions-lean/Distinctions/Observer/TransferBell.lean#L74) | Bound all common decoders and give a rotation attaining the bound at every accuracy. |
| Does every even dimension attain the curve? | [`boundary`](../../distinctions-lean/Distinctions/Observer/TransferEven.lean#L119) | Factor off a qubit and transport the rotation across an equivalence of basis labels. |
| What does a perfect parity output force? | [`parity_tensor`](../../distinctions-lean/Distinctions/Observer/PartnerChangeParity.lean#L63) | Apply unitarity in each parity sector before changing the local coordinates. |
| Can one bound a whole rearrangement from its loops? | [`fixed_layout`](../../distinctions-lean/Distinctions/Observer/PartnerChangeLayout.lean#L105) | Expand both assignments in shared coordinates and close each alternating chain. |
| How much coherence survives a change of partners? | [`selector`](../../distinctions-lean/Distinctions/Observer/PartnerChangeOptimum.lean#L79) | Optimize one relative phase and saturate each cycle bound by controlled flips. |

## Who can certify how a pair formed?

| Question | Lean result | Technique |
| --- | --- | --- |
| Which spin swaps remember the incoming status? | [`paired`](../../distinctions-lean/Distinctions/Observer/FormationExchange.lean#L104) | Multiply the signed exchange sums and cancel terms shared by the two odd inputs. |
| Which subspaces carry evidence of one parent? | [`split`](../../distinctions-lean/Distinctions/Observer/FormationExchangeSector.lean#L118) | Separate the antisymmetric triplet pair from the two mixed sectors. |
| Does the certificate identify the parent? | [`single`](../../distinctions-lean/Distinctions/Observer/FormationExchangeCensus.lean#L117) | Compress both one-parent alternatives to the same half-projector. |
| How often can a joint reader be certain? | [`joint_read`](../../distinctions-lean/Distinctions/Observer/FormationYield.lean#L27) | Count fixed strings to normalize the rank-three projection and its overlap. |
| How confident can separated readers be? | [`ceiling`](../../distinctions-lean/Distinctions/Observer/FormationRead.lean#L55) | Turn the two swaps into positive rank-one forms by partial transpose. |
| Can a local comparison keep every true case? | [`sharp`](../../distinctions-lean/Distinctions/Observer/FormationYield.lean#L40) | Compare four orthogonal labels and compute the two posterior weights. |
| How often can local readers exclude a single parent? | [`maximum`](../../distinctions-lean/Distinctions/Observer/FormationYield.lean#L57) | Apply the partial transpose bound to the complementary answer. |
| What if the reader excludes a few true cases? | [`robust`](../../distinctions-lean/Distinctions/Observer/FormationYield.lean#L49) | Keep the discarded mass in the complement inequality. |
| Can more shared dimensions beat a joint reader? | [`spectral_bound`](../../distinctions-lean/Distinctions/Observer/FormationSpectral.lean#L56) | Separate the two nonnegative losses at eigenvalues zero and one. |
| How does transposition act on a shared pair? | [`crossing`](../../distinctions-lean/Distinctions/Observer/FormationResource.lean#L61) | Expand its contraction and cross the second ancillary indices. |
| How much can crossed labels contribute? | [`bound`](../../distinctions-lean/Distinctions/Observer/ResourceBound.lean#L30) | Pair off-diagonal terms and use positivity on sums and differences. |
| How does shared entanglement limit correct reports? | [`frontier`](../../distinctions-lean/Distinctions/Observer/FormationConfidence.lean#L98) | Combine the triplet budget with the spectral cap and the two probability bounds. |
| When can a Bell pair give certainty? | [`endpoints`](../../distinctions-lean/Distinctions/Observer/FormationConfidence.lean#L126) | Intersect the middle line with the diagonal and the full single-parent mass. |
| What persists under errors in both frequencies? | [`approximate`](../../distinctions-lean/Distinctions/Observer/FormationConfidence.lean#L136) | Propagate frequency errors through the three linear bounds before conditioning. |
| How can a fair coin make both answers PPT? | [`supply_valid`](../../distinctions-lean/Distinctions/Observer/FormationPPT.lean#L102) | Use the desired effect on the entangled line and split the ancillary swap into two sectors after transposition. |
| Why does the auxiliary coin leave the data unchanged? | [`effective`](../../distinctions-lean/Distinctions/Observer/FormationPPT.lean#L122) | Contract the test with the supplied pair and cancel the orthogonal contribution. |
| Which enlarged PPT measurement achieves each confidence? | [`optimum`](../../distinctions-lean/Distinctions/Observer/FormationOptimum.lean#L35) | Interpolate the transpose budget, construct both test matrices and match the upper bound at fixed report rate. |
| What is the best yes or no accuracy? | [`decision`](../../distinctions-lean/Distinctions/Observer/FormationOptimum.lean#L52) | Count correct rejections as well as correct flags and choose the first corner of the curve. |
| Which subset comparisons attain the curve? | [`maximum`](../../distinctions-lean/Distinctions/Observer/FormationCurve.lean#L222) | Count the selected antisymmetric lines and outside letters, then randomize between adjacent corners. |

## How do local contacts change what a memory shows?

| Question | Lean result | Technique |
| --- | --- | --- |
| What makes two lags agree more often? | [`contact_count`](../../distinctions-lean/Distinctions/Observer/MemorySwitch.lean#L78) | Enumerate the resting and engaged positions of two latches and an outside job. |
| Can a single extra latch position cross the threshold? | [`threshold`](../../distinctions-lean/Distinctions/Observer/MemorySwitch.lean#L89) | Compare the squared excess counts with twice the squared baseline. |
| When does spin correlation equal connectivity? | [`connection`](../../distinctions-lean/Distinctions/Observer/MemorySwitchCluster.lean#L142) | Flip a free component to cancel all contributions from disconnected endpoints. |
| What does a delivered letter reveal at a distant site? | [`signal`](../../distinctions-lean/Distinctions/Observer/MemorySwitchSignal.lean#L60) | Calibrate the local response and replace both endpoint correlations by connected weights. |
| When does a tape preserve microscopic reversal? | [`reversal`](../../distinctions-lean/Distinctions/Observer/MemorySwitchTape.lean#L69) | Reflect the moving tape across the contact and use the local reversal identity. |
| What reverses the order of two exchanges? | [`switch`](../../distinctions-lean/Distinctions/Observer/PersistenceGradient.lean#L103) | Transpose the position index of the squared difference. |
| What limits a reversed two-step gradient? | [`ppt`](../../distinctions-lean/Distinctions/Observer/PersistenceGradient.lean#L111) | Move the transpose to the state and bound the direct two-step difference by four one-step costs. |
| How far is a positive witness from all PPT states? | [`separation`](../../distinctions-lean/Distinctions/Observer/PersistenceGradientWitness.lean#L56) | Rescale the witness into a test effect and apply the trace distance bound. |

## Which writes have to depend on history?

| Question | Lean result | Technique |
| --- | --- | --- |
| Where is the writer inside one repeated collision? | [`factor`](../../distinctions-lean/Distinctions/Observer/CollisionCut.lean#L111) | Invert a reader with fixed next input on its range and compare the two basis tests with the plus test. |
| What words permit perfect repair for a known reset? | [`matched`](../../distinctions-lean/Distinctions/Observer/PerfectVisit.lean#L169) | Combine orthogonality of the reset outputs with diagonal and cross terms of private erasure. |
| Can opposite inputs leave identical conditional supports? | [`same_next`](../../distinctions-lean/Distinctions/Observer/QuantumDate.lean#L198) | Reset opposite sites and span over both unseen components for each reported answer. |
| Do zero-weight histories affect the count? | [`limits`](../../distinctions-lean/Distinctions/Observer/QuantumHistory.lean#L151) | Sum squared norms of the hidden components and identify the occupied span. |
| What if the laws have unequal budgets? | [`asymmetric`](../../distinctions-lean/Distinctions/Observer/QuantumSchedule.lean#L147) | Charge any unmatched fixed date to both single-law budgets and matched dates to paired runs. |
| How many fixed dates can a collision have? | [`calendar`](../../distinctions-lean/Distinctions/Observer/CollisionSchedule.lean#L100) | Complete every possible prefix to transfer the record cap to the remaining budget. |
| Can both local rays move in a product code? | [`fixed_site`](../../distinctions-lean/Distinctions/Observer/MovingCode.lean#L112) | Compare cross terms from pairs of histories and use agreement with a third history. |
| How far can the unfixed ray move? | [`circles`](../../distinctions-lean/Distinctions/Observer/MovingCode.lean#L244) | Compute the oriented volume of three Bloch vectors from a cyclic product of overlaps. |

## Can one gate meet the quantum minimum?

| Question | Lean result | Technique |
| --- | --- | --- |
| How can a machine remember without losing reversibility? | [`adaptive_gate`](../../distinctions-lean/Distinctions/Observer/LearnerGate.lean#L210) | Save a receipt on a private tape and extend the occupied columns to a permutation. |
| Does clean service preserve superpositions? | [`clean_superposition`](../../distinctions-lean/Distinctions/Observer/LearnerQuantum.lean#L41) | Expand the permutation isometry and factor out the answer for each address. |
| How many dates change on reachable addresses? | [`physical_count`](../../distinctions-lean/Distinctions/Observer/LearnerHistory.lean#L103) | Project the tape histories to three controller states. |
| Is the permutation a quantum collision? | [`realizes`](../../distinctions-lean/Distinctions/Observer/LearnerBlocks.lean#L67) | Reindex the inner product of the two input columns by the full wire permutation. |
| What can a reference learn from the private tape? | [`erase_line`](../../distinctions-lean/Distinctions/Observer/LearnerTests.lean#L76) | Test pairs of arbitrary amplitudes on the incoming line and use distinct outgoing words. |
| How many directions survive a reset of the constructed learner? | [`after_line`](../../distinctions-lean/Distinctions/Observer/LearnerExposure.lean#L48) | Evaluate both reset components on a basis vector and span the surviving line. |
| What is the exact quantum price of a calendar? | [`minimum`](../../distinctions-lean/Distinctions/Observer/LearnerOptimal.lean#L248) | Identify reachable lines with tape addresses and optimize over every qualified finite collision. |
| Which extra faults still respect the mistake cap? | [`all_words`](../../distinctions-lean/Distinctions/Observer/LearnerPaths.lean#L126) | Propagate zeros for products of local Kraus components preserving a common ray. |
| Can the learner admit time reversal? | [`microreversible`](../../distinctions-lean/Distinctions/Observer/LearnerReversal.lean#L106) | Double the private space and exchange the two sectors away from the empty tape. |
| Can a fixed Hamiltonian perform the collision? | [`realization`](../../distinctions-lean/Distinctions/Observer/LearnerSpectrum.lean#L297) | Resolve the finite permutation into frequencies and differentiate the resulting unitary group. |

## Can a reader share a hidden arrival?

| Question | Lean result | Technique |
| --- | --- | --- |
| Can the prescribed columns be part of a reversible unitary? | [`reversible`](../../distinctions-lean/Distinctions/Observer/ServiceGate.lean#L196) | Pair a subspace with its reversed output and complete the orthogonal complement. |
| How much can a reverse trigger change the output? | [`tagged`](../../distinctions-lean/Distinctions/Observer/ServiceGateTrigger.lean#L97) | Telescope the difference along the nominal search path. |
| What does each recipient see? | [`public`](../../distinctions-lean/Distinctions/Observer/ServiceGateSharing.lean#L86) | Trace the symmetric sharing amplitudes over two indices, retaining the old memory blocks. |
| How do the service columns and ordinary motion coexist? | [`sharing_gate`](../../distinctions-lean/Distinctions/Observer/ServiceGateSharing.lean#L192) | Embed the private slices in reserved storage and extend the specified isometry. |
| Can a moving queue exclude its reversed trigger? | [`stationary`](../../distinctions-lean/Distinctions/Observer/ServiceGateQueue.lean#L219) | Reflect the register and choose distinct letters at exchanged positions. |
| Can the real Bell width pay for complex superpositions? | [`of_entropy`](../../distinctions-lean/Distinctions/Observer/ServiceGateBudget.lean#L57) | Lift a real basis of the occupied span and bound the dimension of its complex span. |
| How many parent directions can one age need? | [`counting`](../../distinctions-lean/Distinctions/Observer/ServiceGateRank.lean#L85) | Discard coordinate registers, enlarge the old slots, then sum over entry dates. |
| How can a private reader undo the embedding? | [`packed_gate`](../../distinctions-lean/Distinctions/Observer/ServiceGatePacking.lean#L54) | Reserve an orthonormal family of private columns and invert it on its image. |
| Can a smaller trigger activate with large probability? | [`rank_fraction`](../../distinctions-lean/Distinctions/Observer/ServiceGateLeak.lean#L45) | Sum the tracial ray probabilities over an orthonormal basis of the tested space. |
| Can every service age share one decoder? | [`age_gate`](../../distinctions-lean/Distinctions/Observer/ServiceGateAges.lean#L44) | Allocate both child coordinates and telescope the norm error through the ordinary queue. |
| How long must a uniform register wait for the trigger? | [`scan`](../../distinctions-lean/Distinctions/Observer/ServiceGateWindow.lean#L200) | Count incompatible overlaps and bound the second moment of the number of occurrences. |

## When must a repair learn from the past?

| Question | Lean result | Technique |
| --- | --- | --- |
| How many noise operations suffice to contract all directions? | [`criterion`](../../distinctions-lean/Distinctions/Observer/NoiseWord.lean#L262) | Count the dimensions preserved by every word up to a fixed length. |
| Why do three qubit operations suffice? | [`three_qubit`](../../distinctions-lean/Distinctions/Observer/NoiseQubit.lean#L219) | Use Kraus products to rule out a channel that preserves only a plane. |
| Can a qubit really need three operations? | [`shortest_contraction`](../../distinctions-lean/Distinctions/Observer/NoiseWordExample.lean#L148) | Dephase, rotate by Hadamard, then dephase again. Check every shorter word. |
| Which two dimensions escape one order of reset tests? | [`one_order`](../../distinctions-lean/Distinctions/Observer/ResetRank.lean#L103) | Solve for the two free entries of a complex cross matrix. |
| When do all sixteen dimensions become visible? | [`both_orders`](../../distinctions-lean/Distinctions/Observer/ResetRank.lean#L130) | Apply both test orders to one common matrix, then solve for the remaining two entries. |
| How many laws pass all the paired matrix tests? | [`at_most_two`](../../distinctions-lean/Distinctions/Observer/ResetAlternatives.lean#L193) | Trace against inverse Gram matrices and count orthogonal columns. |
| How many dates require a history-dependent encoding? | [`minimum`](../../distinctions-lean/Distinctions/Observer/Scheduled.lean#L412) | Pair adversarial inputs on scheduled dates and construct a three-state policy. |
| What if the response also follows a fixed schedule? | [`clock_threshold`](../../distinctions-lean/Distinctions/Observer/Scheduled.lean#L438) | Force one shared mistake across each pair of histories and alternate the guesses in two blocks. |

## What does it take to prepare the apparatus?

| Question | Lean result | Technique |
| --- | --- | --- |
| How does Hellinger loss control relative entropy? | [`kl_le_loss`](../../distinctions-lean/Distinctions/Observer/Formation.lean#L176) | Use a common tangent and a second moment to keep the logarithmic correction. |
| How does a recovery guarantee constrain preparation? | [`formation`](../../distinctions-lean/Distinctions/Observer/FormationRecovery.lean#L71) | Interpolate to a nonnegative coefficient before applying the fidelity triangle. |
| When does a linear entropy bound fail? | [`no_linear_bound`](../../distinctions-lean/Distinctions/Observer/FormationException.lean#L63) | Compare binary entropy near zero with the cost of mixing two positive eigenvalues. |
| How much energy does a mismatch between two routes cost? | [`weighted_identity`](../../distinctions-lean/Distinctions/Observer/ColdSupply.lean#L62) | Separate the anchor profile from the squared differences along each route. |
| Which states attain the two-route energy bound? | [`sine_rigidity`](../../distinctions-lean/Distinctions/Observer/ColdSupply.lean#L120) | Take out the sine profile. Each remaining vector must agree with its neighbor and be fixed by its contact. |
| Which spectral bounds set the time of a correlation drop? | [`first_hit`](../../distinctions-lean/Distinctions/Observer/ColdTime.lean#L95) | Use the first two energy-change moments to bracket the first crossing. |
| How does a phase register suppress coherent returns? | [`average`](../../distinctions-lean/Distinctions/Observer/PhaseFilter.lean#L76) | Average over more roots of unity than there are steps to isolate unmarked histories. |
| How far can a sequence of missed triggers move the state? | [`balance`](../../distinctions-lean/Distinctions/Observer/QuietBranch.lean#L42) | Subtract a real multiple of the surviving branch from the nominal state and telescope the orthogonal splits. |
| How tight is the error bound after phase averaging? | [`accounting`](../../distinctions-lean/Distinctions/Observer/MarkedReturn.lean#L61) | Telescope the missed projections at half amplitude and keep both remainder terms. |

## What can a single return test?

| Question | Lean result | Technique |
| --- | --- | --- |
| What amplitude did the receiver actually lose? | [`projection_loss`](../../distinctions-lean/Distinctions/Observer/Receiver.lean#L104) | Write the shortfall as a sum of squared residuals in the message blocks. |
| Does one persistent ray fix a marginal? | [`mode_stationary`](../../distinctions-lean/Distinctions/Observer/Receiver.lean#L131) | Use the zero projection loss separately on each message. |
| Which receiver can maintain a full rank reference? | [`matched_receiver`](../../distinctions-lean/Distinctions/Observer/Receiver.lean#L153) | Factor the persistent matrix and solve for the receiving blocks in that frame. |
| Can a normalized receiver double the input weight? | [`wrong_adjoint`](../../distinctions-lean/Distinctions/Observer/Receiver.lean#L208) | Test the misplaced adjoint on a two-level reset channel. |
| Which directions must two paths agree on to avoid any loss? | [`persistence_iff_span`](../../distinctions-lean/Distinctions/Observer/ReturnLoss.lean#L108) | Telescope escaped squared norms and extend equality over the orbit span. |
| What controls the displacement of a returning packet? | [`orbit_error_sum_sq`](../../distinctions-lean/Distinctions/Observer/ReturnLoss.lean#L152) | Use isometry and sum Cauchy–Schwarz estimates over the observed orbit. |
| How often must a coupled failure port be occupied? | [`time_average_bound`](../../distinctions-lean/Distinctions/Observer/DarkPort.lean#L123) | Use the nearest energy gap and average the normalized mode bounds under a dephasing identity. |
| When do two dark energy lines force an affine contact to vanish? | [`two_dark_lines`](../../distinctions-lean/Distinctions/Observer/DarkPort.lean#L139) | Evaluate the affine operator on two distinct eigenvalues. |

## How much data determines an action?

| Question | Lean result | Technique |
| --- | --- | --- |
| When do two samples identify a continuous additive action? | [`two_times`](../../distinctions-lean/Distinctions/Observer/Inverse.lean#L18) | Use independent times to exclude a cyclic equality subgroup. |
| How do residual errors affect iterative reconstruction? | [`error`](../../distinctions-lean/Distinctions/Observer/Inverse.lean#L82) | Separate geometric decay from the amplified data error. |
| Can mean position distinguish every binary state? | [`position_rank`](../../distinctions-lean/Distinctions/Front/Position.lean#L74) | Recover three coordinates or exhibit a missed antipodal pair. |
| Why do three sizes leave blind frequencies? | [`three_fail`](../../distinctions-lean/Distinctions/Flight/Minimum.lean#L67) | Fit three integer resonances on a future light cone. |
| Can four sizes recover a coefficient in the presence of error? | [`stable_on_compact`](../../distinctions-lean/Distinctions/Flight/Stability.lean#L57) | Remove the zero singularity and bound the decoder on a compact set. |

## How can a spectral channel be excluded?

| Question | Lean result | Technique |
| --- | --- | --- |
| Does shear cancellation depend on the transverse basis? | [`all_screens`](../../distinctions-lean/Distinctions/Radiation/Basis.lean#L88) | Split a transverse vector and handle the collapsed axis separately. |
| When does silence eliminate measured sector weight? | [`silence`](../../distinctions-lean/Distinctions/Radiation/Silence.lean#L50) | Lift a witness to an open patch and use positive measure. |
| Do two finite speed limits allow different responses away from contact? | [`finite_speed`](../../distinctions-lean/Distinctions/Front/Retarded.lean#L121) | Eliminate a polynomial ambiguity on an exterior patch. |
| Which symbol shifts are invisible? | [`gauge`](../../distinctions-lean/Distinctions/Gravity/Ward.lean#L51) | Expand the divergence and cancel the contracted terms. |
| Can nonnegative channels cancel a positive signal? | [`noHidden`](../../distinctions-lean/Distinctions/Observer/Residues.lean#L26) | Separate products with strictly positive factors. |
| What do the tested rows imply? | [`certificate`](../../distinctions-lean/Distinctions/Collision/Matrix.lean#L121) | Verify an integer combination of rows in the kernel. |

## What can be optimized or counted exactly?

| Question | Lean result | Technique |
| --- | --- | --- |
| Which support reaches the maintenance maximum? | [`maintenance_peak`](../../distinctions-lean/Distinctions/BeforeObservers/Maintenance.lean#L161) | Concentrate graph weights on a largest clique. |
| Where should a fixed budget of splits be placed? | [`optimal_intervals`](../../distinctions-lean/Distinctions/Autonomy/Intervals.lean#L62) | Rewrite the interval objective in terms of boundary counts. |
| How long does the four-slot chain take? | [`aligned_duration`](../../distinctions-lean/Distinctions/Formation/FirstPassage.lean#L252) | Sum the first-hit law using a geometric survival bound. |
| Can randomization lower the audit cost in the two examples? | [`expected_prices`](../../distinctions-lean/Distinctions/Fifty/Expected.lean#L146) | Compare decision trees on almost every random tape. |
| How tightly can two-deletion certificates be bounded? | [`bracket`](../../distinctions-lean/Distinctions/TwoDeletions/Uniform.lean#L111) | Compare a lower construction with a uniform pruning bound. |

## Search from the repository root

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
