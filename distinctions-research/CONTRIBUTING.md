# Contributing a result

Suppose a proof assumes the detector carries a label. Can a reader tell where the proof uses it? A useful contribution might exhibit two experiments the unlabelled detector confuses. That example belongs beside the theorem.

## Write the result

Use the [editing standard](Guide/Editing.md) to plan the example and the revision. Give the statement in ordinary language and link its formal version or its precise location in the paper. A short correction needs only the affected claim, the evidence and the replacement wording.

| Evidence | Include with the change |
|---|---|
| Lean proof | Qualified name, source, independent assumptions and a passing build in its own project |
| Analytic argument | Exact section, derivation, boundary cases and any steps taken as hypotheses |
| Calculation | Inputs, executable command, expected invariant and a tolerance for numerical comparisons |
| Open problem | Smallest remaining implication, existing obstruction and the observation that would settle it |

Link an original question to its resolution. Preserve restrictions such as exact recovery, error model, finite size and admissible controls. Make novelty or priority claims only with independent evidence.

## Prepare a review

Use [the data guide](AGENTS.md) to find the relevant indexes. Check the [build instructions](Guide/Formalization.md) and [verification steps](Guide/Verification.md). Record commands that passed and any checks you could not run. Keep mathematical citations by author, work and section. Use relative paths. Review PDF text and embedded objects before inclusion.

Preserve attribution. Include only material for which the necessary distribution rights are available. Follow the [reuse terms](LICENSE). Original software and Lean use MIT. Original writing and figures use CC BY 4.0. Identify any separate licenses and update [the credits](ATTRIBUTION.md).
