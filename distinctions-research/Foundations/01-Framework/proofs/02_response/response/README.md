# Distinctions II · What survives a change of representation?

The question here is whether one can specify how hard a task is before choosing its representation. The results are derivations for this project. I make no priority claim. The asymptotic proofs stand on their own. The small computations are checks, not evidence for asymptotics.

## Main conclusions

1. For a fixed external interface, take all answers to all allowed future questions. This entire response table survives every faithful state encoding, up to row order or duplicate copies. Its rank and spectrum measure what can be answered cheaply under a specified readout. Its row count measures how many states the interface distinguishes. These need not resemble each other.
2. A rotating binary register plus a single XOR bit gives a clean separation. Conjugate individual operations can generate either 2n or 2^n linearly independent future predictions. Both systems need only n+1 bits to execute. They also have the same number of distinguishable states.
3. Hidden explanations, even unique ones, can be hard to check by a specified local inference rule. A swap admits about ((k−1)! n)^(1/(k−1)) auxiliary bits at width k. With no search allowed, the exact optimum under unit refutation on complete visible rows is max(0,ceil((n−k)/(k−2))). A bounded search tree interpolates between them.
4. There is a separate invariant for bare reversible dynamics. Approximate description length under state relabeling can be bounded from both sides. Even two individually identical full cycles can be incompressible together.

## How to read this

- [Response geometry](response.md) develops the ring example, a faster finite-field construction, the approximation bounds, and storage, read and rewrite costs.
- [Constraint width and proof search](inference.md) gives the swap proofs, a stronger general lower bound and the interpolation theorem.
- [How much of the dynamics must be specified?](description.md) proves the single-action and shared-action counting results.
- [Literature and scope](references.md) distinguishes established frameworks from the deductions in these notes.

## Reproduction

Use Python 3.10+ and NumPy for the three dynamics scripts. The local constraint script requires only the standard library. Keep assertions enabled. Run in this directory.

    export OPENBLAS_NUM_THREADS=1
    python future.py
    python fast.py
    python ring.py
    python local.py

- ring.csv compares exact ranks using actual transitions on every state. Columns marked “all” take the union of all horizons, via breadth-first traversal until the measurement orbit closes. The last three columns refer to the fixed horizon n−1.
- fast.csv and horizon.csv give the finite-field results. All ranks from the scripts are certified by exact Gram equalities of sign vectors with small integer inner products representable exactly in double precision.
- orbit.csv checks the two-involution construction. random.csv follows its exact finite-state probability recursion in floating point for independent fair actions. access.csv gives analytic bit-probe lower bounds and an explicit balanced block scheme for a 16-bit payload.
- local.csv checks 30 formulas, k=3,4 and n=3 through 7. Each formula is tested on every input/output pair. The solver counts all satisfying hidden assignments, checking uniqueness for every valid row and tracking search leaves for rejected rows. UP denotes pure unit propagation. The sharp asymptotic constant construction and the counting results are analytic only.
- The scripts use synthetic tasks. No model was trained. “Error” is the optimal population squared loss of a specified readout, not an observed neural network loss.

A technical caution. The two kinds of auxiliary bits in these notes do different jobs. In the probe model a code persists and must work for every future query. In the constraint model a certificate is local to a particular transition. An upper bound in one model need not transfer to the other.
