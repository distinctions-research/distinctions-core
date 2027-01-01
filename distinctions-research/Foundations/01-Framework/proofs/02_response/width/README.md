# Objects from distinctions — local tests of reversible dynamics

This note develops a finite Boolean model. The statements below are derivations for this project. Priority has not been established. All logarithms are binary.

## Definitions

A distinction is a labeled yes/no question. Start with a list of forbidden partial answer patterns. Objects are total profiles that contain none of them. A transition is a jointly allowed profile over present and next answers. Determinism and totality require exactly one next profile for each present one. Neither follows from consistency alone.

For a relation R on m visible coordinates, let C_k(R) contain any profile whose restriction to every k coordinates occurs in some row of R. Different restrictions can use different rows. The minimum k with C_k(R)=R is its width here. This is k-decomposability, equivalently minimum CNF clause width without extra variables. A forbidden partial pattern gives one clause, and conversely. The number of clauses is unrestricted.

For a permutation F of 2^n states use R={(x,F(x))}. We also minimize width over relabelings P of the states, applied identically at both times, i.e. P F P^-1. This permits any bijective n-bit code. The cost of translating to the code is ignored. Two permutations are conjugate exactly when their cycle lengths agree, by matching corresponding cycles in order. The graph always has width at most n+1 by checking each output against the entire input.

## Width two

Any relation given by binary or unary constraints is closed under coordinatewise majority of three rows. On any two coordinates two majorities share at least one supporting row. Thus a total deterministic graph of width two preserves majority, even if auxiliary Boolean variables are existentially projected away (take majority of witnesses).

For each nonconstant output bit choose adjacent inputs on opposite sides of its cut. For an arbitrary third input z, majority of the three inputs equals whichever endpoint matches z in the differing coordinate. The majority of the three output bits equals the bit for z. So the bit is a copy or complement of that input coordinate. Reversibility requires every coordinate exactly once. Conversely signed coordinate permutations admit pairwise tests.

## A transposition has minimum width n for n >= 3

Write a and b for the moved states. The false row (a,a) must be rejected. Any test of fewer than n visible bits misses both copies of some coordinate i. If a with bit i flipped is fixed, its true diagonal row passes the same test. If that neighbor is b, the true row (a,b) agrees on all tested bits. Hence this false row survives every test of size below n in every encoding.

For the upper bound encode the moved pair as all zeros and all ones. When x_i differs from any x_j, require y_i=x_i by ternary tests. For each i, when all other input bits are zero require y_i=1, and when all others are one require y_i=0. These n-bit tests agree with the fixed mixed inputs and force exactly the desired swap on uniform inputs.

More generally a nonidentity permutation moving s states must have width at least n-log2(s). Rejecting a false diagonal row at a moved point with k bits excludes every diagonal row on a subcube of dimension at least n-k. All those inputs must move.

## Auxiliary variables

Let h be the count of existential Boolean variables in a conjunction of tests of size at most k. A visible row is accepted if some assignment of the h variables satisfies every test. For a single swap and each fixed k >= 3, the minimum h over both encodings and formulas is Theta(n^(1/(k-1))) as n grows.

Lower bound. Substitute y=x to test fixed points. At moved state a the restricted CNF on h hidden bits is unsatisfiable. Keep all purely hidden clauses. Discard clauses satisfied by a visible literal. For each distinct remaining hidden subclause retain one original representative, including the empty hidden part. These representatives have at most k-1 hidden literals. Together with purely hidden clauses they remain unsatisfiable at a. Every neighbor of a except possibly b is fixed, so each of at least n-1 coordinate directions must appear among the visible literals retained. Counting supports gives

    n-1 <= sum_{j=0}^{k-1} (k-j) 2^j binom(h,j).

For k=3 this reads n-1 <= 3+4h+4 binom(h,2). The bound allows arbitrary numbers of clauses and arbitrary recoding.

Upper bound. Encode the swap as a flip of x_0 when all n-1 controls are zero. Copy the controls, enforce y_0 = x_0 XOR b, and require b implies each control is zero. It remains to require one true literal amongst b and the controls. Arrange these n literals in a (k-1)-dimensional grid of side ceil(n^(1/(k-1))). For each axis introduce one Boolean per index and require some index selected using a standard ternary OR chain. For each cell, simultaneous selection of its k-1 indices implies its literal. Forbid padded cells. A witness can select one true cell. Conversely any witness selects at least one cell and forces it true. This costs O_k(n^(1/(k-1))) hidden bits and O_k(n) tests.

These witnesses need not be unique. They are certificates of compatibility. The result gives no runtime bound for finding them. In particular it is not a lower bound on working memory or circuit depth. Under uniform input a zero-cost guess of identity except for copying the bits already has error 2/2^n, so approximate variants need a carefully chosen distribution or worst-case condition.

## Reproduction

Run python3 check.py and python3 selectors.py with assertions enabled. Only the Python standard library is needed. The former enumerates all 8! permutations, then verifies 227 explicit certificates for 16-state conjugacy classes. Each successful line of four.txt contains cycle lengths, zero surplus rows, and the images of 0 through 15 in hexadecimal. Nonzero scores are search failures and are ignored. For the four remaining classes the checker exhausts single cycles of lengths 2 through 5 through zero. XOR translation can move any chosen point of a cycle to zero while preserving width. For width two, enumerate signed coordinate permutations. The resulting counts by minimum width (2,3,4) are (6,16,0) on 8 states and (9,218,4) on 16 states. The latter four minima are certified by exhaustive tests and explicit examples. The second script checks the ternary construction at n=2 through 6 by brute force.

Optional search regeneration on Linux with GCC: g++ -O3 -march=native search.cpp -o search && ./search > new.txt. The search uses simulated annealing over state label swaps. Its output may depend on the C++ standard library. The supplied witnesses are verified separately by exact projection in Python.

## Related frameworks

- Stone duality notes for points as Boolean valuations and contravariance.
- Gottlob, On Minimal Constraint Networks for decomposability of relations.
- Isomorphic Boolean networks and dense interaction graphs for state relabeling. Interaction indegree differs from joint constraint width.
- The CNF Encoding Complexity of Boolean Functions for related auxiliary-variable models and clause count.
