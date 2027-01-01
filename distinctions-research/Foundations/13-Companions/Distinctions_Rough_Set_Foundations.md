# From distinctions to rough sets

**An object, for a specified observer, is an indiscernibility class of admissible configurations.**

We can keep the original starting point. Give a collection of binary questions C and specify which joint answers are possible. Let U be the set of admissible answer profiles. Each question becomes a **condition attribute** a on U, with a(x) equal to the answer recorded in profile x. This constructs a Pawlak information system (U,C) [1, 2].

For a fixed observer reading B ⊆ C, two configurations are **indiscernible** when their values agree on every selected attribute.

> IND(B) = { (x,y) ∈ U × U : a(x) = a(y) for every a ∈ B }

|Earlier wording|Term to use in the manuscript|
|---|---|
|A binary question|A binary attribute a. The answer a=1 defines a subset of U.|
|A distinction between x and y|Discernibility. An attribute separates the pair when its values differ.|
|The observer’s view|The attribute set B and the partition it induces. An active observer also needs a policy for choosing tests.|
|An emergent object|The indiscernibility class [x] of a configuration relative to B, also called an elementary set or granule.|
|The space of visible objects|The quotient U/IND(B), consisting of those classes.|

**Keep the levels separate.** Pawlak’s objects are the elements of U. Our emergent objects are the classes in the quotient. A class can become one element of the universe at the next level. An attribute on that quotient is well defined precisely when it is constant on every class downstairs.

**Why compatibility still matters.** For three binary attributes constrained to even parity, U has four elements. Any two attributes determine the third. The same three questions with every combination allowed give eight elements. The questions alone leave the constraint unspecified.


## How much can the observer decide?

**A configuration belongs to one granule. An event may cut through several granules. Rough approximations describe that event.**

Let X ⊆ U and let [x] denote the IND(B) class of x. The **lower approximation** includes x when its entire class lies inside X. The **upper approximation** includes x when its class meets X. Their difference is the **boundary region**.

For example, a four-member class with two members in X lies entirely in the boundary region. A class contained in X lies in both approximations. A class disjoint from X lies in neither.

For a decision attribute d, the **positive region** POS_B(d) is the union of the lower approximations of all decision classes. These are the configurations whose decision is determined by B. We write B → d for the functional dependency asserting that equal B values imply equal decisions.

> B → d     ⇔     IND(B) ⊆ IND({d})     ⇔     POS_B(d) = U

### Reducts, core and size [2–4]


A **decision-relative reduct** is an inclusion-minimal B preserving the positive region obtained using C. This is the positive-region convention. The **core** is the intersection of all these reducts. A **minimum-cardinality reduct** has the fewest attributes. We allow the empty set when no attribute is needed, so a constant decoder costs zero reads.

On a consistent decision table, each opposite-decision pair contributes one entry to the decision-relative discernibility matrix. It lists the condition attributes that distinguish the pair. A set of attributes determines d exactly when it meets every such entry. The reducts are the inclusion-minimal hitting sets.

**A warning about noisy data.** If identical full inputs have conflicting decisions, preserving the positive region need not recover every decision. It can also differ from minimizing classification error. Name the preservation criterion when reporting a reduct. A 99-to-1 mixed cell is outside the positive region even if the majority decision is right 99% of the time.


## One table or several?

**Before calculating a reduct, decide which differences in the output the observer can detect.**

For a stored Boolean program f and an occasion x, force the chosen output port to zero and one. Recompute its downstream consumers, holding the rest of that occasion fixed. Retain the row exactly when the observer reports different outcomes. The decision attribute of that row is the required bit f(x). The observer might compare a score, an action or a longer transcript. Each choice can produce a different decision table.

|Question|Mathematical condition|
|---|---|
|Separate decoders|In every use u, choose a possibly different set Sᵤ that determines d on its subtable.|
|Shared inputs|The same S determines d within every subtable. Decoders may differ by use.|
|Shared inputs and decoder|S determines d on the pooled table. This adds all cross-use pairs with opposite decisions.|

### The Estuary example in standard terminology


For residents 162 and 302 in seed 5701, the separate subtables had the same unique decision-relative reduct, {A,C}. On the pooled table, B was in the core too. The rows 010 and 000 required opposite decisions and differed only on B. No decoder observing only A and C could separate that pair. Here A, B and C denote the individual inputs in the previous study.

This is a reanalysis of recorded single-port interventions. It identifies a requirement for imitating those recorded decisions. The observations do not measure the long-run reward of actually deleting B.

**Terminology that matters.** A dynamic reduct in the classical sense [5] must be a reduct of the full table and of designated subtables. A common decoder can work even when no such reduct exists. Here the pooled reduct {A,B,C} is sufficient locally and fails local minimality.

> To decide what a shared rule may discard, compute discernibility across the proposed uses. Keep the use identifier as an input only when the system can actually supply it.


## When a representation can update itself

**A learner that gets to read the world again has a different problem from a learner that must carry its own state forward.**

Take a finite universe U, a decision d and a total deterministic transition Tᵤ for every permitted command u. Write B(x) for the tuple of retained attribute values. An autonomous implementation must produce the current decision and the next retained tuple from its stored tuple and the command.

> d(x) = g(B(x))            B(Tᵤ x) = Fᵤ(B(x))

Such functions exist on reachable tuples exactly when IND(B) respects the decision and is stable under every transition. In automata theory this is an **output-preserving congruence**, equivalently a bisimulation equivalence in this deterministic setting [6].

### The test is another functional dependency


Form columns for the current decision and the next value of each retained attribute under each command. Check whether equal B values force agreement in every column.

> B → d            and            B → a ∘ Tᵤ   for every a ∈ B and command u

**Proof.** A disagreement on one column requires a single tuple to produce two answers. If all columns agree, define each answer using any representative. The transition then repeats correctly by induction on the length of the command sequence.

### Three different targets for reduction


**Present decisions.** Use d as the decision column. **Future decisions.** Use the vector of decisions after every command word, including the empty word. Its distinct values form the behavioral equivalence classes. **Retained attributes.** If the learner must also reproduce the chosen attributes every tick, include their next values as above.

The last test depends on the chosen attribute set. Adding a column can create a new obligation to predict that column. Ordinary decision sufficiency is preserved when a reader gains more inputs. Autonomous updating of those same inputs need not be.


## A two-bit example with an arbitrary gap

**Two raw bits suffice to predict every future decision. Keeping those two bits accurate at every tick can require an arbitrarily large memory.**

Let the state have r=n+2 binary attributes (a,b,z₁,…,zₙ), and let the visible decision be a. There is one command. If a=0, keep it zero and rotate the remaining bits one place to the left. If a=1, replace every bit by the current b.

|Current condition|Visible decision sequence|Stored pair (a, a AND b)|
|---|---|---|
|a=0|0, 0, 0, …|00|
|a=1 and b=0|1, 0, 0, …|10|
|a=1 and b=1|1, 1, 1, …|11|

**One raw attribute determines the present.** The decision is a. **Two determine the entire future.** The unique decision-relative reduct of the table of future sequences is {a,b}. Flipping a can change the first decision and flipping b can change the second when a=1.

**Every raw attribute is required for a stable projection.** A projection supporting the decisions must include a and b. While a=0, each hidden position eventually rotates into b. Dropping any position would merge two configurations whose later b values differ. No proper projection containing a,b is stable.

### One derived attribute removes the problem


Let c=a AND b. With the code (a,c), the decoder reads a and the next code is simply (c,c). The three behavioral classes require at least two bits and this code attains the bound. The derived attribute c is also the next decision, the pullback of a through the command.

> The learner can forget what b does whenever a=0. An obligation to reproduce the raw b would force it to remember the entire rotating register.

This construction illustrates the cost of fixing a particular representation. The rotation and the code are specified by hand. Learning such a code from experience remains an empirical problem.


## The cost of preserving an interface

**Once we specify which attributes must remain externally readable, the minimum additional memory has an exact expression.**

Require the system to expose the tuple B and the decision d at every step. Start with the partition by (B,d). Repeatedly split each block according to the successor block under each command. Stop when no block splits. Call the result P. On a finite universe this terminates. P is the coarsest stable refinement because every stable partition preserving B and d must respect each successive split.

For each current tuple value b, count the blocks of P inside its fiber. Let M be the largest such count. With B stored unchanged and arbitrary extra binary attributes, the minimum number of additional bits is

> ⌈log₂ M⌉.

**Lower bound.** Two states in different blocks inside the same fiber must receive different supplemental codes. Otherwise the same full code would promise different future values of B or d. **Upper bound.** Number the blocks inside each fiber separately. The current tuple and the local number identify a block. Stability makes every successor block well defined, so the augmented code updates autonomously.

In the rotating example M=2ⁿ for B=(a,b), so exactly n extra bits are needed. Replacing b by the derived c avoids that cost. Enumeration of every raw subset for r=2 through 10 matched the formulas. The count assumes exact deterministic updates, arbitrary encoding at initialization, no fresh observations and no charge for logic or lookup tables.

## References and scope

1. Pawlak · Rough sets (1982) — Approximation spaces and rough equality.
2. Pawlak and Skowron · Rudiments of rough sets (2007) — Indiscernibility, dependency, reduction and core.
3. Pawlak and Skowron · Rough sets and Boolean reasoning (2007) — Decision-relative discernibility. Our convention permits empty reducts.
4. Miao et al. · Relative reducts in consistent and inconsistent tables (2009) — Differences among preservation criteria.
5. Bazan, Skowron and Synak · Dynamic reducts (1994) — Reduct stability across subtables.
6. Rutten · The Method of Coalgebra (2019) — Chapter 8, Proposition 142 on deterministic automata and quotients.

## Reproduce the finite example

Run with Python 3.10 or later. The script uses the standard library. The test enumerates every set of raw attributes and checks the stable refinement and the proposed two-bit encoding. It does not train a learner.

```python
from itertools import product
from collections import Counter
def identify(keys):
    d={}
    return tuple(d.setdefault(k,len(d)) for k in keys)
def verify(r):
    U=range(1<<r)
    a=1<<(r-1); b=a>>1
    def T(x):
        if x&a: return (1<<r)-1 if x&b else 0
        return ((x<<1)&(a-1))|int(bool(x&b))
    outputs=tuple(int(bool(x&a)) for x in U)
    nxt=tuple(map(T,U))
    def refine(P):
        while True:
            Q=identify((P[x],P[nxt[x]]) for x in U)
            if Q==P:return Q
            P=Q
    behavior=refine(identify(outputs))
    assert len(set(behavior))==3
    def functional(inputs,targets):
        observed={}
        return all(observed.setdefault(k,t)==t for k,t in zip(inputs,targets))
    w=r;v=r;s=r
    for m in U:
        keys=[x&m for x in U];cost=m.bit_count()
        if functional(keys,outputs):
            w=min(w,cost)
            if functional(keys,behavior):v=min(v,cost)
            if functional(keys,[y&m for y in nxt]):s=min(s,cost)
    P=refine(identify(x&(a|b) for x in U))
    assert max(Counter(key for key,p in {(x&(a|b),P[x]) for x in U}).values())==2**(r-2)
    assert all((int(bool(y&a)),int(bool(y&a and y&b)))==(int(bool(x&a and x&b)),)*2 for x,y in enumerate(nxt))
    assert (w,v,s)==(1,2,r)
    print(r,len(U),w,v,s,len(set(P)),r-2)
print('r states current future raw_stable classes_retaining_ab additional_bits')
for r in range(2,11):verify(r)
```
