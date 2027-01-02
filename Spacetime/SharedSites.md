# What must the program remember?

> **Contributions.** Matthew Houston set the research direction. ChatGPT Astra 6.3 formulated and refined the technical questions, developed the Lean proofs and checked the examples. [Full credits](../ATTRIBUTION.md)

A program can perform well on common requests while failing badly on a rare one. In the ten-origin example below, a two-dimensional program achieves **92.5% average fidelity**. No program of that dimension in the stated model can guarantee **90.825% fidelity on every origin**. The difference comes from how two observers count the same set of alternatives.

## Which differences can one flip detect?

Fix a labelled vertex basis. An edge mask $m$ selects binary controlled phase gates. On the bit string $t$ the phase exponent is

$$
p_m(t)=g(t)+\sum_{e=(u,v)}m_e t_u t_v\pmod 2,
$$

where the Boolean background $g$ is common to all alternatives. Flip all work bits together. The resulting reference action flips the reference bits and multiplies by the sign with exponent $p_m(t+1)-p_m(t)$. Subtracting the common background leaves the edge count modulo two plus a linear function of $t$. Its coefficient at a vertex is the parity of the number of selected incident edges.

[Switches.constant_iff and overlap](Spacetime/Switches.lean) identify the exact test. Equal parity vectors give actions differing at most by a global sign. Unequal vectors give zero signed trace overlap. A full triangle and the empty mask collide for this probe. Their target gates are distinct.

[Switches.separate](Spacetime/Switches.lean) uses an ordered orientation with every edge pointing upwards and at most one outgoing edge per vertex. For two distinct masks, the least tail where they disagree has no incoming disagreement to cancel it. This covers a forest supplied with such an orientation. Arbitrarily many edges can share a hub.

## The processor and the bound

Use orthonormal bases of reference and work indexed by the same bit strings. Prepare their normalized equal-amplitude Bell vector. An isometry acts on work and a unit vector in a $d$-dimensional complex program space. It returns work and a finite-dimensional environment. It has no access to the reference. For history $i$, $F_i$ is the squared projection of this output onto the desired signed Bell vector tensored with the entire environment. The allowed output frame is fixed. Any correlated side information available to the processor must be accounted for.

[ChoiRows.return_gram](Spacetime/ChoiRows.lean) factors the return inner products even when the programs differ. [ForestProbe.matched, good and codes](Spacetime/ForestProbe.lean) check agreement on the target space and orthogonality for distinct parities. [ProgramCost](Spacetime/ProgramCost.lean) tests amplitudes against an isometric image of the original program space. No inverse processor is needed. The same file gives a finite-mixture result assuming orthogonality for every choice of components.

Write $a(F)=\max(0,2F-1)$. For $M$ equally likely alternatives with distinct parities, [ForestProbe.cost](Spacetime/ForestProbe.lean) gives

$$
d\ge M a(\overline F)^2.
$$

[ForestProbe.star_ten](Spacetime/ForestProbe.lean) specializes the whole construction to ten freely varying binary choices on eleven sites. With $d\le2$ it proves $\overline F<0.5221$. A single binary decision copied ten times supplies only two alternatives.

## What if the histories are correlated?

Take any class label $q_i$ determined by the parity vector. For history weights $w_i\ge0$ summing to one, set $p_z=\sum_{i:q_i=z} w_i$. [ClassCost.graph and grouped](Spacetime/ClassCost.lean) give

$$
a\!\left(\sum_i w_iF_i\right)^2 \le d\sum_z p_z^2 .
$$

The proof takes a member of maximal fidelity from each occupied class. Its program, target and fidelity can differ from those of the other members. The class frequencies need not be equal. Taking parity itself as the label always works, even for cycles.

A requirement $F_i\ge f$ on **every** history permits a different test distribution. Give every occupied class the same total mass. With $K$ occupied classes, [ClassCost.floor_price](Spacetime/ClassCost.lean) gives $d\ge K a(f)^2$. This remains informative when most of the observed probability sits in one class.

Two other tests in [ProgramOverlap](Spacetime/ProgramOverlap.lean) handle incomplete separation. In the common-probe model with unit return labels $v_i$, **partial_cost** bounds $\sum_i a(F_i)^2/\sum_j |\langle v_i,v_j\rangle|$ by $d$. If only the target subspaces are known, **direct** bounds $\sum_i F_i/\sum_j g_{ij}$ by $d$, where $g_{ij}$ bounds absolute inner products for vectors of norm at most one in the corresponding two target spaces. The second test needs no probe and can give information below half fidelity. Zero target spaces can be dropped.

## What does a contact rate measure?

On a finite additive address group, let $D$ be any map. Set $q_y=D(y)-y$ and let $p_z$ be the frequency of offset $z$ under uniform origins. Let $K$ count the occupied offsets. The singleton crossover rate $c_x(t)$ at site $x$ counts recurrences of the pending partner of phase $t$ over a staggered lap, including the intervening empty contacts in the denominator. [Crossover.cross_eq and mean_eq](Spacetime/Crossover.lean) and [AccessVolume.reciprocal_law](Spacetime/AccessVolume.lean) give

$$
c_x(t)=p_{q_{x-t}}/2,\qquad 2\,\mathbb E_t[c_x(t)]=\sum_z p_z^2,\qquad
\mathbb E_t[1/c_x(t)]=2K .
$$

If the other move is a single forward cycle and there are two contacts per index step, the last expression also equals the mean first-return contact count $L$. The reciprocal of the mean crossover equals $L$ exactly for flat occupied frequencies. [OffsetVolume](Spacetime/OffsetVolume.lean) counts the gaps by summing one full lap per occupied offset. The map $D$ can have many preimages.

**The bridge requires an explicit identification.** Associate a phase mask to each origin. Whenever two offsets differ, the two parity vectors must differ. This condition can be checked on a finite table. The standalone contact law does not imply it. Under it, [ClassCost.offset, contact_price and volume_price](Spacetime/ClassCost.lean) give

$$
a(\overline F)^2 \le 2d\,\mathbb E_t[c_x(t)],\qquad
L a(f)^2\le 2d.
$$

On the fixed undirected graph with moves $y\leftrightarrow y+a$ and $y\leftrightarrow D(y)$, a radius-$r$ ball has at most $(2r+1)^{K+1}$ vertices. If it exceeds $(2r+1)^k$, then $d\ge k a(f)^2$. At each site some phase has crossover at most $1/(2k)$ for $k>0$. These volume conclusions need no cycle hypothesis. They concern static reachability. They supply no propagation speed for a chronological word.

## A reproducible separation

Take the ten-cycle, with $D$ swapping 0 and 1 and fixing all other sites. The offsets $0,+1,-1$ have frequencies $8/10,1/10,1/10$. On three work bits assign them the empty gate, the controlled phase on edge $(0,2)$, and the controlled phase on edge $(1,2)$. The three parities differ. The mean crossover is $33/100$, the mean contact count is 6, and the reciprocal of mean crossover is $100/33$.

Keep one program bit $b$ in the environment. Apply the phase $(-1)^{b t_0 t_2}$ and preserve the work word. Program 1 serves the positive offset. Program 0 serves both others. The retained program bit and the preserved work word make this signed basis map an isometry. Nine origins are exact. The last has overlap $1/2$ and fidelity $1/4$, giving $37/40$ on average. A common floor $f$ must obey $3a(f)^2\le2$, so $f\le(1+\sqrt{2/3})/2<0.90825$.

The general inequalities are Lean theorems. The explicit three-bit processor above is a finite construction checked by [cross_checks.py](cross_checks.py) with exact arithmetic. Its individual instance is outside the Lean replay. The script also examines all simple labelled graphs on up to four vertices and all maps on cycles through size five. From the repository root run

~~~sh
python3 -B Spacetime/cross_checks.py
python3 -B search.py ClassCost.volume_price --kind proof --limit 1
~~~
