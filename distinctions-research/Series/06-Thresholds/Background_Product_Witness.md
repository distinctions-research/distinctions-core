# Background for the product construction

This is the geometry portion of the previous manuscript *Local evidence and global computation*. The section numbers below belong to that manuscript. The proof used by the current §19 is the argument in the previous §§17–20.2. The current §16 supplies the same definition of the testing problem.

## 15. A local bound can overcount rivals

Let $X,Y$ be finite legal subsets of Boolean cubes and $\pi:X\to Y$ onto. Write $[x,z]$ for the legal words agreeing wherever $x,z$ agree. From $x$, a destination $z$ is minimal in a goal if no other offered word lies in $[x,z]$. A goal $G\subseteq Y$ passes if projecting the minima of $\pi^{-1}G$ gives exactly the minima of $G$ from $a=\pi(x)$.

Suppose two-element goals pass at every start. Call $z$ a lift of $v$ when $\pi(z)=v$. A lift is minimal if no other lift occurs in $[x,z]$. Put $I=[a,v]$ and $C_z=\pi([x,z])$. Then $I\subseteq C_z$. Otherwise descend inside $[x,z]$ to a minimal lift of $v$. It survives against a missing member of $I$, a contradiction.

Each $C_z$ is convex, meaning it contains every interval between its points. Apply the inclusion above to any two points of $[x,z]$, whose interval stays inside it. For a minimal lift, $C_z$ avoids

$$
U_a(v)=\{c\ne v:v\in[a,c]\}.
$$

Indeed a lift of $c$ strictly before $z$ would give an earlier lift of $v$. If some minimal lift has $C_z=I$, call $v$ attained. It then survives every goal where abstractly minimal. Coverage already removes every dominated destination.

Let $k(a,v)$ count the minimal strict convex extensions of $I$ avoiding $U_a(v)$. Each nonattaining minimal lift contains one such extension in its image. Offering $v$ and one new point from each extension detects failure. In particular $k\le1$ forces attainment under pair agreement.

### A further constraint

If $v\in[a,y]$ and $y$ is attained, take a minimal $v$ lift below an attaining $y$ lift. Its image lies inside $[a,y]$. Thus $v$ must also be attained if none of its admissible extensions fits inside that interval.

> Attainment at a more distant destination can rule out a whole collection of apparent obstructions at once.

<!-- page -->

## 16. Arbitrarily many rivals, yet pairs suffice

**Theorem.** For every $m\ge2$ there is a legal space with $\max k(a,v)\ge m$ where passing pairs at all starts guarantees every goal for every onto map.

Represent words by sets. Take $|M|=m$, $N=M\setminus\{r\}$, and fresh bits $p,q$. Put $z=\{p\}$, $d=\{p,q\}$ and

$$
Y=A\cup\{z\}\cup B,\quad A=2^M,\quad B=\{d\cup S:S\subseteq N\}.
$$

At $(\varnothing,z)$ each singleton from $M$ gives a distinct convex extension of $\{\varnothing,z\}$. Any nonempty member of $A$ forces a singleton. Any member of $B$ forces the forbidden $d$. Hence $k(\varnothing,z)=m$.

### Why every target is attained

Take any start label $a$ and a target $v$ in either cube. If $a,v$ agree on a bit freely flippable at $v$, every point of a minimal lift image agrees there too. A disagreement would put the single flip of $v$ in that image by convexity, violating avoidance. Thus extras outside $I$ lie outside $v$'s cube.

If $a$ lies in the opposite cube, an extra can only differ on a fixed bit $r$, with $v\in B$ and $r\notin a$. Every extra then lies in $A$ and forces the same rival $(v\cap N)\cup\{r\}$ on its interval to $v$.

If $a=z$, all extras are in the opposite cube and force its point with ordinary coordinates $v\cap N$ on their interval to $v$. The same argument works for $a,v$ in one cube sharing a bit of $M$, since that bit excludes $z$. Otherwise, for $a,v$ in one cube, $I$ contains its origin, $\varnothing$ or $d$. Any opposite point forces $z$ between itself and this origin. In each case a common rival contradicts pair agreement if no lift attains.

Finally take target $z$. For $a\in A$, use an attaining lift of $d$. A minimal $z$ lift below it excludes all of $B$, since any such point forces $d$ between itself and $z$. This leaves exactly $[a,z]$. From $B$ use $\varnothing$ symmetrically. From $z$ stay put.

<!-- page -->

## 17. Where the local bound is sharp

**Theorem.** Let $Y$ be a finite connected block graph with at least three vertices. For the Boolean encoding below, let $K=\max_{a\ne v}k(a,v)$. The smallest goal size sufficient to certify all goals at all starts, over arbitrary legal Boolean detailed spaces, is $K+1$.

Build the graph from cliques by attaching each new clique at a single existing vertex. This includes trees and complete graphs. Encode a vertex by one block of bits per clique. Within a clique use one unit vector per vertex. A vertex outside that clique records the unit vector of its unique entrance to the clique.

**Interval geometry.** Equivalently the incidence graph with nodes for vertices and cliques is a tree. Between two vertices take the route in this tree, keeping its vertex nodes. They form the unique shortest path in the graph. Every walk between the endpoints contains all these vertices, since inserting clique nodes turns it into a walk in the tree.

That path is precisely the Boolean interval. In any clique the entrance recorded by a path vertex is one of the two endpoint entrances. Conversely a vertex off the route leaves it through a clique node or a vertex node. In the first case it records a third entrance there. In the second it records a different entrance in the first clique off the route, where both endpoints record the same vertex. Both cases violate the Boolean interval condition.

### Counting the rivals

For a path $P=[a,v]$, count all vertices outside $P$ adjacent to a path vertex other than $v$. Each such $b$ gives a convex extension $P\cup\{b\}$ avoiding $U_a(v)$. Indeed the route to $P$ joins at a vertex or through a clique on the path. Any other added point either lies beyond $v$ or forces one of the counted neighbors on its way to $P$. This proves the count is $k(a,v)$.

<!-- figure graph -->

*Figure 3.* The triangle neighbor numbered 3 joins the path before its endpoint. The point $c$ lies beyond $v$, so any interval containing it from $a$ already passes through $v$.

Choose a maximizing path. If $v$ belongs to several cliques, extend it through a clique outside the route. No counted vertex is lost. Continue until $v$ belongs to just one clique. Then $Y\setminus\{v\}$ is convex.

<!-- page -->

## 18. Realizing the rivals simultaneously

Section 15 gives the upper bound. Here $K\ge1$ by taking a vertex with two neighbors. For $K=1$, a detailed chain of nested supports listing all labels once witnesses a pair failure. Start with a vertex and put two of its neighbors next, offering those two as the goal.

Suppose $K\ge2$. Write $b_1,\ldots,b_K$ for the counted vertices from §17. Start at a root $x$ with empty support labeled $a$. Attach $K$ copies $C_i$ of $Y$ at the root, entering each at its $a$. At $b_i$ in $C_i$ attach a second copy $B_i$ entered at its $b_i$.

Each attached copy uses the support of the attachment point plus a fresh entry bit and a fresh coordinate block encoding its vertex relative to its entrance by XOR. Between branches, the interval contains the segments to and from the attachment points. This follows directly because the blocks are disjoint. These segments project to a walk, giving coverage.

Let $c_i,d_i$ be the supports of $v$ in $C_i,B_i$. Delete every such endpoint and insert states labeled $v$ with supports

$$
Z_i=c_i\cup d_{i+1}\cup\{t_i\},\qquad i\pmod K,
$$

where $t_i$ are fresh private bits. Old pairs retain their segments since removing $v$ leaves a convex set. From an old point in a contributing branch to $Z_i$, the interval contains the same segments as to its former endpoint, with that endpoint replaced by $Z_i$. From another branch it includes the route through $x$. Pairs of new states have the same label.

Each old point in $C_i$ reaches $v$ via $Z_i$, and each in $B_i$ via $Z_{i-1}$. The shared entry bit excludes other branches, leaving exactly the original within-copy interval with the endpoint replaced. Reverse these intervals for new starts. Other labels are attained within each copy, and from $x$ via any $C_i$.

Finally $[x,Z_i]$ projects to $P\cup\{b_{i+1}\}$, the union of $P$ with the route via $b_{i+1}$. Offer $v$ with all $K$ rivals. It is abstractly minimal but every lift is eliminated. Every smaller goal passes at every start.
<!-- page -->

## 19. An exact threshold on grids

Let $Y=\{-1,0,1\}^d$, encoded by $00,01,11$ per axis. For $d\ge2$ the universal testing threshold is **$d+1$**.

Intervals are boxes. Any extra point differing on a fixed axis forces a forbidden step from the target. On a varying axis an extra can only overshoot the target, also forbidden, or extend past the start. The latter forces a unit step from the start in that direction. Thus $k\le d$. From zero to $\mathbf{1}$ each negative step gives a distinct minimal extension.

### A construction using seven bits per axis

One bit marks a word as guarded. The two unguarded words $r,t$ have empty and full supports on the other six bits $1,2,a_1,b_1,a_2,b_2$, with labels $0,1$. The guarded words for $j=1,2$ have these remaining supports, labeled $0,-1,0,1$ in order.

$$
q_j=\{j\},\quad u_j=\{j,a_j\},\quad m_j=\{1,2,a_j\},\quad v_j=m_j\cup\{b_j\}.
$$

If either endpoint is guarded, every required label has a guarded representative between them. From $r$ to $u_j$ use $q_j$. From $t$ to any guarded word indexed by $j$ use $v_j$. Between $u_j$ and any positive endpoint use $m_j$ for zero.

Every word can also attain each label while retaining an existing guard. From $q_j$ reach $1$ via $v_{3-j}$ to avoid both negative words. Stay put for the current label. For other changes keep the same index, using $m_j$ for zero. Unguarded starts use $r,t$ or $u_1$.

Take all tuples with at least one guard, plus $r^d$. Coverage survives by keeping a guard wherever either endpoint has one. Every other start attains every target coordinatewise. The root attains any target except $\mathbf{1}$ by guarding negative coordinates with $u_1$, or one zero with $q_1$ if needed.

Every lift of $\mathbf{1}$ has a guarded axis $i$, so its interval from the root contains a lift of $-e_i$. With only axis $i$ guarded, every extra is negative exactly there. The $d$ such sets are disjoint. Hence the smallest failing goal needs $d$ rivals alongside $\mathbf{1}$.

**Longer chains.** Extend any axis down to $-h$ by appending $h-1$ fresh bits. For labels $-s$, $2\le s\le h$, use $u_j$ with the first $s-1$ bits appended. All older words leave them zero. The nested prefixes supply all intermediate negatives and introduce no extras on the chosen intervals.
<!-- page -->

## 20. Products of block graphs

For a Cartesian product of connected block graphs with at least three vertices each, encode each factor as in §17 and concatenate the blocks. Write $K_i$ for its individual maximum. The exact universal threshold is

$$
1+\sum_i K_i .
$$

Every nonempty convex set is a product of convex sets. Intervals are products, so a convex set contains all coordinate mixtures of its points. A minimal strict admissible extension grows in just one factor, since otherwise one can undo the growth in another. Growing past the target in one factor is forbidden by pairing that point with target coordinates elsewhere. Thus the counts $k$ add, giving the upper bound.

### A sufficient construction for one factor

Choose $a,v,P=[a,v]$ maximizing $k$ with terminal $v$ as in §17. We will construct an alphabet with a guard bit and an unguarded root $r$ labeled $a$. Require coverage, with guarded representatives of all required labels whenever either endpoint is guarded. Each word must reach every label by an interval with no extras, keeping its guard if already guarded. Descending inside such an interval gives attainment.

For $y\ne v$ require a guarded endpoint whose interval from $r$ projects to $[a,y]$, even for $y=a$. Every guarded lift of $v$ must expose a guarded representative of a counted rival before it. For each rival $b$, require one such interval projecting to exactly $P\cup\{b\}$.

### Why this suffices

As in §19 retain all tuples with some guard, plus the root tuple. Any interval with a guarded endpoint admits simultaneous coverage by keeping a guard on that axis. Every nonroot start attains all targets. The root attains every target except the tuple of chosen terminals by guarding one differing axis.

Each guarded lift of that last tuple exposes a rival on one axis with all other labels at their starts. Conversely, choose a lift with just one guard and its single specified rival. On all other axes take attaining unguarded lifts of the terminals. Its extras have that specific rival on the chosen axis and path labels elsewhere. These sets are disjoint over all choices of axis and rival. Thus exactly $\sum_i K_i$ competing labels are needed.

<!-- page -->

## 20.1. Building the guarded alphabet

Start with §18, running the construction with two copies of the same rival if $K=1$. Give every word except the root a guard. Cross-branch routes still cover their paths without using $r$, since each branch has its own guarded entrance labeled $a$.

Call the states in the original copies $C_i,B_i$ other than their deleted endpoints ordinary. At every ordinary $x$, attach a copy $D_x$ at its label, then a copy $F_x$ at the state labeled $a$ in $D_x$. Use fresh entry bits and relative encodings as in §18. In each new copy replace its $v$ endpoint by the union of its support with $d_{i+1}$ and a fresh private bit, where $x$ belongs to branch $i$.

The argument of §18 still applies. Each replacement joins two distinct branches. From either branch the interval includes the route to the deleted endpoint, with its last point replaced. From a different branch use a route through the entrances. Within the copy the entry bit excludes the other branch, giving attainment. From $r$, a copy $C_i$ gives the required guarded endpoints for $y\ne v$. The detour via $d_{i+1}$ always includes a rival. The original single-rival intervals remain unchanged.

### One more attachment

Call all the merged endpoints $z$, including the original $Z_i$. At each $z$ attach $D_z,F_z$ by the same rule, this time retaining both copies whole. Their new lifts of $v$ already have $z$ before them from $r$. Hence their intervals expose a rival as well.

All attached copies preserve coverage since any interval connecting a new copy to an earlier point includes the segments through its attachment. A pair within one new copy uses its own interval. New starts attain all labels there. Old intervals retain their earlier projections because every added word requires a fresh entry or private bit.

This supplies the guarded part of the alphabet. It remains to add unguarded words that give a clean route from $r$ to $v$ without damaging coverage.

<!-- page -->

## 20.2. Adding the unguarded path

For each $w\in P\setminus\{a\}$ introduce an unguarded word $t_w$ labeled $w$. Turn on all bits originally reserved for the copies $C_i,B_i$, excluding the guard. In the fresh blocks of each pair $D_x,F_x$, including those attached to merged endpoints, set the local bits to the support of the unreplaced $F_x(w)$. In other words record the route to $D_x(a)$ and then to $F_x(w)$, ignoring the support inherited from $x$. For $w=v$ also switch on the private bits of all replacements of the $F_x(v)$ endpoints.

These supports are strictly nested along $P$. The $D_x$ bits are constant and the $F_x$ coordinates record the route from $a$. Thus the unguarded words alone give an exact path. No $t_w$ enters an earlier interval from $r$, since no earlier word uses the fresh entries of all the attachments. Guarded pairs exclude unguarded words automatically.

### Checking the mixed intervals

From an ordinary or merged point $x$ to $t_w$, the interval includes the guarded route via $D_x(a)$ to $F_x(w)$. The same holds starting inside $D_x$, while a point of $F_x$ can use the route there directly. Indeed the inherited coordinates can remain fixed at the starting values, and the local blocks of $t_w$ specify exactly the indicated endpoints. If the last endpoint was replaced, its extra detour bits and private bit are all present in $t_v$. These routes cover every required label.

Finally $t_w$ attains every path label by the unguarded path. For another label $y$, fix a merged endpoint $z$ and use $F_z(y)$. Both ends share its fresh entry. Among guarded words only this last, intact copy can qualify since nothing was attached to it. Any intervening unguarded word is some $t_u$. Its local $F_z$ bits encode $u$ just as in that copy. Thus every intervening label belongs to $[w,y]$. Coverage gives equality.

This verifies all the one-factor conditions in §20.

<!-- page -->

<!-- part VI   /   SYNTHESIS -->
