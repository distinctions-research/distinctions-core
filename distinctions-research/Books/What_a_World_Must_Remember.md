# The question at the door

There is a lamp by the door and a switch in each of two rooms. The lamp comes on if either switch is up. Before you leave, someone calls to ask whether the lamp is on. You look. It is. You can give an exact answer.

Then comes a second request. Before touching either switch or looking again, predict whether flipping the switch in the first room will make the lamp go out.

What did you need to know before you reached for the switch?

This book is about the difference between the two requests. We will follow it a long way. A machine that reports correctly can fail after a single action. A learner that stores the right rule can fail when the names of its inputs change. Two memories that reveal the same local states can disagree about the order in which something happened. Later, two instruments will try to tell whether different orders of advancing their clocks describe the same physical history.

It would be wonderful if the last experiment followed by deduction from the first. In fact the route crosses several places where the experiment has to change. We will stop at each crossing and say what we bought with the new assumption. One of the most valuable results is a pair of machines which agree on everything we originally thought to measure. They respond differently when we add the same energy load. Anyone who wants to derive a law of motion from the original observations has to get past that pair.

## How to read the argument

The first three chapters begin with finite sets and probabilities. Their harder examples draw on linear algebra and one result on the growth of algebraic curves. Chapters 4 and 5 make the observer part of its own experiment. Chapters 6 through 8 ask what reversible handling of information requires of a physical memory. Chapters 9 and 10 turn from the shape of one memory to communication between places. Chapters 11 through 13 ask whether the resources needed to observe a geometry could help determine its dynamics. Chapters 14 and 15 ask what one working device can tell us when we have no control over its history.

At the first reading of a calculation, try to identify the two situations that the apparatus is supposed to tell apart. If the notation gets in the way, follow that pair instead. A second reading can check the coefficients and the proof. The notes at the end of each chapter give the way back to the underlying papers and, where available, to a statement checked in Lean.

There are three different kinds of confidence here. Some arguments can be checked on the page. Some have also been checked by a proof assistant under the hypotheses in their source. Some are research arguments or calculations in particular models. A proof assistant can certify a mathematical implication without certifying that a real memory satisfies its premises. No experiment in this book establishes a new law of nature.

The companion volume, *How the Question Changed*, follows the work in a different order. It tells the story of the answers that failed and the experiments that made those failures visible.


## Three results worth the climb

**A single bit can change how long its owner exists.** At reserve twelve, the best time-homogeneous controller using the reserve as its only state lasts 443 encounters on average. A sign recording how to interpret the sensor raises that to 1,594,295. Its value disappears if the wiring changes independently each round. Chapter 4 explains the difference.

**A recording procedure can rule out a shape.** Imagine storing a choice on a disk, with two perfectly distinguishable messages. Under the reversible registration and composition rules in Chapters 6 and 7, even the faintest residual distinction on the original wire leaves only an interval or a three-dimensional ball. The disk fails. These are coordinates of one memory.

**An impossible guarantee can come very close.** Hide one site of a generic network. No one code can keep one bit perfectly readable at every time in an interval. In the very same model, 100 sites can carry 50 label bits with a worst-case error below two parts in a trillion for one read. Chapter 14 shows how changing one word in the requirement changes what is possible.

## How the questions connect

<!-- figure routes -->

A line in this map carries a question. To carry a proof across it, check what is held fixed, what may be varied and who pays for the preparation. Chapter 8 begins a new experiment with a specified quantum pair. Chapters 14 and 15 return to one bit and one returning signal.

# Before you flip the switch

Write a setting as two bits, first room first. A one means up. You know the lamp is on. That leaves three possibilities. Try the requested action on each.

<!-- figure switch -->

In setting $10$ the lamp will go out. In $01$ and $11$ it will stay on. A witness to the inadequacy of the original report is the pair $10,01$. It takes just one permitted action to make their difference visible.

Now build a device that must work from any initial setting, even a dark room. It must report the lamp at every step and keep its own record up to date through any number of flips in the first room. How many different messages would someone who inspected the switches have to leave for you? Four is an easy upper bound. But look at the second switch. When it is up, the lamp stays on forever, whatever you do in the first room. The first bit of $01$ and $11$ can safely be forgotten. When the second switch is down, the two possibilities $00$ and $10$ already have different answers. And $10$ must be kept separate from the always-on pair because of what happens after one flip.

The exact answer is **three messages**. Label them dark, precarious and safe. Flipping the first switch exchanges dark and precarious. Safe stays safe. We can throw away the original settings and operate on the messages themselves. The word *safe* has acquired a precise meaning, relative to the particular action we are allowed to take.

Now add permission to flip the other switch. Safe splits. The settings $01$ and $11$ cease to agree after the new flip. In fact any two settings can be separated. Choose the flips that would take the first setting to $00$. They cannot take the second there too, because each flip is invertible. The observer now needs four messages. Nothing about the lamp has changed.

## A test for an honest summary

Let $X$ be a set of possible situations. Let $f$ give the answer you owe and let $q$ be the message you plan to keep. A decoder $d$ has to work for every situation, so the equation to solve is

$$
f(x)=d(q(x)).
$$

There is a complete test that makes no mention of how you will build the decoder.

**Factorization criterion.** A decoder on the messages that occur exists exactly when

$$
q(x)=q(y)\quad\Longrightarrow\quad f(x)=f(y).
$$

The forward direction is substitution. For the reverse, take a message that occurs, choose any situation with that message, and return its answer. The implication says that every possible choice gives the same answer. Restricting the decoder to messages that occur even handles an empty world with no available answers.

This is an elementary fact about functions. Its value lies in the direction in which it lets us work. To refute a whole class of proposed decoders, exhibit two situations merged by the message that require different answers. Faster computers will give the same answer to the same message.

A distinction can therefore be represented by a pair of alternatives that some admitted test separates. The observer in this definition might be a person. A relay that chooses one of two continuations will do just as well.

## Give tomorrow's question a name

Let $U$ be a set of possible actions and let $T_u$ be the transition on $X$ caused by action $u$. A history $w$ is a finite word of actions, carried out from left to right. The empty word leaves the situation unchanged. Starting at $x$, collect the answers for every possible word into one function,

$$
R_x(w)=f(T_w x).
$$

Think of $R_x$ as a row in a table with a column for each future experiment. We may never write the table down. We can still ask when two rows are equal. Write $x\sim y$ for equality of rows.

**The smallest stable description.** The classes of $\sim$ give a machine that reports $f$ and updates under every action. Any deterministic summary that can do both exactly must distinguish different classes.

Here is the whole proof. The answer at the empty word makes $f$ well defined on a class. If two rows agree everywhere, they agree in particular on every word beginning with $u$. But those columns, after deleting the common first letter, are the rows for $T_ux$ and $T_uy$. Thus

$$
[x]\ \longmapsto\ [T_ux]
$$

is an unambiguous operation on classes. Conversely, a machine that starts in the same summary state and receives the same actions will visit the same sequence of summary states. If its output is correct, the rows of the original situations must agree. This proves both sufficiency and minimality.

The result is familiar from the minimization of deterministic automata. Its use here is to fix the meaning of an object for an observer. A state can be represented by the coherent answers it gives to the available interactions. If two physical implementations yield the same row, this interface supplies no reason to tell them apart. A second observer with access to servicing costs, time delays or the layout of the device may obtain a different partition.

## How to construct the classes

With finite lists of actions and settings, start by sorting the settings according to the lamp alone. Within each pile, look at the pile reached by each possible action. Split a pile whenever two of its members give different lists of destinations. Repeat.

Why does this stop at precisely the right answer for finite $X$? After the first sorting, membership in a common pile means agreement on experiments of length zero. After one refinement it means agreement through length one. By induction, the next refinement prepends every possible action to every word already accounted for. Each genuine split increases the number of nonempty piles, which is bounded by the number of situations. Once no split occurs, the current piles already supply valid updates. The minimality proof tells us that no distinguishable pair remains together.

This algorithm also returns evidence. When a split occurs, trace it back through the earlier splits and read off a word that forces different answers. The three-message solution has a one-letter certificate. Some systems wait a very long time before giving themselves away.

## A useful trap

Three possible messages require two binary digits in a single fixed-length field. Four messages also require two. Did permission to use the second switch cost anything?

It cost a distinguishable state. Whether that increases the bill depends on how we buy storage. For $n$ independent lamps with the same first-switch permission and separately addressable actions, every choice of one of three classes per lamp is attainable. Two different vectors of classes can be separated by testing the lamp on which they differ. So $3^n$ messages are necessary and sufficient. A common fixed-length field needs $\lceil n\log_2 3\rceil$ bits. When both switches may be operated, it needs $2n$. At three lamps the bills are five bits and six.

The arithmetic just used one important freedom. The same store could encode all three lamps together, and the same reader could inspect all of it. Suppose instead that each reader is only allowed to see certain messages. Two readers might need different parts of the very same distinction. Can one bit do both jobs?

## Evidence and further reading

The first six sections of *What can a distinction do?* give the finite framework. The earlier Lean project, module *Observers*, contains the factorization and stability statements under the names **factor_iff**, **future_stable** and **future_coarsest**. The switch calculation is an illustration developed here. The deterministic argument belongs to the classical tradition of equivalence by continuations, including the work of Moore, Myhill and Nerode. The model needs a new specification when answers can be noisy, a mistake has a price or only one future distribution matters.

# The last bit

Two readers, Ada and Ben, each keep a bit. Ada has $a$, Ben has $b$, and a sender who sees both bits must help Ada compute $a+b$. Throughout this chapter addition of bits means exclusive or. Ben need only report his own bit.

The sender can announce $b$. At least one public bit is necessary, since changing $b$ with $a$ fixed changes Ada's answer while leaving her private information untouched.

Now reverse the assignment in a second job. Ada has $c$ and needs $c$. Ben has $d$ and needs $c+d$. This job also costs one bit. Place the two jobs side by side. Can a sender get both done for the price of one?

Send $b+c$. Ada knows $c$ from her second job and therefore learns $b$. Ben knows $b$ from his first job and therefore learns $c$. The two easy assignments, the ones that required no help at all, supplied exactly the memories the difficult ones needed.

## Where the saving lives

The sender can always look at the entire batch. The choice is at the receiving end. In a **separate read**, an answer may use the message and the reader's private data for that job. In a **pooled read**, the reader can reach into all its jobs. We charge the length in bits of a fixed-size public message that guarantees every answer on every input. Encoding and decoding may be nonlinear.

Fix the public message. What remains is a collection of local rules. Call an input a success for that message if every local rule gives the required answer. A sender with $k$ bits has at most $2^k$ such success sets to cover the input space. They can overlap. The sender is free to choose any successful message for each input.

In our example, fix $a,d$ and let $b,c$ vary. With separate reads, the answers Ada gives on job one and Ben on job two are now fixed at any one message. Together those answers determine $b,c$. Each message covers at most one of four possibilities. A public bit buys two possibilities, so two bits are necessary. A sender allowed to see everything still needs help from the architecture of the readers.

For binary linear requests with disjoint private input sets within each job, the pooled price is at least half the separate price. Our example reaches that bound. A further theorem says that repeating any *one* task with the same assignment and positive communication cost leaves a strict gap above half, even in the limit. The size of that gap can depend on the task.

We will work out a repeated task all the way down to the last bit. Along the way we will see an unexpected constraint on the size of a reader's alphabet.

## Four readers and eight bits

Four readers keep one bit each of a column $x=(a,b,c,d)^{\mathsf T}$. In order, they want the four coordinates of $Jx$, where

$$
J=\begin{pmatrix}
1&1&1&1\\
1&1&1&0\\
1&0&1&1\\
1&1&0&1
\end{pmatrix}.
$$

Send $a+c,\ a+d,\ a+b$. Their sum is the first answer. The other readers take one broadcast bit apiece and add their own bits. Three bits suffice.

On two copies $x,y$, a better idea is to send the four-bit column $M=Jx+y$. Multiplying out the matrix over the binary field gives $J^2=J+I$, where $I$ is the identity. Consequently

$$
Jx=M+y,\qquad Jy=JM+M+x+y.
$$

Each reader can form its own coordinate of $JM$ entirely from the public message. Wherever a private column occurs on the right, the reader needs only its own coordinate. The code is legal.

**Question.** Why does it help to know the matrix identity if nobody can see the other readers' private bits?

**Answer.** Computing $JM$ brings in the unwanted term $J^2x$. The identity rewrites it as $Jx+x$. The first summand is an answer the reader already knows how to find. The second is precisely its own bit. A global identity has turned an inaccessible quantity into a local correction.

Let $B_n$ be the pooled price for $n$ copies. Pairing copies and treating a leftover copy separately gives the upper bound in the following exact formula.

$$
B_n=
\begin{cases}
2n & n\text{ even},\\
2n+1 & n\text{ odd}.
\end{cases}
$$

Why should a more ingenious code be unable to absorb the leftover copy?

## What equality forces

Stack all copies held by a single reader into one word. Now $a,b,c,d$ belong to $G=\mathbb F_2^n$. At a fixed public message let $A,B,C,D$ denote the four readers' answer functions. A successful tuple obeys

$$
\begin{aligned}
 A(a)&=a+b+c+d, & B(b)&=a+b+c,\\
 C(c)&=a+c+d,   & D(d)&=a+b+d.
\end{aligned}
$$

Knowing $a,b$ fixes $c$ from the second equation and then $d$ from the first. A message therefore covers at most $|G|^2$ of the $|G|^4$ inputs. We need at least $2n$ bits.

Suppose exactly $2n$ bits work. Then every message must fill its allowance. For a fixed message, **every** pair $a,b$ has a successful completion. We can also arrange that the all-zero tuple is successful. Choose any success, add it coordinatewise to every input, and add its four answers to the four output functions. For example, a successful input with first coordinate $a_0$ gives a translated decoder $A'(a)=A(a+a_0)+A(a_0)$, and likewise in the other coordinates. Linearity of the requests preserves the equations. The translated functions now take zero to zero.

Write $F(b)=b+B(b)$. The successful completion has

$$
 c=a+F(b),\qquad d=A(a)+B(b).
$$

Substituting into the last two reader equations gives

$$
\begin{aligned}
 C(a+F(b))&=b+A(a),\\
 D(A(a)+B(b))&=a+F(b)+A(a).
\end{aligned}
$$

Here is the benefit of filling the allowance. We are entitled to set either argument to zero while the other ranges over its entire alphabet. In the first equation, setting $b=0$ gives $C=A$. Setting $a=0$ then gives $A(F(b))=b$. The alphabet is finite, so $F=A^{-1}$.

In the second equation, $b=0$ gives $D(A(a))=a+A(a)$. As $A(a)$ ranges over all words $u$, this says $D(u)=F(u)+u=B(u)$. Finally set $a=0$. We find

$$
 B(B(b))=F(b)=b+B(b).
$$

Substitute $B(b)$ for $b$ in this identity. Three applications of $B$ return every word to itself. A fixed word would satisfy $b=b+b$, so zero is the only one. All the other words fall into cycles of length three.

There are $2^n-1$ such words. Since $2$ is congruent to $-1$ modulo three, this count is divisible by three only for even $n$. At odd lengths we must pay the extra bit. This also proves the three-bit minimum on one copy.

One small point remains. Can a joint sender improve on $3n$ with separate reads? On one bit every local Boolean function is affine. The four equations at a fixed message are therefore affine equations, and their nonempty solution set has size a power of two. The counting bound allowed four successes. Our cycle argument rules out four for even a single message on one copy. At most two remain. With separate reads the success set is a product across the copies. It covers at most $2^n$ inputs out of $2^{4n}$, giving exactly the required $3n$ lower bound.

## What a rate forgets

An engineer who records only $\lim B_n/n$ would enter the number two. A reader ordering three copies needs seven bits. In another construction, with 201 readers and a different request matrix, the exact bill is $117n+1$ for every positive $n$. There the limiting price is never on offer.

The set of lengths where a linear lower bound is attained has a simple constraint. If blocks of lengths $m$ and $n$ both attain the bound, concatenating their protocols attains it at $m+n$. In our small example these lengths are the even numbers. In the 201-reader example the set has no positive member. Reading the rate alone erases this distinction.

Two questions emerged when the same analysis was extended to mixtures and to very sparse request matrices.

## Can a curve remember the missing structure?

Take two prescribed batches $P,Q$ on 102 readers. Let $t$ be the fraction of batches of type $Q$. The limiting cost per batch in this construction is

$$
2359+1427t+D(t),\qquad D(0)=0.
$$

For some positive constants $u,v$ and all sufficiently small positive $t$, the paper proves

$$
u\,\frac{t}{\log_2(1/t)}
\ \le D(t)\le\
v\,\frac{t}{\sqrt{\log_2(1/t)}}.
$$

This is a surprisingly precise way of ruling out a simple curve. The upper bound says $D(t)/t$ tends to zero. The lower bound says $D(t)/t^{1+\epsilon}$ grows without bound for every $\epsilon>0$. No single leading power fits. By the one-variable semialgebraic growth lemma, a positive function described near zero by finitely many polynomial equalities and inequalities would have a leading power there. Even one mixture parameter escapes such a description.

The construction prescribes target entropies for the subsets of four random variables. Different communication tasks impose upper and lower tests on these targets. The excess price measures, up to constant factors, the distance from the target list to the closed cone of attainable entropy profiles. This is how a geometric difficulty in four variables becomes visible on a bill for communication.

## Does one missing bit matter in practice?

The second question asks how often an answer must fail. In an explicit task on 9,111 readers, every row and column of the request matrix contains at most three ones. Its exact price is $5467n+1$. Removing the last bit forces an error on at least a fraction $2^{-15}$ of uniformly distributed inputs, for every positive $n$. Failure here means that at least one required answer is wrong.

It would have been consistent with the exact price alone for the failing fraction to shrink to zero. The stronger result needs a stability argument. At a fixed message, a large success set in the construction would supply enough triples of words to reconstruct a common approximate addition table. The proof repairs the table and extracts a single family of operators. Every required identity must then hold for that same family, which the construction excludes. Different repairs for different equations would leave the contradiction out of reach.

The observer who measures only a rate, the one who tests exact feasibility and the one who records errors have acquired three different instruments. In the next chapter we will ask how many observations an instrument needs to expose a change.

## Evidence and further reading

*The last bit of a shared computation*, §§1–2, 5–6, 11.1 and 16, gives the pooling bounds, four-reader problem and 201-reader construction. The direct cycle proof above specializes the exact four-reader argument. The Lean theorem `Distinctions.Batch.attainable_closed` proves the concatenation implication from its stated price hypotheses.

*Composition and the entropy cone*, §§8–10 and 12.1, gives the sparse example and poses the two questions. *What interactions reveal*, §§4–6, supplies the curve and uniform error bounds. These are manuscript arguments. The arithmetic of concatenation alone would establish neither one.

# What rank misses

Suppose we can buy an experiment. We choose a mixture of jobs, and an instrument reports the best communication price for that mixture. The machinery that determines the price is hidden. How many experiments would let us quote a price for every future order?

Let us try a case where even the price formula is known. A table has 100 rows, one for each job name, and eight columns of signs. Write $u$ for a column, $U$ for the list of columns, and $p_i$ for the fraction of the order bearing name $i$. In a family built from eight groups of five readers, the price in bits per instance is

$$
 C_U(p)=20+\frac12\sum_{u\in U}\left|\sum_i p_i u_i\right|.
$$

We may use at most four names in any one experiment. Imagine having to choose our whole panel of experiments before the instrument comes back from the shop.

## The one mixture we left out

Pick four names. Fill their four rows with all eight patterns of signs whose product is positive, one per column. Fill the other 96 rows with positive signs. Make a second table by using the eight patterns of negative product instead.

An experiment that misses even one of the four special names gives the same price on both tables. To see why, retain any three of the special rows. Every triple of signs occurs exactly once, since the required product determines the missing sign. Projecting down to fewer rows preserves the agreement.

**Question.** Can a single price expose the difference?

**Answer.** Weight the four special names equally. In the positive table the all-positive and all-negative columns each contribute one inside the sum. The other six columns are balanced and contribute zero. The price is 21. In the negative table every column splits three to one, so each contributes one half. The price is 22.

Any four names could have been special. A fixed panel must therefore cover every set of four. Since each experiment can cover at most one, we need at least

$$
\binom{100}{4}=3{,}921{,}225
$$

experiments, even with exact readings.

Allow the next experiment to depend on the previous results and **792 experiments suffice**. The reconstruction uses one name as a reference. Reversing every sign in a column preserves the price, so we may take the reference row to be positive. As we add rows, the columns split into classes according to the patterns we have recovered. There are at most eight occupied classes. For each class we need the difference between the counts taking the two possible signs in the new row. We already know their sum.

The technical step is to pick a basis of sign products on the occupied classes. The paper shows how to choose at most eight such products, each involving at most three old rows, and recover their correlations with the new row by price tests of order at most four. Inverting the basis gives the desired differences. That costs at most eight tests for each of the remaining 99 names. Why three old rows? Order the sign products by degree and then lexicographically. Keep each that adds an independent column on the classes. Every subset of the factors of a kept product must have been kept. Otherwise multiply its earlier dependence by the missing factors and cancel squares to obtain an earlier dependence for the whole product. A kept product of degree $h$ therefore needs at least $2^h$ basis members. Eight leaves room for $h=3$. The basis depends on the classes actually present, information a designer choosing a fixed panel lacks.

Here is how to make the price test. Give the new row and the chosen factors equal weights. If their number is odd, include the positive reference row with the same weight. For two signs $|a+b|=1+ab$. For four signs $s_1,\ldots,s_4$, counting the minus signs gives

$$
2\left|\sum_i s_i\right|=3+\sum_{i<j}s_i s_j-s_1 s_2 s_3 s_4.
$$

Sum over columns and undo the known price scaling. All terms involving only old rows are known. By the time we need a four-sign test, every required lower-degree product involving the new row has already been measured, since the basis contains the subsets. The last term gives the missing correlation.

It is tempting to take this as a general recommendation to build adaptive instruments. A change in the question can take away the whole advantage.

## An audit with one passing path

A learner keeps an old table of distinct binary response profiles. Label each site by its old profile $x$. The profiles may have been shuffled among the sites by an unknown permutation $\pi$. A probe at $x$ asks a Boolean question $f$ about the current profile $\pi(x)$. We want to detect every change without error. We do not need to reconstruct the shuffle.

Follow an adaptive audit on the day nothing changed. We know the answer to every question it asks on this path. Save that list of questions and their sites. If a permutation passes the entire list, the adaptive procedure itself would have followed exactly the same path and accepted it. A correct procedure must therefore have left us a fixed list sufficient to certify the old table.

This is why adaptation cannot improve the worst-case price here. We were able to choose one distinguished transcript in advance. In the mixture problem we needed the ability to quote prices for whichever table happened to be inside the instrument.

To read the saved list, draw an arrow $x\to y$ whenever $x\ne y$ and profile $y$ would pass all tests made at site $x$. A directed cycle is a shuffle that escapes detection. Move each profile on the cycle to the site whose arrow points to it. All the answers stay the same. Conversely every undetected nonidentity permutation contains a cycle of this kind.

A finite directed graph with no cycle has a vertex with no outgoing arrow. Otherwise we could follow arrows forever and eventually revisit a vertex. At such a site the tests isolate its profile from every other possibility. Remove that site and repeat.

This gives a recipe for an optimal audit. For a remaining set $T$, let $c(x,T)$ be the fewest allowed probes at $x$ that separate $x$ from all other members of $T$. Use infinite cost if no allowed probes separate the site. Write $C(T)$ for the minimum worst-case total. Then

$$
 C(\varnothing)=0,\qquad
 C(T)=\min_{x\in T}\bigl(c(x,T)+C(T\setminus\{x\})\bigr)
$$

for nonempty $T$. The argument about cycles proves the lower bound. Performing the isolations in order proves the upper bound. The last site comes free because its profile is the only one left.

## Four corners

Take the profiles $00,01,10,11$. Allow one parity per probe, meaning a sum of any selection of the two bits, with the option to flip the answer. Every nonconstant parity splits the square into two pairs. No single parity can isolate the first site.

Check both bits at $11$. Once that site has passed, the first bit alone isolates $10$ among the remaining three. The second bit then isolates $01$. This costs four probes. The first site had to cost at least two and the next two at least one apiece, so four is optimal.

Now allow the product of the two bits as one reading. It isolates $11$ immediately, and the price falls to three. The four profiles and the shuffles we want to detect are unchanged. We have moved one operation inside the instrument.

## Counting independent questions

With more bits, how close can linear algebra get us to the price? On a set $S$ of $n$ profiles, write $h(j)$ for the dimension over the binary field of the functions obtainable by evaluating polynomials of degree at most $j$ on $S$. The sequence $h(0),h(1),\ldots$ is the rank profile.

Suppose a parity audit spends $r_x$ probes at site $x$. Multiply together the tests for agreement with its old answers,

$$
 P_x(y)=\prod_{f\text{ asked at }x}(1+f(y)+f(x)).
$$

A factor is one when the answer agrees and zero when it differs. Thus $P_x$ has degree at most $r_x$, is one at $x$, and vanishes on every later site in the elimination order. Write the values of these polynomials in a square array with rows and columns in that order. We have ones on the diagonal and zeros above it. The rows are independent.

At most $h(j)$ sites can therefore cost at most $j$ probes. Count one unit for every site costing more than zero, one more for every site costing more than one, and so on. The result is the rank lower bound

$$
 \sum_{x\in S} r_x\ \ge\ \sum_{j\ge 0}(n-h(j)).
$$

For our square the ranks are $1,3,4,4,\ldots$ and the bound gives $3+1=4$. What could the dimension count have missed? Each polynomial we used had to factor into tests that could all pass at the same site. A dimension count forgets the factorization.

## The first extra probe

Consider two tables of 37 eight-bit words. They have identical ranks $1,9,37,37,\ldots$. The parity lower bound gives $36+28=64$ for each.

The first table contains the zero word, the eight words with one bit set and the 28 words with two bits set. Check each old one at its own site. If all tests pass, every old one is still present. A permutation preserves the total number of ones, leaving no room for a new one anywhere. This audit costs exactly $8+2\cdot28=64$.

In the second table, every pair of independent parity probes has each of its four possible outcomes represented at least twice. The reference table and a complete finite check are supplied with the proof. No two probes can isolate the first site. This adds at least one to the bound, since at least one site now costs more than two.

We can see the first move of the matching audit by writing the profiles as integers. At site 79 test the two lowest bits. The profiles passing both are

$$
15,\ 67,\ 79,\ 83,\ 131,\ 139,\ 147,\ 207,\ 215.
$$

Now take the parity of the positions with weights $1,4,64,128$. Only 79 gives one. The rest of the verified order uses two tests at each of 27 sites and one at each of eight. The last needs none. The price is $3+54+8=65$.

Allow any quadratic polynomial as one probe. Both tables have full rank at degree two, so every function on either table is available, including each singleton indicator. Both prices fall to 36. Two untested sites could always be exchanged, so this is best possible.

## The price of building the question

Suppose the instrument can install shared products of pairs of affine functions. Affine operations and routing are free. How many such products buy the 36-reading optimum on our two tables?

With $b$ installed products, the space of output functions has dimension at most $9+b$. At 36 readings we have one probe at each site except the last. The 37 independent agreement indicators, including the constant one for the last site, must all belong to this space. We need $b\ge28$. Installing all 28 products of distinct coordinate pairs suffices. This calculation separates a purchase made once from a charge paid at every reading.

An observer that can build a new test has a choice. It can gather more evidence through the questions it already knows how to ask, or spend resources changing what one answer can mean. So far we have given the observer its old table for free. A learner must also decide how to acquire that table and when it is worth keeping.

## Evidence and further reading

*How many experiments are enough?*, §§1–3, develops the sign-table construction and reconstruction algorithm. *What rank misses about an audit*, §§1–2 and 5, gives the elimination argument, explicit tables and shared-product bound. Its §4 extends the separation to an unbounded ratio on larger tables, a manuscript result.

In the Lean namespace `Distinctions.Fifty`, see `Adaptive.budget_iff_order`, `Adaptive.recurrence`, `adaptive_prices` and `expected_prices`. The last theorem preserves the two pairs of prices for zero-error randomized audits charged worst-case expected cost. Allowing a positive probability of error changes the problem.

# The bit that keeps a reader alive

A reader in a communication problem can wait until the message arrives. Imagine charging rent for the wait. The reader has a small reserve. Each correct answer puts one unit back. Each incorrect answer consumes one. At zero the reader ceases to exist.

There is an excellent sensor. Unfortunately the person who wired it may have crossed two leads. The reader has to use the sensor to find enough energy to keep using the sensor. Which distinction should it spend a bit on?

At a reserve of twelve, the best time-homogeneous controller with only the reserve as memory lasts 443 encounters on average. A controller that remembers one additional sign lasts 1,594,295. We will derive the second number and explain the restriction behind the first.

## What a learned answer needs to bring with it

It is worth making a detour through an experiment where survival was never in doubt. A learner trained on a sequence of Boolean rules was allowed to search a larger set of templates. Some sequences gave the learner an earlier lesson, $Y$, in which a third input was added by exclusive or. The target added a fourth. Could the learner benefit from doing its extra work before it knew the final question?

In the $Y$-only comparison, the experimenter supplied the lesson boundary, and the study reused 96 seeds with two families per seed. With the extra search limited to 1,000 templates per eligible step, the learner reached 94.50 percent target accuracy when it could spend that allowance only before the target. Give it the same allowance only during the target and it reached 58.46 percent. The second learner actually tried more than three times as many extra templates. Increasing its allowance to 30,000 brought it to 94.00 percent.

One might explain the early advantage by saying that a difficult earlier lesson changes how the learner thinks. That explanation is too permissive. In a separate intervention, switch off the extra target search. Move just the arrays of stored rules from one learner to another. Leave the receiving learner's current rule, recent observations and prediction history in place. The narrow-search recipient with the wider archive reached 94.51 percent. Relabel the input addresses on the larger stored rules and the figure fell to 50.44 percent.

These are measurements on a particular generator. They suggest a useful diagnostic. A rule can be intact, available and utterly useless because its third input no longer refers to what it used to. Before paying to learn a new rule, test the interpretation of the old one.

A later experiment tried exactly this in workshops where six output positions could be rotated. Each learner inherited a frozen family of hypotheses. One arm had to use the old coordinates. A second inferred compatible coordinates from paid observations. A third was handed the rotation. In target workshops two through eight, their mean probes per fault were about 872, 455 and 353. Alignment recovered much of the gap. When the true directions of variation changed, the advantage of those old directions disappeared. Worse, a unique explanation could be wrong. Thirteen such errors came from lineages that had missed a direction in training.

The unit of useful memory here is a relationship between stored structure and a present measurement. We can study that relationship exactly in the case of the crossed leads.

## A machine that learns from its own consumption

There are two ports, labelled $+1$ and $-1$. On encounter $t$, the good port $X_t$ is a fresh fair sign. A hidden polarity $C_t$ determines the sensor report

$$
Y_t=C_t X_t.
$$

The polarity is initially fair and stays the same at the next encounter with probability $3/4$, using a fresh independent draw at each step. The raw report is a fair sign under either polarity. A long list of raw reports by itself says nothing about the wiring.

The controller picks a correction $A_t$ equal to $+1$ or $-1$ and uses port $A_t Y_t$. Write $R_t=+1$ for a gain and $-1$ for a loss. The reserve, starting full at $B$, moves by $R_t$ and is capped above at $B$. At the cap a gain leaves it unchanged. So the outcome is always legible, even though the controller has no separate lamp that says “correct.”

Now use the fact that the estimate and the world take values in the same two-element group. Each sign is its own multiplicative inverse.

$$
R_t=X_t A_t Y_t=A_t C_t,\qquad C_t=A_t R_t.
$$

The result of acting tells us the polarity that was present. The controller knows which correction it chose. A controller with one writable sign $M_t$ can therefore set

$$
A_t=M_t,\qquad M_{t+1}=M_t R_t.
$$

Keep the switch after a gain. Flip it after a loss. After one encounter it holds the previous wiring exactly. What looked like feedback about food is also a measurement of the instrument that located the food.

## Why an unlimited notebook cannot help

Suppose we gave another controller the entire past, including a perfect report of yesterday's polarity. At the next decision, even this controller faces the fresh chance $1/4$ of a flip. The current raw signal cannot help because the good port is independently fair. The chance of a gain is at most $3/4$ after every history. The one-bit controller achieves this bound at every surviving step after the first. On the first step everyone gets probability $1/2$.

Use the same uniform draw to decide the gain in two simulated machines, each compared against its own conditional success probability. Whenever the competitor gains, the tracking machine gains as well. The capped update preserves the order of reserves. This gives an optimality statement for every survival deadline at once.

It is a surprising kind of permanence. The device forgets practically everything that has happened to it. It cannot be beaten by one that remembers every encounter.

## The size of the effect

Let $T_i$ be the mean number of encounters remaining from reserve $i$ once the wiring tracker is operating. Let $p=3/4$, $q=1/4$. Conditioning on the next encounter gives

$$
T_0=0,\qquad T_i=1+pT_{i+1}+qT_{i-1}\quad (0<i<B).
$$

At capacity the gain returns to the same position, so $T_B=1+pT_B+qT_{B-1}$. Subtract successive values by setting $d_i=T_i-T_{i-1}$. We obtain

$$
d_B=4,\qquad d_i=4+3d_{i+1}.
$$

The solution is $d_i=2(3^{B-i+1}-1)$. Sum from the bottom to the top and allow for the first, uncalibrated encounter. Its cost in expected lifetime is one encounter, since changing the first gain probability by $1/4$ changes the continuation value by $d_B/4$. The mean from birth is therefore

$$
3(3^B-1)-2B-1.
$$

At $B=12$ this gives 1,594,295 encounters. Every block of twelve still has a positive probability of being fatal. The probability of living forever is zero.

<!-- figure reserve -->

A fair comparison takes some care. The reserve itself can record history. Restricting the competitor to a time-homogeneous rule with one live response state per reserve level still leaves it room to alternate its correction with the parity of that level. The harder optimization in *The Bit That Keeps the Sensor Alive* gives $3B^2+B-1$ for this class, or 443 encounters at capacity twelve. Even raising the reserve-only capacity to 24 to match the number of live controller states gives 1,751. Matching state counts leaves open the real costs of building a tank or a switch.

## What could overturn this conclusion?

**Try a change.** Suppose the polarity at every encounter is independently fair. Would exact knowledge of the previous one still help?

No. The best chance of a gain is now one half on every encounter. Solving the same difference equations gives $d_B=2$ and $d_i=2+d_{i+1}$. Both machines have mean lifetime $B(B+1)$. The switch still records the wiring exactly. It has lost its predictive use.

There is a converse danger. If the probability of a polarity change depends on whether the machine gained or lost, the hardware itself can retain a trace. Exponential lifetime can then occur without the additional switch. A long lifetime alone does not locate the memory.

<!-- turn -->

## How much information did the switch buy?

For this information comparison, initialize $M_1$ with a fair toss independent of the world, and average over the toss. Reverse that sign and every polarity in a history. Every gain, loss and reserve level stays the same, so conditioning on reaching the next encounter still leaves its polarity fair. The fresh good port is independent of everything earlier. The stored sign and the current report are each individually independent of that port.

Why specify the first toss? At capacity one, fix $M_1=+1$. Reaching the second encounter now reveals $C_1=+1$. The next report alone predicts the good port with probability $3/4$. The average lifetime calculation is unchanged, but the information attributed to the pair of signs would be misleading.

With the fair initialization the current report is fair even given the stored sign. The product of the report and the stored sign agrees with the good port with probability $3/4$. On a surviving encounter after calibration, give the controller the pair and the remaining uncertainty about the port is that of a binary error with probability $1/4$.

In bits, the information gain from a uniform prior is

$$
1-h_2(1/4)=1+\tfrac14\log_2(1/4)+\tfrac34\log_2(3/4)\simeq0.189.
$$

Here $h_2$ is binary entropy. The hardware added one bit. The usable predictive information at one encounter is a fraction of a bit. The expected lifetime rose by a factor of more than three thousand. These numbers measure different things. A modest persistent advantage is applied at every step of a walk toward or away from an absorbing boundary. Repeated exposure to that boundary is what turns the advantage into a large change in lifetime.

The two signs will also prepare us for the next experiment. Looking at either component alone can miss every bit of evidence their relationship supplies.

## Evidence and further reading

*When does search pay off?*, §§1–2, reports the timing and archive interventions. *Memory after change*, pp. 7–8, gives the workshop replay and controls. The numerical comparisons are empirical. *The Bit That Keeps the Sensor Alive*, §§2–5, specifies the allowed policies and proves the reserve-only optimum. The recurrence above is a direct calculation for the tracking policy. *How a System Forms* asks what relational information must survive when the individual parts maintaining one another are replaced.

# Where a forgotten bit goes

Take a bit $x$ and put a blank bit beside it. Exchange the two. An observer watching the first position sees a perfect reset to zero. Exchange them again. The original value returns.

A colleague runs what looks like the same experiment. After each exchange, she removes the second bit and brings in a fresh blank. Her first observation is identical to yours. Her second one can never recover $x$.

These two experiments agree on the entire one-step input-output table. Repeat the experiment and they obey different laws. There is a question to ask before multiplying a transition matrix by itself. What else must be put back the way it was?

## The exact size of an omission

Let $i$ prepare a full state from a visible one, and let $\pi$ read the visible part back, with $\pi i=I$. For the moment these are linear maps, as they are for probability vectors with a fixed preparation of the missing variables. Let $U$ be one step of the full dynamics. A visible step starting with the prescribed preparation is $K=\pi U i$.

Running twice without intervening gives $\pi U^2i$. Preparing anew gives $K^2$. Subtraction places the entire difference in one term,

$$
\pi U^2i-K^2=\pi U(I-i\pi)U i.
$$

Read from right to left. After the first move, $i\pi$ would rebuild the full state from its visible part. The difference from that rebuilt state is what a fresh preparation removes. For the omission to matter, the second move must bring some of that difference back into view.

In the swap example, use column vectors of two mean bit values, with $i(x)=(x,0)$. Then $K=0$ and $\pi U^2i=I$. The whole original mean returns. If a hidden signal can come back only after a long detour, the two-step test can miss it. Chapter 1 suggests the remedy. Check every allowed return experiment.

This calculation is also a way to count missing state. Span the hidden differences reachable from the past. Map each to the list of responses it produces in the permitted future tests. Directions in the kernel of that map are invisible to the entire experiment. Rank counts the independent linear response directions left after quotienting them out. Counting bits or charging for a physical device that realizes those directions is a further problem.

## Two fair bits can tell very different stories

Consider four outcomes, in the order $00,01,10,11$. An apparatus may have been prepared by either of two protocols,

$$
P=\tfrac18(3,1,1,3),\qquad Q=\tfrac18(1,3,3,1).
$$

Either position alone is a fair bit in both protocols. A child who asks whether the two bits agree gets more information than either reader with a perfect view of just one bit.

How much more? Use natural logarithms here. For finite distributions the relative entropy is the expected log likelihood ratio under $P$,

$$
D(P\|Q)=\sum_{x:P(x)>0}P(x)\log\frac{P(x)}{Q(x)}.
$$

Assume $Q$ is positive wherever $P$ is. Agreement has probability $3/4$ under $P$ and $1/4$ under $Q$. The likelihood ratio is 3 throughout the agreement class and $1/3$ throughout the other. Therefore

$$
D(P\|Q)=\tfrac34\log 3+\tfrac14\log(1/3)=\tfrac12\log 3.
$$

The agreement bit carries exactly the same log likelihood ratio as the full pair on every trial. It discards which of two equal bits occurred, or which bit was larger. For this particular discrimination task the discarded distinctions have zero value.

## What an honest report loses

Write $Y=f(X)$ for an arbitrary finite report. The joint likelihood ratio factors into a ratio for the report and one for the conditional law inside its class. Taking a logarithm and averaging gives

$$
\begin{aligned}
D(P\|Q)={}&D(P_Y\|Q_Y)\\
 &+\sum_{y:P_Y(y)>0} P_Y(y)\,
 D(P_{X\mid y}\|Q_{X\mid y}).
\end{aligned}
$$

Every summand on the second line is nonnegative. For example, apply $-\log z\geq 1-z$ to the conditional likelihood ratio in the opposite direction and sum. Equality requires the two conditional distributions to agree on every class seen under $P$. In the two-bit example, conditional on agreement the pair is uniform on $00,11$ in either preparation. Conditional on disagreement it is uniform on $01,10$. The second line vanishes.

There is a physical operation for which the same term has a second meaning. Read the report. Keep its distribution $P_Y$. Inside each class, resample using the reference conditional $Q_{X\mid y}$. The resulting distribution $\widehat P$ has divergence $D(P_Y\|Q_Y)$ from $Q$. The whole second line is the decrease under this replacement. Merely writing the report in a notebook need not implement any such replacement.

**Try another report.** Keep the first bit instead of agreement. What does the replacement produce? The first bit already has the reference distribution. Filling out the second bit using the reference conditional gives $Q$ itself. The full $\tfrac12\log 3$ is lost from the device. A record of the previous second bit stored elsewhere could alter a larger observer's answer.

## Which way is time pointing?

A film of a falling object can suggest which end is the beginning. A film of a stationary random process can also carry such evidence. The issue is the probability of the entire ordered word under an experiment and its reverse.

Take a walker on a ring of three sites, initially uniform. At each tick it moves clockwise with probability $p$ and counterclockwise with probability $1-p$, where both are positive. Every single frame is uniform. On a film with $n_+$ clockwise and $n_-$ counterclockwise moves, the log ratio of the probability of that film to its reversal is

$$
(n_+-n_-)\log\frac{p}{1-p}.
$$

The mean per tick is $(2p-1)\log(p/(1-p))$. A single still tells you nothing. A signed count preserves all the evidence in the path for this comparison. Now give the walker a hidden fair orientation, chosen once for the whole run, and reverse the bias for one of its two values. The mixture of films is exactly reversal invariant, because reversing any film simply interchanges its two probabilities in the mixture. Each long film can look strongly directed. Which direction indicates the future is now unidentifiable without the missing orientation.

That example distinguishes an arrow in a conditional law from a claim about the preparation of the world. The swap distinguishes a closed evolution from a fresh supply of blanks. Both require us to specify which correlations are present at the beginning of the next comparison. A derivation that replaces the environment between contacts has spent a resource, even if its state was called “ordinary.”

## What kind of memory can give up a record?

There are now two routes into the physics. One asks for an interaction that can move a whole local distinction away by reversible contact with independently prepared surroundings. The other asks for an interaction that can register a distinction on another memory. These operations can come apart. A classical control bit can be copied into blank targets by repeated reversible controlled flips while remaining perfectly intact on the control wire.

*The Physics of Forgetting* studies the first route with a common center for fair mixtures, a continuously accessible reversible contact, fresh environments, finite-dimensional convex composition and sufficient separate tests. Its reconstruction argument asks for relaxation of every input to the same local state. The hypothesis is stronger than the disappearance of a particular signal from one readout. It also charges the experiment with supplying fresh surroundings.

We follow the second route in detail because the assumptions and the geometry can be examined together in the formal development. A memory must be prepared, tested and made to register an answer on another system. Its possible states can be mixed. Each test gives an ordinary probability which averages under mixing. With those premises in view, try to draw the set of states of a device that can reliably distinguish exactly two messages.

## Evidence and further reading

The finite chain rule and its equality case are checked in *Forgetting*, modules **Replacement**, **Conditional** and **Controls** of the shared Lean project. See **Swap** for the returning bit and **Records.Response** for the linear response map. *The Laws of Forgetting* distinguishes hidden evolution, reset and uncertain time. *Where the Arrow Begins* studies the resource supplied by ready states. *The Physics of Forgetting* develops the alternative relaxation argument. Its full reconstruction is a manuscript claim here. The three-site film is an elementary illustration of the likelihood calculation.

# Why a memory becomes round

Suppose a memory has room for two perfectly distinguishable messages. Draw it.

An interval would do. Its endpoints could stand for zero and one, with every point between them a lottery over the two. But a disk would do as well. For every diameter, a different binary test could distinguish its ends. A disk would let us ask many more questions of the memory while keeping its capacity at two.

Even a square deserves a hearing. Let its preparations be $(a,b)$ with both coordinates between $-1$ and $1$. The readings $(1+a)/2$ and $(1+b)/2$ are legitimate probabilities. No affine three-outcome test can assign three different certain answers to three corners. The sums of the answer vectors at opposite corners must agree, since both diagonals have the same midpoint. Three distinct certain answers would force a negative probability at the fourth corner. And if a test perfectly separates three mixtures, it separates a choice of three corners from their supports.

For the disk, any nonconstant affine probability with minimum zero can vanish at only one point. A decoder with three certain answers would need one such probability to vanish at the other two points. This rules it out.

<!-- figure shape -->

All three pictures survive a count of messages. To choose among them, we have to say what a memory must *do*.

**A route through the next two chapters.** First watch what goes wrong with a flat edge. Then look for the probability law on the round boundary. Chapter 7 begins with a swap that erases the trace on the first wire. Asking for that trace to survive is what lets us distinguish dimensions. You can follow those experiments on a first pass and return to the analytic and group arguments afterward.

## Reading a state into another memory

A reader couples the memory to a second copy prepared in a fixed pure blank $b$. A reversible gate $C$ acts on the pair. On two calibrated inputs $x$ and $y$, the second wire ends in one of two pure pointer states $r$ and $s$. A binary test distinguishes them with certainty. The first wire can change. We will ask what it retains in the next chapter.

Here are the rules that give this experiment its mathematical strength.

* Preparations form a compact convex set $K$ spanning a finite-dimensional real vector space $V$. A linear functional $u$ measures total probability. Normalized states obey $u(x)=1$. A positive unnormalized state is a nonnegative multiple of a preparation. The number of independent directions of change is $d=\dim\ker u$.
* The pair has its own compact convex state space. Independent products $a\otimes b$ are bilinear in the two inputs and span the joint space. Marginals are linear. Tests on the first wire split the second marginal into positive parts, and the family of those conditional outputs distinguishes joint states. These assumptions specify how much of a pair can be known locally.
* Reading the pointer can retain the first wire, with the probability of the selected outcome included in the retained state. The retaining map is linear and both outcome branches are positive. On a product it simply multiplies the first state by the probability read on the second.
* Two messages can be distinguished perfectly. Three cannot, even with the sequential decoding procedure below. Every boundary preparation can be registered as the selected answer of some reader with an opposite partner.
* The reversible pair gates form a group closed in the forward and inverse matrices. The first wire can interact with a fresh partner in any chosen preparation, using a permitted gate and then discarding the partner, while preserving a second wire. This must work even when the original wires are correlated. There are at most countably many templates for the blank, selected pointer and retaining map. Even one fixed device with two readout orientations can serve this purpose. A technician may choose a different gate and opposite partner for each advertised calibration point. The choice is made before the unknown trial. That same gate must work on both alternatives and their mixtures.

A state $m$ is **full** if every preparation $v$ occurs with positive weight in some decomposition of $m$. The weight can depend on $v$. Geometrically, this is the relative interior. From an interior point the segment from $v$ through $m$ can be continued a little past $m$. At a boundary point a supporting plane blocks some such continuation.

The registration rule therefore covers every non-full preparation, including the middle of a flat edge if one exists. Requiring readers only at extreme points would skip exactly the case that tests the square.

## The third message hidden in an edge

Take two inputs $a$ and $b'$ distinguished by an available binary test. Suppose that a genuine mixture of them lies on the boundary. Run the reader for this mixture. The resulting pointer is pure, meaning it admits no decomposition into two different preparations with positive weights. By linearity both constituents must have produced that very same pointer $r$.

How can a second experiment tell them apart after this disturbance? A pure right marginal forces a product. Indeed, each test on the left splits the pure right state into multiples of itself. These are precisely the conditional outputs of the product of the marginals. The assumed ability of conditional outputs to distinguish joint states gives equality.

Keep the first wire on the selected outcome, put back the known pointer $r$, and run the reader backwards. The original binary test now separates $a$ from $b'$. The opposite pointer already identifies the reader's other partner. This is a perfect three-message decoder.

Consequently **every genuine mixture of perfectly distinguishable inputs is full**. On the square the two upper corners are distinguished by the horizontal coordinate. Their midpoint lies on the upper edge. A reader for that midpoint would perform the forbidden feat.

There is more in this argument than the exclusion of flat edges. For a calibrated reader choose a pure input giving pointer $r$. Such an input exists because the inputs giving that pure pointer form a nonempty compact face. Maximizing any strictly convex quadratic on the face gives an extreme point. Its product with a pure blank is pure, reversibility preserves purity, and the certain pointer factors out. The remaining state $a_1$ is therefore pure as well.

Mix this input equally with an opposite input. The mixture is full and the selected output is $a_1/2$. Every preparation can contribute to this mixture. Positivity forces its selected output onto the same ray, since otherwise the ray of a pure state would split. Thus the selected output on *any* input $v$ is $e(v)a_1$, where $e$ is the selected probability. Undoing the gate with the known pointer gives a restored filter

$$
M(C)v=e(v)x, \qquad e(x)=u(x)=1.
$$

Every input giving $r$ is restored exactly. The formula makes that input unique, so the original selected input $x$ was pure. Every boundary point is now pure. This still leaves many smoothly curved bodies in contention.

## A smooth answer from irregular choices

Imagine a technician who supplies a working gate for each requested boundary state. The technician may switch designs discontinuously. Differentiating the technician's choices would quietly impose an extra law on the apparatus.

Instead, hold a template fixed and vary the gate $W$ near a successful calibration $C$. Let $B_b$ attach the blank, $J$ retain the selected branch and reattach its known pointer, and $D$ discard the second wire. Then

$$
M(W)=D W^{-1} J W B_b .
$$

Treat the forward and backward matrices as independent variables in an ambient space. The expression is polynomial there. We can use ordinary calculus even if the permitted gates form a complicated subset.

Seek a normalized eigenvector of the filter near $x$. Consider the residual

$$
F(M,v)=u(Mv)v-Mv.
$$

At the calibrated filter $M_0=x e$ the derivative with respect to $v$ in direction $h$ is

$$
D_v F(M_0,x)h=e(h)x+h-e(h)x=h .
$$

An entire linear system has reduced to the identity. The analytic implicit function theorem gives a locally unique analytic solution $v=\xi(M)$ near $x$. The scalar $u(M\xi)$ stays near one, so applying $u$ to the equation forces $u(\xi)=1$. At any nearby calibrated filter, the only possible normalized eigenvector with nonzero eigenvalue is its own selected answer. This pins down even an answer chosen by a discontinuous technician. Off calibration the analytic solution can leave the state space.

For the global argument a second formula is convenient. Fix a full state $m$ and run the same filter twice. Divide by the remaining probability,

$$
s(M)=\frac{M^2m}{u(M^2m)}.
$$

At calibration the denominator is $e(m)>0$. Along a two-sided differentiable curve of permitted gates let $L$ denote the derivative of the filter there. Differentiating the numerator gives

$$
e(m)Lx+e(Lm)x.
$$

The selected probability on $x$ has a maximum of one at calibration, so $u(Lx)=0$. Normalization cancels the second term and leaves exactly $Lx$. The two-pass formula and the analytic eigenvector have the same velocity at calibration. They can differ elsewhere.

## Which velocities can a device make?

Here a channel is an allowed linear evolution taking normalized states to normalized states. The normalized formula involves selection and division. We need a channel that acts on all inputs without waiting for a favorable outcome.

Run $C$ with the blank. Set aside the second output. Couple the first output to a fresh pointer $r$, apply $C^{-1}$ followed by $W$, and discard the fresh wire. Bring back the original second output, apply $W^{-1}$ to the pair, and keep the first wire. At $W=C$ everything cancels. The resulting local channel is the identity on every input.

At $x$, the pointer is certain. The complementary retained branch vanishes there. A differentiable two-sided curve of positive outputs through zero has zero derivative, since either sign of its derivative would have to lie in the positive cone. This lets the circuit's first variation at $x$ agree with the variation of the selected filter. The product span extends the wiring calculation from products to correlated states. We have made the velocity $Lx$ with a channel through the identity.

## From one calibration to the entire boundary

We now have a small piece of information at each point. To see how it spreads, take an analytic scalar $f$ on $V$ whose derivative annihilates every velocity just constructed. Could $f$ have a different value at each of two boundary states?

For a fixed template, compose $f$ with the two-pass formula. At every successful calibration its derivative vanishes along **all** differentiable curves of allowed gates through that point. The nearby gates on a curve need not themselves be successful calibrations.

Two facts explain why this matters. First, the allowed forward and inverse matrix pairs form a compact group in matrix coordinates. Preservation of a compact spanning body bounds both matrices. The group can be described by common analytic equations. One way to get the equations is to separate compact orbits by polynomials averaged over the group. A polynomial concentrated near one orbit gives different averages on two disjoint orbits.

Second, an analytic scalar has at most countably many such critical values on a set cut out by simultaneous analytic equations. Here is the idea of the dimension argument. Where a constraint first has a nonzero derivative of order $k$, a suitable derivative of order $k-1$ vanishes on the corresponding stratum and has nonzero gradient there. It gives a regular local chart of smaller dimension. Pull back the remaining constraints and continue. Countably many charts suffice in finite dimension. Where all derivatives of all constraints vanish, analyticity makes the equations vanish throughout a common small ball, and we have an unconstrained critical point. If the scalar has a first nonzero derivative of order greater than one, use a lower derivative to make the same descent. If every positive-order derivative vanishes, the scalar is locally constant. A countable base again suffices.

There are only countably many templates. Their successful answers cover the boundary, so $f$ takes at most countably many boundary values. For $d\ge 2$ the boundary is connected, as one sees by following rays from a full state. A continuous real function taking two different values there would also take every value between them. Hence **$f$ is constant on the boundary**.

## Two uses of constancy

For shape, build a ruler from the body itself. Put

$$
K^\circ=\{\ell\in V^* : |\ell(v)|\le 1\text{ for all }v\in K\},
\qquad q(v)=\int_{K^\circ}\ell(v)^2\,d\ell.
$$

The polar is bounded because $K$ spans, and it contains a neighborhood of zero because $K$ is bounded. Thus $q$ is positive definite. A channel $A$ pulls the polar into itself. Near identity, change of variables gives

$$
|\det A|\le1,\qquad |\det A|\,q(Av)\le q(v).
$$

Both inequalities are equalities at identity. Along a two-sided channel curve, both first derivatives vanish there. Removing the determinant variation gives zero first variation of $q$. Boundary constancy now puts the whole boundary on one quadratic level. On the plane $u=1$, rays from an interior point hit the boundary of the body and that of the quadratic sublevel at the same distance. The body fills the ellipsoid. Center it, choose orthonormal coordinates for the quadratic form and rescale. The preparations are precisely the unit ball. In dimension one the body was already an interval.

For motion, a channel curve $A(t)$ through identity with derivative $B$ gives

$$
A(t/n)^n\longrightarrow \exp(tB)
$$

for both signs of time. These reversible limits lie in the connected group obtained from arbitrarily small local steps. If that compact group had two distinct boundary orbits, an averaged polynomial could separate them. This invariant would be stationary along every reader velocity. Boundary constancy forbids the separation. In dimension at least two a single connected group can therefore carry any boundary point to any other in the closure. At any fixed positive step tolerance and target error, a finite library of words suffices for every ordered pair. No uniform cost as the errors tend to zero has been established.

## A test to take away

**Question.** A binary reading is certain at the unit vector $n$ and impossible somewhere else in the ball. What does it report at a unit vector making an angle of $60^\circ$ with $n$?

**Answer.** An affine reading $c+a\cdot z$ has extrema $c\pm\|a\|$. They must be one and zero. Thus $c=1/2$ and $a=n/2$. The probability is $(1+\cos 60^\circ)/2=3/4$. We have obtained an angular probability law without deciding how many coordinates the ball needs. To count them, watch what the reader leaves behind.

## Evidence and further reading

*What a Memory Must Do*, §§6–12, presents the registration problem. In the Lean library, begin with `Access.full_pair`, `Access.reader_pure` and `Access.filter_eq` in the memory modules. The branch calculation is in `Branch.exists_analytic_unique` and `Branch.two_pass`. The global steps are `Critical.countable_constrained`, `Registry.boundary_constant`, `Registration.geometry` and `Registration.finite_transport`. The fixed positive noise case remains open.

# Why three directions survive

A reversible reader can accomplish something surprisingly modest. It can swap the memory with its blank. The pointer then holds the original state, and the first wire holds the blank whatever the input was. Asking for a record on the second wire leaves open the possibility that the record has simply moved.

Now require one reader for which the original wire can still tell us *something*. On its two certain inputs let the first wire finish in states $a_1$ and $a_0$, with $a_1\ne a_0$. They can be arbitrarily close. They need not be the original inputs, and we have asked for no second perfect copy.

Chapter 6 already allowed a local operation while a second wire watched. Here we need control of the entire family of those operations. The lifts of the finite local circuits belong to a closed family of physical pair channels containing identity and closed under composition. Reversible members of the family count as permitted gates. Closure lets a limit of physical circuits remain physical. We call this the **spectator condition**.

Under these additions to the registration model, the dimension $d$ of the memory ball is either **one or three**. A disk, for example, cannot support all these operations. Our task is to find where its two directions fail, and why four or five directions would fail too.

## A trace that can be measured

Let $Z$ be the joint output of the reader, with marginals $Z_L$ and $Z_R$. Let $p$ be the probability of the selected answer, and $T$ the corresponding map retaining the first wire. As in the previous chapter, each branch on a full mixture of the calibrated inputs points along a pure ray. For the complementary branch this uses positivity of the difference between the first marginal and $T$. Thus

$$
T(Z)=p a_1, \qquad Z_L=p a_1+(1-p)a_0.
$$

Now prepare the two marginals independently and apply the same retaining map. It gives $p Z_L$. Subtracting gives an experimentally meaningful difference,

$$
T(Z)-T(Z_L\otimes Z_R)=p(1-p)(a_1-a_0).
$$

At a balanced reading the difference has one quarter of the size of the residual separation, in any norm. Whenever the pointer is uncertain, the output cannot be a product. In fact both marginals must have lost purity. A pure right marginal would force factorization. A pure left marginal would force both retained branches onto its own ray and again give zero difference.

The comparison detects correlation. A shared classical random variable could produce correlation too. The decisive extra fact will be *how the correlation starts* under a continuous reversible motion.

## An interaction close to doing nothing

Set aside the interval and suppose $d\ge 2$. The boundary motions of the previous chapter can move the selected input $x$ with nonzero velocity $w$. Why must there be any velocity at all? If every reader velocity vanished, every sharp probability would satisfy the stationarity test of that chapter and would have to be constant on the boundary. Its certain and impossible inputs disagree. Exponentiate a nonzero velocity and use transitivity to move its starting point to $x$.

Write $c(t)$ for the local motion and $\widetilde c(t)$ for its lift to the pair. The spectator condition gives lifts for finite circuits. Compactness gives limits for the motions and their inverses. Since the lifts have a prescribed action on products and products span, the limiting maps really are inverse and respect composition.

Conjugate this lift by the reader,

$$
F(t)=C\widetilde c(t) C^{-1}.
$$

Even if $C$ itself belongs to a disconnected part of the gate group, $F(0)$ is identity and $F$ is a continuous one-parameter group. Apply it to the **fixed product** $a_1\otimes r$ of the residual and the selected pointer. The inverse reader restores the original input and blank. After the motion, the reader acts on $c(t)x$ and the blank.

Write the input in unit-ball coordinates. The angular probability law and the unit lengths give

$$
1-p(t)=\frac{\|c(t)x-x\|^2}{4}
       =\frac{\|w\|^2}{4}t^2+o(t^2).
$$

The retained difference therefore starts at order $t^2$, with coefficient $\|w\|^2(a_1-a_0)/4$. A first derivative of the state motion has produced a second-order prediction for the correlation. At every sufficiently small nonzero time both marginals have left the sphere.

## Two ways to influence a partner

A continuous one-parameter matrix group has a generator. One quick way to see differentiability is to average the matrices over a short interval starting at zero. This average is close to identity and hence invertible. Multiplying it by $F(t)$ translates the averaging interval by $t$, giving a differentiable function of $t$. Undo the fixed average to recover differentiability of $F$.

Consider any generator $B$ whose exponential preserves the pair body for positive and negative times. Start from a product with ball coordinates $x,y$. Fix $y$. The first marginal velocity is affine in $x$, say $Ax+b$. At a unit $x$ the squared radius is maximal at time zero, so $x\cdot(Ax+b)=0$. Substitute $-x$ and subtract. This forces $b=0$. The remaining identity $x\cdot Ax=0$ forces $A$ to be skew-symmetric.

Apply the same argument on the other wire. By bilinearity the initial velocities on products take the form

$$
\dot x=(A_B+\alpha_B(y))x,\qquad
\dot y=(D_B+\beta_B(x))y.
$$

The two linear maps $\alpha_B$ and $\beta_B$ assign a skew operator to a direction of the partner. They depend linearly on $B$. If $\alpha_B=0$, the first marginal obeys an autonomous rotation law on products and therefore, by span, on *all* joint states. Its radius stays fixed. For the generator $H$ of our reader motion this is impossible. Thus $\alpha_H\ne 0$, even though the correlation along our chosen trajectory has zero initial slope.

There is a stronger implication valid for every such generator,

$$
\beta_B=0\quad\Longrightarrow\quad\alpha_B=0 .
$$

To prove it, suppose the right marginal rotates autonomously. Fix the left input and a small time. For every unit right input $y$ the right output remains pure, so the joint output factors. Write the left output as $a+Sy$, the selected probability on the right as $c+\ell(y)$, and the retained output as $b+Ry$. All three are affine in $y$. The retaining rule on products gives

$$
b+Ry=(c+\ell(y))(a+Sy).
$$

Average this equation at $y$ and $-y$. We obtain $\ell(y)Sy=b-ca$. The right test is nonconstant near zero time because it separates two states at time zero. In dimension at least two its linear part $\ell$ has a unit vector in its kernel. That vector makes $b-ca=0$. Every unit vector outside the kernel then has $Sy=0$, and these vectors span. Hence $S=0$. Differentiate at zero time to obtain the claimed implication.

This is where a single retained question does real work. A product of two variable affine answers threatened to produce a quadratic term. The actual retained answer had to be affine.

## Turning a direction into a rotation

The next step converts this implication between two sets of responses into a map $j$ assigning a rotation generator to each memory direction. We give the argument because simply guessing a cross product here would decide the dimension in advance.

Let $G$ consist of orthogonal first-wire motions that lift to symmetries of the pair body with the second wire untouched. It contains the transitive group we obtained operationally. Work on the linear span $M$ of all conjugates of $H$ by these lifts. Sums are still generators of body-preserving motions, by alternating short steps and taking a limit. Thus the implication between $\beta$ and $\alpha$ holds on the entire span.

Fix a partner direction $y_*$ for which $A(B)=\alpha_B(y_*)$ is nonzero for some $B$. When we conjugate $B$ by the lift of $g\in G$, the response $A(B)$ transforms by conjugation with $g$. The reverse response $\beta_B$ transforms by applying $g^{-1}$ to its argument.

Take a smallest invariant subspace of $M$ on which $A$ survives. There $\beta$ must also survive. Pick a scalar component of $\beta_B(x)$ that is sometimes nonzero. As a linear functional of $x$ it can be written as $p(B)\cdot x$. Its representing vector $p(B)$ transforms by $g$. Its range is the whole direction space by transitivity. Its kernel in the chosen subspace is invariant and proper, so minimality forces $A$ to vanish there. Consequently $j(p(B))=A(B)$ is well defined, linear and nonzero. It satisfies

$$
j(gx)=g j(x)g^{-1}.
$$

Its kernel is invariant, so transitivity makes $j$ injective.

One more detail matters. Each $j(x)$ lies in the linear span of velocities of curves in $G$. For the actual reader motion, feed a fresh partner, retain the first output and repeat short steps. The limiting rotations have generators $A_H+\alpha_H(y)$ for physical $y$. Subtraction at the center isolates $\alpha_H(y)$. Conjugation and linearity supply the rest. We used the wiring rule on the available motion before extending to mathematical symmetries.

Differentiate the displayed relation along a group curve of velocity $D$. This gives $j(Dx)=D j(x)-j(x)D$. The formula is linear in $D$, so we can insert $D=j(y)$. With $[x,y]=j(x)y$ we have

$$
j([x,y])=j(x)j(y)-j(y)j(x).
$$

Injectivity transfers antisymmetry and the Jacobi identity from matrix commutators to directions.

## The slowest plane

First, $j(x)$ kills only the axis through $x$ when $x\ne 0$. Here is a short spectral proof of the crucial exclusion. Suppose orthogonal unit vectors $x,y$ obey $j(x)y=0$. Their skew matrices commute. Over the complex numbers they are simultaneously unitarily diagonalizable, with entries $i a_k$ and $i b_k$. The operator norm of $j(x\cos\theta+y\sin\theta)$ is then

$$
\max_k |a_k\cos\theta+b_k\sin\theta|.
$$

By transitivity and orthogonal conjugation this must be one positive constant for all angles. Each of the finitely many sinusoids can attain a given positive absolute value at only finitely many angles in a period. They cannot cover the circle.

Fix unit $x$ and put $X=j(x)$. In $x^\perp$ choose a unit vector $y$ of least speed $\mu=\|Xy\|>0$. Minimizing the quadratic form of $-X^2$ gives $X^2y=-\mu^2 y$. Put $z=Xy/\mu$. The three axes are orthonormal. We have $[x,y]=\mu z$ and $[z,x]=\mu y$. Jacobi gives $[x,[y,z]]=0$, so $[y,z]$ lies along $x$. Skewness fixes its coefficient at $\mu$.

Could another plane rotate alongside these three axes? Their orthogonal complement is invariant under $X,Y=j(y),Z=j(z)$ by skewness. If nonzero, it has a slowest unit vector $u$ for $X$, of speed $\lambda\ge\mu$. Put $v=Xu/\lambda$, so $Xv=-\lambda u$. Form

$$
w=Yu+Zv, \qquad s=Yv-Zu .
$$

The commutators give $Xw=(\lambda-\mu)s$ and $Xs=-(\lambda-\mu)w$. The least speed is $\lambda$. Adding the two norm inequalities forces $w=s=0$. Substitute these zeros into $(YZ-ZY)u=\mu Xu$ to get

$$
\mu\lambda v=(Y^2+Z^2)v.
$$

Taking the inner product with $v$ gives a positive number equal to $-\|Yv\|^2-\|Zv\|^2$. The extra plane is impossible. Three axes exhaust the memory.

## What has been reconstructed?

For the three-dimensional alternative, write

$$
\rho(x)=\frac12
\begin{pmatrix}
1+x_3 & x_1-i x_2 \\
x_1+i x_2 & 1-x_3
\end{pmatrix}.
$$

Its eigenvalues are $(1\pm\|x\|)/2$. The ball is exactly the set of complex two-by-two density matrices in these coordinates. Each unit $n$ gives an attainable sharp probability $\operatorname{Tr}(\rho(x)\rho(n))=(1+n\cdot x)/2$.

**Question.** Do the two perfectly distinguishable messages force the three-coordinate alternative?

**Answer.** No. An ordinary bit and a blank bit admit the reversible operation $(a,b)\mapsto(a,a\mathbin{\oplus}b)$. On blank zero the first bit stays and the second registers it. The interval has no continuous motion carrying one endpoint to the other. Two messages exclude dimension zero. Excluding the interval requires an additional fact such as the existence of three affinely independent preparations.

**A model to keep in view.** Take the usual one- and two-qubit state spaces. Rotate the advertised pair of orthogonal states to $|0\rangle,|1\rangle$. With a second qubit in $|0\rangle$, apply a controlled flip from the first to the second. A fixed computational-basis test on the second reads the chosen bit. The first still distinguishes the two calibrated inputs. A superposition generally gives a correlated pair. This gate does not copy an arbitrary unknown state.

In this example density matrices are positive, product matrices span, and local tests determine the joint matrix. Perfectly distinguishable states have orthogonal supports, so the first wire cannot hold three such messages. Local quantum channels extend by identity on a spectator. Unitary gates form a closed group. This illustrates the operational assumptions. A formal instantiation of every interface in the proof library would be a further result.

Three here counts independently variable real coordinates of one memory. The proof assumes a product span and conditional tomography. Remove product span and a joint motion can leave the subspace probed by its initial product data. Even with the assumptions, identifying the local ball does not determine the cone of states on an array, all available instruments or the dimension of space. The distinction between what the parts report and what the whole retains will be our next subject.

## Evidence and further reading

*Why Three Directions?*, §§1–8, develops the marginal argument and considers a relaxation of product span. The Lean library now assembles the single-memory implication in `Registration.bit_or_three`, `Registration.dimension_three` and `Registration.qubit`. Follow `Registration.trace_gap`, `Registration.onset`, `Derivation.reciprocity` and `MarginalData.intertwiner` for the main steps. The formal proof uses a real peak-speed argument in `Peak.lean` for the axis exclusion, where this chapter used simultaneous diagonalization. The last plane is excluded in `NoExtraPlane.lean`. Constructing and verifying a model of the full registration interface is a separate task.

# The history neither reader can see

A technician operates two switches on the first half of a memory pair. One switch flips a bit. The other changes a phase. She tosses a coin to choose which goes first and seals the coin away.

Ada examines the first half after the experiment. Ben examines the other. Give each of them as many identically prepared trials as they like. Let each try every measurement on the half in hand. Neither can do better than the coin toss at guessing the order.

Now let them compare just **one sign each from the same trial**. Together they can recover the order with certainty.

We have changed the experiment since the last chapter. There we derived a representation of one memory. Here we assume two complex qubits with the ordinary tensor product, a pure joint preparation and specified controls. We will return to the price of that assumption.

## A switch that changes no counts

Use $|0\rangle$ and $|1\rangle$ for the two basis vectors, and write $|01\rangle$ for zero on Ada's side and one on Ben's. For a normalized vector $v$ the pure state's matrix is $vv^\dagger$, where the dagger means conjugate transpose. A measurement effect $E$ has probability $v^\dagger Ev$. To ignore one subsystem, sum over its mutually exclusive basis alternatives. The initial state is

$$
|\Omega\rangle=\frac{|00\rangle+|11\rangle}{\sqrt 2}.
$$

Each reader sees the density matrix $I/2$. The two switches on Ada's side are

$$
X=\begin{pmatrix}0&1\\1&0\end{pmatrix},
\qquad S=\begin{pmatrix}1&0\\0&i\end{pmatrix}.
$$

Matrices act from right to left. Apply $S$ first. It multiplies $|11\rangle$ by $i$ and leaves $|00\rangle$ alone. Then $X$ flips Ada's bit in each term. Reverse the operations and the phase lands on the other term. The two possible outputs are

$$
|\psi_{XS}\rangle=\frac{|10\rangle+i|01\rangle}{\sqrt 2},
\qquad
|\psi_{SX}\rangle=\frac{i|10\rangle+|01\rangle}{\sqrt 2}.
$$

Both readers still see $I/2$. Even if they compare ordinary bit readings, each trial gives 01 or 10 with equal probabilities in either order. The information is in the relative phase. The joint inner product is $(i-i)/2=0$.

How do they get the order back? Ada measures $X$. Ben measures the matrix $Y$ defined by $Y|0\rangle=i|1\rangle$ and $Y|1\rangle=-i|0\rangle$. Each records an eigenvalue, either $+1$ or $-1$. The product of the two signs measures $X\otimes Y$. On the only two terms present it acts by

$$
|10\rangle\mapsto i|01\rangle,\qquad
|01\rangle\mapsto-i|10\rangle .
$$

Substitute the two outputs. The first is an eigenvector of eigenvalue $+1$, the second of eigenvalue $-1$. Matching signs report $S$ first. Opposite signs report $X$ first. The coin has become a record in a relation.

This also specifies the meaning of blindness. Ada has access to her final memory alone. A log of which button the technician pressed, a second system coupled during the experiment, or even a message from Ben would give her a different experiment.

## The trap in a minus sign

**Question.** Replace $S$ by $Z$, which multiplies $|1\rangle$ by $-1$. The two switches anticommute. Can the readers still recover the order?

**Answer.** The outputs differ by an overall minus sign because $XZ=-ZX$. Every probability for a state vector $v$ depends on its density matrix $vv^\dagger$, and $(-v)(-v)^\dagger=vv^\dagger$. Even bringing both memories to the same laboratory cannot reveal this order. A coherent comparison against an additional reference path could change the question. There is no such path in this trial.

The distinction between two different matrix products and two different physical records is central to the theorem that follows.

## Exactly when order can survive

Arrange the coefficients of a pure pair into a matrix $A$, with Ada's label indexing the row and Ben's the column. The state has coefficients $A_{ij}$ in front of $|ij\rangle$, with $\sum_{ij}|A_{ij}|^2=1$. The local density matrices in this convention are

$$
\rho_A=AA^\dagger,\qquad
\rho_B=(A^\dagger A)^{\mathsf T}.
$$

Ada's unitary $U$ changes the amplitude matrix to $UA$. Ben's matrix automatically stays fixed. Ada's becomes $U\rho_A U^\dagger$, so her record stays fixed precisely when $U$ commutes with $\rho_A$.

These moves exhaust the pure alternatives with the same two local records. To see why, equal column Gram matrices mean that mapping one set of columns to the other preserves the norm of every linear combination. This defines an isometry between their spans, even if the columns are dependent. Extend it to a unitary by completing orthonormal bases. Equality of the first marginals now forces this unitary to commute with $\rho_A$.

For a pure pair of binary memories, **some two marginal-preserving unitaries on Ada's side leave physically different joint records in opposite orders exactly when $\rho_A=I/2$**, provided every such unitary is allowed.

If the eigenvalues of $\rho_A$ differ, every permitted unitary is diagonal in the same eigenbasis and the products agree. This includes the case of a zero eigenvalue. Equal eigenvalues must both be $1/2$. Then $A$ is a unitary divided by $\sqrt 2$. The switches $X$ and $S$ still work. If their two products on $A$ differed only by an overall phase, multiplying by $A^{-1}$ would give that same relation between $XS$ and $SX$. The explicit example rules it out.

An apparatus with only diagonal controls will see no order signal even at equal weights. Conversely, observing a signal under the assumptions of this experiment certifies equal weights. Failing to find a signal can tell us as much about the controls as about the state.

## A ruler made from two records

How far apart can two hidden alternatives be? At equal weights remove a common phase from the unitary so its determinant is one. With four real numbers $r_0,r_1,r_2,r_3$, the resulting amplitude can be written

$$
A(r)=\frac{1}{\sqrt 2}
\begin{pmatrix}
r_0+i r_1 & r_2+i r_3\\
-r_2+i r_3 & r_0-i r_1
\end{pmatrix},
\qquad \sum_{j=0}^3 r_j^2=1.
$$

There are two choices of the removed phase that give determinant one. They identify $r$ and $-r$. Thus the hidden labels form a three-dimensional sphere with opposite points identified. The overlap of two representatives is $\operatorname{Tr}(A(r)^\dagger A(s))=r\cdot s$. The angular distance between the labels is $\delta=\arccos|r\cdot s|$.

Give each reader the two corresponding halves of a pair of labels. Each measures the operation that swaps the two halves in hand, reporting its sign. The product of the signs measures the full swap, whose expectation on two pure states is their squared overlap. To check this, swapping $v\otimes w$ gives $w\otimes v$. The inner product with the original is $\langle v,w\rangle\langle w,v\rangle$. Repeated trials therefore estimate $\cos^2\delta$ without a shared choice of qubit axes. The readers still need matched samples and a means of comparing reports.

Write the same label into $L$ independent pairs. Even an unrestricted collective measurement on *all* of Ada's halves sees $(I/2)^{\otimes L}$, and similarly for Ben. The joint amplitude overlap becomes $(r\cdot s)^L$. Its squared magnitude is $\cos^{2L}\delta$. For example, when $\delta=\pi/3$ and $L=3$ the absolute amplitude overlap is $1/8$. A projection onto one archive accepts the other with probability $1/64$.

At small angles, $\log\cos\delta=-\delta^2/2+O(\delta^4)$. If $\delta=c/\sqrt L$, the squared overlap tends to $e^{-c^2}$. This is a resolution scale for these repeated preparations. Replacing the ideal comparison with a finite physical reference can limit the resolution again.

For example, the passive receiver in *Where a History Can Go* holds $M$ reference pairs and drives a detector at strength $g$. The detector should flip on a match. For product sources and that particular pulse, the probability of a false flip tends uniformly to zero at every separation above a shrinking cutoff $\Delta$ exactly when

$$
\min(L,M)\sin^2\Delta\longrightarrow\infty,
\qquad g/\sin^2\Delta\longrightarrow 0.
$$

The first condition charges both sides for the distinction. The second requires the drive to weaken as the alternatives draw closer, lengthening the interrogation. An archive of a million pairs cannot buy its way past a fixed supply of reference pairs.

## Who supplies the joint model?

Our opening calculation assumed a pair of tensor factors. There is a separate experimental route to constraints on probabilities. It starts with a finite table of outcomes for two observers at chosen settings. A **commuting model** uses one Hilbert space and two measurement families. Every effect in one family commutes with every effect in the other. A **tensor-product model** gives each observer a factor and lets that observer act there. The second description supplies the first immediately. Going back requires care.

In *One Local Probe*, Ada can alternate reversible pulses with changes of frame. Without a pulse her detector is dark. Frame changes alone at either end leave the joint click statistics unchanged. Ben chooses a setting and reports an outcome. Neither observer can change the other's marginal probabilities by choosing a setting.

Measure a small positive click rate $q$ averaged over a pulse and its inverse. For each pair of frames compare two opposing pulses, averaging over both orders and both orientations. Let $d_b(g,h)$ be the joint probability of a click and Ben's outcome $b$ in this comparison, and $q_b$ its single-pulse counterpart. For a fixed Ben setting form

$$
K_b(g,h)=\frac{q_b}{q}-\frac{d_b(g,h)}{2q}.
$$

These numbers initially have no guarantee of being inner products. The paper asks for a sequence with $q$ tending to zero. Switching four pulse insertions on and off gives sixteen settings, each repeated to estimate a probability. The mixed alternating sum must become negligible compared with $q$ separately for each Ben setting and outcome in every allowed finite context of frames and pulse words. Here is an essential calibration in the binary case. Each setting $x$ of Ada has a marked frame $g_x$. With $e$ the unchanged frame and $y$ Ben's setting, require $q_b/q$ to approach the original $p(b\mid y)$ and $d_b(e,g_x)/(4q)$ to approach $p(-,b\mid x,y)$. The opposing pulses account for the factor four. These conditions tie the new experiment to the table we are trying to explain.

Under those conditions, averaging signed pulse sequences recovers a quadratic form in the signed repetition counts. Its nonnegativity comes from actual click probabilities. In the limit this gives positive kernels. Their sum provides a space of history vectors, with frame changes acting by translations. The outcome kernels supply positive operators commuting with those translations.

The paper characterizes the finite bipartite tables admitting the calibrated experiment by the commuting model. Requiring an extension with **finite rank of the limiting aggregate kernel** gives the finite-dimensional tensor-product characterization. Finite dimension lets the commuting measurement algebras be separated into blocks with a shared block label. A finite table alone gives no such rank bound on the full experiment. Lean verifies the finite commuting construction from the kernel hypotheses for binary Ada and finite Ben outcomes. The more general equivalences are manuscript results.

## A third reader changes the problem

Suppose two readers choose separate local measurements and pool their answers. Treat their pair of settings as one setting and their two answers as one answer. If each of the three choices of lone reader admits a quantum description across that split, is there a single three-reader model? The following example, adapted in *One Local Probe* from work of Acín and collaborators, shows what can go wrong.

Write $|\pm\rangle=(|0\rangle\pm|1\rangle)/\sqrt 2$. Consider four product vectors

$$
|000\rangle,\quad |1{+}{-}\rangle,\quad
|{-}1{+}\rangle,\quad |{+}{-}1\rangle .
$$

Every pair has opposite outcomes of the same basis measurement somewhere, so the vectors are mutually orthogonal. Yet no product vector is orthogonal to all four. At any one site the list uses four distinct rays. A local vector can be orthogonal to only one of them. Three sites can cover at most three exclusions.

Let $P$ project onto their span. Compactness gives a strictly positive minimum $\gamma$ of its expectation on normalized product vectors. For $0<\epsilon\le\gamma$ with $\epsilon<1/2$, form

$$
W=\frac{P-\epsilon I}{4-8\epsilon}.
$$

This operator has trace one and is negative on the orthogonal complement of the span. Nevertheless its expectations on all products of positive local effects are nonnegative, by spectral decomposition. Separate local instruments on one instance give consistent probabilities, even with local auxiliary probes. The four indicated events have total probability

$$
\operatorname{Tr}(WP)=\frac{4-4\epsilon}{4-8\epsilon}>1.
$$

They belong to different measurement settings. In a common commuting model their projectors would be pairwise orthogonal, forcing the sum to be at most one. Local dilation extends the obstruction to general measurement effects. The example leaves open what happens when each site can entangle multiple independent copies. A stronger route in the paper lets a coherent comparison probe visit several sites during separate calibration trials.

We still owe a proof that the pooled experiments pass. For Ben and Cara's local effects $B_b,C_c$, contract $W$ against $B_b\otimes C_c$ to obtain matrices $\tau_{bc}$ on Ada. Testing against every rank-one effect on Ada proves $\tau_{bc}\geq0$. Their sum is the same state $\rho$ for every pair of settings. In the eigenbasis of $\rho$, purify it as $\sum_i\sqrt{\lambda_i}|ii\rangle$. On the other half, use the effects

$$
F_{bc}=(\rho^{-1/2}\tau_{bc}\rho^{-1/2})^{\mathsf T}
$$

on the support of $\rho$. They are positive and sum to identity there. The unnormalized conditional state is $\sqrt\rho\,F_{bc}^{\mathsf T}\sqrt\rho=\tau_{bc}$. Repeat for each split. The three constructions need not agree.

The restriction on measurements matters. The vector $|0\rangle\otimes(|01\rangle-|10\rangle+|11\rangle)/\sqrt3$ is orthogonal to the four displayed vectors. It is a product across this split, with an entangled second factor. Its expectation of $W$ is negative. Allowing an arbitrary joint measurement on the grouped wires would invalidate the test.

This sets a limit on what we may promise a reader. Marginal blindness alone offers no protection against comparing records. A label with three independent coordinates gives us a way to measure how different two records are. It gives no location for either reader, no duration for the comparison and no right to treat a joint measurement as instantaneous. To talk about distance between places we must confront a different experiment. How soon can a choice made here change a reading there?

## Evidence and further reading

*Where a History Can Go*, §§3–4, 16F and 16I, develops the hidden labels, the swap experiment and finite reference costs. The Lean results in `Distinctions.Blind` include `orbit_iff`, `order_iff`, `fiber_iff`, `archive_blind` and `archive_overlap`. See *One Local Probe*, §§2–10 and 25–26, for the calibration, the three-reader example and the stronger joint test. The finite reconstruction is `ProbeKernels.finite_commuting`. The extra finite algebra step is discussed in *When Observers Compare*.

# How soon can anyone tell?

A machine ends in a lamp. It stays dark for either message. Has our choice reached the far end?

Can the receiver watch only the lamp? Can they inspect the apparatus behind it? Can they interfere its state with a reference they have kept since the start?

Let $P$ describe a yes-or-no reading at the receiver. In the quantum model $P$ is an effect, an operator between zero and the identity, and its expectation is the probability of yes. Write

$$
 \Delta(t)=\left|\Pr(\text{yes at }t\mid 1)
                   -\Pr(\text{yes at }t\mid 0)\right|.
$$

An upper bound for one $P$ limits what one instrument can do. A bound for every receiver effect limits every decision the receiver can make from its state at that time. An instrument allowed to keep a transcript of earlier measurements has a larger state. Its transcript counts too.

## A route through memory

Consider three real coordinates $(x,m,y)$. The source $x$ and memory $m$ are together at the origin. The receiver $y$ is as far away as we please. Give the machine two reversible operations,

$$
 E(x,m,y)=(m,x,y),\qquad R(x,m,y)=(x,y,m).
$$

Run each operation on every input of the form $(x,0,0)$. The first moves the signal within the source laboratory. The second leaves the input exactly as it was. Yet

$$
 (1,0,0)\ \xrightarrow{E}\ (0,1,0)
             \xrightarrow{R}\ (0,0,1).
$$

Both operations even preserve the norm. The experiment used to certify the second operation left out the state produced by the first. A restriction on signal speed must reach every sector through which the signal can pass. This includes memory a designer intended to use only locally.

## A lamp that never seems to fire

A subtler failure arises when we check the right place and measure the wrong quantity. Here is a constant-gap version of the calculation. Use units in which $\hbar=1$. Keep a reference branch with zero energy. In the active branch let the two levels be ready and excited, with Hamiltonian

$$
 H(q)=\begin{pmatrix}
 1 & \sqrt N\\
 \sqrt N & N(1+q)
 \end{pmatrix}.
$$

The message determines a positive mismatch $q$. Start with equal coherent amplitudes in the reference and the ready level. The mean energy is $1/2$ for every $N$. The matrix is positive because its leading entry is positive and its determinant is $Nq$.

The large eigenvalue is $N(1+q)+O(1)$. The product of the eigenvalues is $Nq$, so the smaller one tends to $q/(1+q)$. Its eigenvector is almost the ready state. Indeed the first row of the eigenvalue equation makes the ratio of excited to ready amplitudes $(\lambda-1)/\sqrt N$ at eigenvalue $\lambda$.

Consequently the amplitude placed on the high-energy eigenvector is of order $N^{-1/2}$. The low-energy eigenvector itself has an excited component of the same order. At any time, adding the two contributions gives excitation probability $O(1/N)$. A counter sees almost nothing. Meanwhile the ready component acquires a phase relative to the reference approaching

$$
 -t\,\frac{q}{1+q}
$$

at each fixed time $t$.

**Question.** Could the two messages become perfectly distinguishable in the limit while the counter remains silent in that limit?

**Answer.** Take $q=1$ or $q=3$. The limiting phase rates differ by $1/4$. At $t=4\pi$ the active branch approaches a plus sign for $q=1$ and a minus sign for $q=3$. These limiting superpositions are orthogonal. Recombining the paths reads the choice.

We put the mismatch directly into the display above. That calculation explains a receiver. It says nothing about the distance over which a mismatch can be supplied. In *The Price of a Front* the moving record supplies a changing mismatch. The nearer launch reaches zero mismatch at the predicted arrival time. Before then the mismatches for opposite launches are already different. The integrated phases can become distinguishable while both mismatches are still positive. The assumed comparison between the moving record and a reference makes that route available.

The scale $\sqrt N$ in the matrix matters. Take the reduced Hamiltonians $K_0+Nq_s(t)D$ with the same time-independent nonnegative $K_0$ for both messages. The operator $D$ vanishes on the ready sector and dominates the identity on the excited sector. With a common initial receiver, a positive mismatch bounded away from zero on a fixed interval, bounded variation, nonnegative internal electronics and vanishing error in the reduction to the detector model, the paper proves a protection result. If the initial energy is $o(N)$ and the operator norm of the coupling out of the ready sector is $o(\sqrt N)$, the two full receiver states approach each other in trace distance throughout that interval. The example spends its budget precisely at the coupling threshold.

## Who prepared the listener?

Perhaps the reference is doing all the work. What would it cost to start the receiver from blank cells?

One construction starts with a product across elementary cells and builds the histories it compares. Its initial resources include synchronized clocks, an indication of direction and the installed interaction that performs the comparison. The word *product* settles a question about initial correlations. It leaves the cost of all that equipment to be assessed.

A separate startup theorem takes a fixed finite controller and $N$ slots, with only $r$ designated slots available as seeds, $1\le r\le\sqrt N$. All other slots begin in the same pure blank. Let the time-independent Hamiltonian $H_N$ be positive and built by averaging a fixed bounded interaction of fixed order over choices of slots, with the extensive factor $N$. Give the initial state $\Psi$ mean energy $O(r)$. If $P_0$ projects onto the sector where all original blanks remain blank, the theorem gives

$$
 \left\|(I-P_0)e^{-itH_N}\Psi\right\|
 \le C\left(\sqrt{r/N}+|t|r/\sqrt N\right).
$$

The square of the left side is the chance of finding a change among those blanks. A chance bounded away from zero requires time at least of order $\sqrt N/r$. With one designated seed this grows like the square root of the apparatus size. A machine delivered with an excitation already spread across all its slots starts a different experiment.

## Two accounts on one machine

A way to look for hidden routes is to keep separate accounts of who changed the energy. Take a finite-dimensional machine with Hamiltonian $H$ and two ports, A and B. At each port we can apply a compact unitary group of controls. Controls at different ports commute. The observables of each port form the algebra generated by its controls.

In a calibration run the two ports act at independent Poisson times of positive rates, drawing controls independently from the invariant probability measure on their groups. A control $g$ changes the energy operator by $g^\dagger H g-H$. Bring each change back to the initial frame by conjugating with the evolution up to that intervention. Let $W_A(T)$ be the sum for A through time $T$.

Add both accounts and the changes telescope to $U_T^\dagger H U_T-H$, where $U_T$ is the entire evolution. That operator stays bounded forever. The two individual sums can fluctuate in opposite directions. Measure the rate

$$
 D_A=\lim_{T\to\infty}\frac{\mathbb E\|W_A(T)\|_{\mathrm{HS}}^2}{T},
 \qquad \|X\|_{\mathrm{HS}}^2=
 \frac{\operatorname{tr}(X^\dagger X)}{\dim\mathcal H},
$$

where $\mathcal H$ is the machine's state space. The units are energy squared per time. This measures fluctuations in an operator account. It gives no direct reading of heat.

*What Two Observers Owe* proves that $D_A=0$ exactly when no allowed encoding by A can change B's statistics at any time on any common preparation in a separate signalling run. Even inaccessible intermediate systems are allowed. The proof subtracts a bounded endpoint correction. The remaining sum has zero conditional drift, so the rate becomes a sum of squares. When each square vanishes, $H$ splits into commuting terms $K+J$, with $K$ commuting with B's observables and $J$ commuting with A's.

We can see at once why the split prevents transmission. Evolve B's test backwards. Only $J$ acts on it. Both the original test and $J$ commute with A's encoding. Hence the evolved test still commutes with that encoding. The converse needs the full quantifier over preparations. A carefully chosen input can hide an otherwise detectable channel.

## Why distance brings a factorial

Now give the machine many ports. To infer a graph from its contacts, assume their commuting algebras together generate the full matrix algebra on the invariant working sector and each port has full unitary control. These assumptions give a tensor decomposition. Varying calibration rates lets the paper identify which joint interaction terms are present. Join every two ports occurring together in a term. An indirect signal between two ports alone would be insufficient evidence of a direct edge.

Let the receiver be $k\geq1$ edges from the sender. The two preparations just after encoding have the same joint reduced state on the entire complement of the sender. Group ports into layers by graph distance from the sender, merging everything at distance at least $k$ into the last layer. A single interaction can touch at most two adjacent layers. Otherwise the graph would contain a shorter path to one of its vertices.

Write $h_j$ for the interaction across layers $j,j+1$. Take out the parts acting on just one layer and keep them in that layer's own evolution. The smallest remaining spectral width is

$$
 c_j=2\inf_{A,B}\|h_j-A\otimes I-I\otimes B\|,
$$

with Hermitian $A,B$ and operator norm. The permitted scalar shift centers the spectrum. In the frame of the local evolution, the remaining coupling can rotate while retaining its support and width. Assume private controls after encoding follow the same schedule for both messages.

Propagate the receiver effect backwards from $t$ to $s$ using only bonds numbered $j$ and higher. Call the result $P_j(s)$. Let $d_j(s)$ be the norm of the difference between $P_j(s)$ and $P_{j+1}(s)$. On the last bond, centering the effect by subtracting $I/2$ leaves norm at most $1/2$. The commutator with the bond has norm at most its width times this norm. Integrating the change gives $d_{k-1}(s)\le c_{k-1}(t-s)/2$.

On earlier bonds the effect $P_{j+2}$ is completely out of reach of $h_j$. In the commutator with $P_{j+1}$ we may therefore subtract $P_{j+2}$ for free. Integrating the difference between the two evolutions gives

$$
 d_j(s)\le c_j\int_s^t d_{j+1}(v)\,dv.
$$

Each integration adds one power of time and divides by the new exponent. The evolution omitting bond zero cannot see the encoding. Comparing each of the two messages with this common prediction costs at most $d_0(0)$ apiece. Thus

$$
 \Delta(t)\le\frac{t^k}{k!}\prod_{j=0}^{k-1}c_j.
$$

The factorial measures the time available for influence to traverse the bonds in order.

## Where the blind readers return

Operator-norm duality gives a second meaning to $c_j$. It is the greatest difference in the bond's mean energy between two states with *identical marginals on both layers*. Subtracting any single-layer term leaves that difference unchanged. For the converse, a dual witness of trace norm one annihilating all single-layer terms has zero partial traces. Its positive and negative parts each have trace one half. Doubling them supplies the required pair.

Choose maximizing pairs on every even bond. These bonds are disjoint, so we can take a product of all the plus states and another product of all the minus states. Use identical preparations on leftover layers. Every skipped bond sees the same product of marginal states in both experiments. The difference in total energy is exactly the sum of the even widths. It cannot exceed the spectral diameter of $H$, its largest eigenvalue minus its smallest. Repeat for odd bonds. We obtain

$$
 \sum_{j<k} c_j\le 2\operatorname{diam}(H),\qquad
 \Delta(t)\le\left(\frac{2e\,t\,\operatorname{diam}(H)}{k^2}\right)^k,
$$

by the arithmetic-geometric mean inequality and $k!\ge(k/e)^k$.

The budget here is the full spectral range of the machine. Even a low-energy initial state can sit in a machine with a large range. And a small upper bound on a probability gap still leaves a question about arrival. Can anyone actually prepare a signal that travels as fast as the bound allows?

## Evidence and further reading

*The Price of a Front*, §§16–19B, treats the moving comparison. *The Observer Builds a Listener*, §§1–17, separates operation from startup. *What Two Observers Owe*, §§2–4, 10, 13–14 and 27, gives the account equivalence and the optimized width argument.

In Lean, `Front.Shortcut.passing` and `Front.Shortcut.full_jump` describe the hidden route. Under `Observer.Horizon`, `encoder_estimate` and `work_cone` establish propagation bounds with specified commutators, central shifts and width estimates. The latter assumes a vanishing weighted sum of squared defects with adequate coverage. The stochastic account equivalence and the optimization over arbitrary single-layer terms are separate manuscript arguments. All these Lean names are relative to `Distinctions`.

# Measuring the shape of a journey

Imagine measuring the speed of a long wave at every point in a material. You draw a map on which one unit of distance means one second of travel. A colleague uses the map to build a communication system. The first message arrives too early.

Perhaps the material has a channel your probe missed. But there is a second possibility. The probe measured its own channel perfectly, and the faster message used another preparation of that very same channel.

## A packet beats the map

A collection of waves with momenta close to $k$ and frequencies $L(k)$ moves as a packet. To first order in a small change of momentum $u$,

$$
(k+u)x-L(k+u)t\simeq kx-L(k)t+u\big(x-L'(k)t\big).
$$

The envelope follows $x=L'(k)t$. This is the group velocity. Take the signed dispersion along one direction to be

$$
L(k)=\sin k-\tfrac18\sin 3k.
$$

It describes interference between hops of length one and three. At the crossing $k=0$, the slope is $1-3/8=5/8$. At $k=\pi/3$ the cosine of $3k$ is $-1$, so the slope is $1/2+3/8=7/8$. Both packets use the same links with the same coupling strengths. The second can travel at a speed arbitrarily close to seven fifths of the speed used to draw the map.

<!-- figure band -->

The number $7/8$ need not be the fastest velocity. One faster packet has settled the question. The small-momentum approximation cannot furnish a speed limit on the full space of preparations.

## The extra freedom in a fifth hop

Can a family retain adjustable local speeds while making the low-frequency slope a genuine upper bound? For a signed band twice differentiable near zero with $L'(0)>0$, a maximum of $|L'|$ at zero requires $L''(0)=0$. We also want $L(0)=0$. For hop lengths one and three the two sine-phase contributions $u_1,u_3$ must satisfy

$$
u_1+u_3=0,\qquad u_1+9u_3=0.
$$

Both vanish. Add a fifth hop. The vector $(2,-3,1)$ is perpendicular to both $(1,1,1)$ and $(1,9,25)$. The two requirements can now hold along a whole line.

Put $A=1/16$, $B=1/32$ and $0\leq s\leq3/160$. Take the principal angles satisfying

$$
\sin\theta=2s,\qquad A\sin\phi=-3s,\qquad B\sin\chi=s.
$$

Write $a=\cos\theta$, $d=A\cos\phi$, $e=B\cos\chi$. Expanding the three shifted sines gives

$$
\begin{aligned}
L_s(k)&=\sin(k+\theta)+A\sin(3k+\phi)+B\sin(5k+\chi)\\
&=a\sin k+d\sin 3k+e\sin 5k+16s\cos k\sin^4 k.
\end{aligned}
$$

It remains possible that some more distant momentum is faster. This is where a global estimate earns its keep. Put $z=\sin k$. The last term has derivative $16s z^3(4-5z^2)$. On $[-1,1]$, the extreme values of $z(4-5z^2)$ occur at the endpoints or at $z^2=4/15$. Their magnitudes are below $3/2$. Hence

$$
\begin{aligned}
|L_s'(k)|&\leq a|\cos k|+3d+5e+24s z^2\\
&\leq v(s)-(a/2-24s)z^2,\qquad v(s)=a+3d+5e.
\end{aligned}
$$

We used $\sqrt{1-z^2}\leq1-z^2/2$. Now $24s\leq0.45$ and $a/2>0.49$. Equality in the speed bound occurs at zero. This time the crossing gives a speed the whole band must respect.

## Turning speeds into distances

On three axes, attach mutually anticommuting Pauli matrices to the signed responses. The square of a real combination is then the sum of the three squared coefficients times the identity. Keep a unit longitudinal slope at the crossing. Let the transverse speeds vary smoothly with longitudinal position $x$. For any covector $p$, the directional derivative of the frozen matrix Hamiltonian obeys

$$
\|\partial_p H\|^2\leq p_x^2+v_y(x)^2p_y^2+v_z(x)^2p_z^2.
$$

Equality holds at a common node. This quadratic form measures how quickly a wave can climb a function whose gradient is $p$. Its inverse gives the travel-time line element

$$
d\ell_{\mathrm{opt}}^2=dx^2+\frac{dy^2}{v_y(x)^2}+\frac{dz^2}{v_z(x)^2}.
$$

A local bound is still a long way from a reliable journey across a varying material. Theorem 8 in *The Geometry of Possible Interactions* uses a fixed smooth torus, the specified one-particle Hamiltonians on finer and finer meshes, and two fixed open regions $E,F$ at positive optical distance $D$. Write $P_E,P_F$ for projection onto their sites and $h$ for the mesh. The free evolution satisfies

$$
\lim_{h\downarrow0}\ \sup_{0\leq t\leq T}
\left\|P_F e^{-itH_h/h}P_E\right\|=
\begin{cases}0 & T<D,\\1 & T>D.\end{cases}
$$

The norm optimizes the launch state. The sender may adapt that state to the mesh. The statement is silent at equality.

Why do the two sides require different proofs? For an early deadline, choose a smooth approximation to a distance function separating the regions. Multiply amplitudes by an exponential of this function divided by $h$. The derivative bound limits how quickly the weighted norm can grow. The price in weight of reaching $F$ exceeds that growth before the deadline. On-site pulses commute with the weight, so even very strong local steering cannot close the gap under the paper's control rules. The schedule itself cannot transmit a message.

For a late deadline, a packet must actually follow a path. The proof trims a minimizing geodesic at both ends so the distance phase is regular along the working segment, constructs a polarized moving envelope and controls the error as the mesh shrinks. In this direction free motion suffices. Preparing the packet, staffing a receiver and propagating a many-body disturbance require additional estimates.

## Counting arrivals without a stopwatch

A different experiment captures a particle at a common unknown rate $\gamma$ at every address, halts its motion and keeps only the address. Can it recover anything about the metric?

In a particular two-axis family with the shorter one-and-three hops, let $q$ be the probability of an odd-parity arrival and $p_2$ the probability of a specified two-site displacement. Set $r=\gamma^{-2}$ and let $\mu$ be the known direct-hop intensity sum in this normalization. At large capture rate the expansion reads

$$
q=2\mu r+O(r^2),\qquad p_2=6cr^2+O(r^3).
$$

The coefficient $c$ contains interference between two-hop histories. Divide out the unknown scale. Then $2\mu^2p_2/(3q^2)=c+O(q)$. The common rate was a nuisance we could measure indirectly. Site-dependent rates could imitate a change of material. A count divided by a small squared probability also warns us about sample size.

There is a clean mathematical question inside the inversion. Suppose normalized measurements on a closed admissible region take the form $M(x)=x+R(x)$, where $R$ has Lipschitz constant $c_0<1$. Let $P$ be a nonexpansive projection fixing the region. Given data $d$, start inside and set $x_{n+1}=P(d-R(x_n))$. Subtract the true point $x$ and use the triangle inequality. Each step multiplies the previous error by at most $c_0$ and adds at most the data error. Consequently

$$
\|x_n-x\|\leq c_0^n\|x_0-x\|+\frac{\|d-M(x)\|}{1-c_0}.
$$

The shared Lean library proves this implication. Establishing the contraction for a real family of detectors is the hard part of applying it.

## A clock the map cannot see

**Try a rescaling.** Suppose a spacetime metric has the form

$$
g=N(x)^2\big(-dt^2+d\ell_{\mathrm{opt}}^2\big),\qquad N(x)>0.
$$

If we double $N$ in one room, how much does the coordinate travel time of a light ray change? Set $g$ on the ray's tangent equal to zero. The factor cancels. Light travel times are unchanged. A clock at rest in the room, however, accumulates proper time $N(x)\,dt$. Its reading doubles.

The entire travel experiment has left a function undetermined. We can put clocks in the rooms, introduce matter that responds to the factor or impose an equation that selects a metric. The third move deserves particular scrutiny. Having used a field equation to calibrate clocks, one cannot count agreement with the calibration as independent evidence for the equation.

## When a reflection helps

A reflected wave can be evidence. In the scalar guide model of *How an Observer Builds a Standard*, $B$ is the dimensionless Hermitian matrix on $n$ addresses. Every entrance has hopping $g\sqrt{1-c}$ with a known nonzero mismatch $c$, and $\|B\|+|c|<1$. The response samples a resolvent on the curve $u+c/u$ for $|u|=1$. The mismatch turns a circle into an ellipse and adds a second relation between points of the response.

Theorem 4A gives a precise payoff. Assume a simple eigenvalue with an eigenvector nonzero at every address. Launch from each address and measure the destination-resolved cosine moments on the first outward passage. In the ideal limit, lags through $\max(n,2n-4)$ determine $B$ up to the arbitrary phase chosen at each site. The proof compares rational functions on the ellipse and uses the shared eigenvector to align their phases. A phase convention at each address changes no recorded intensity.

This result has a demanding adjective, *outward*. Blanks between clicks cannot certify that a finite device has never reflected. Theorem 4B treats a finite window of distributed copies with a specified net recording operation. Identifying a generator does not give the observer a free control that implements it.

## Evidence and further reading

*How an Observer Builds a Standard*, §§18–18D, gives an alternative measurement with a common, imperfect entrance. Its reconstruction and finite-window recording conditions differ from the click experiment above.

*The Geometry of Possible Interactions*, §§19–26 and 35–39, gives the detector models. Sections 40–42 derive the band calculation, §§43–47 the propagation bound and §§48–50 the matching free arrival. These are manuscript arguments. For the separate normalized inverse theorem see **Calibration.error** and **Calibration.recover** in the shared Lean module **Observer.Inverse**. The two-hop detector and the three-hop speed construction have different coefficients and measurement requirements.

# A bill written in curvature

A small network has one receipt slot for messages coming in and one for messages going out at each site. If a second outgoing message requires its own receipt, someone has to supply a second slot. If two sites cannot exchange a message at all, someone has to hold the pending request.

The rules of this service fit on an index card. They make sense on a finite diagram with arrows. We will ask a curious question about the bill. Could a machine that records nothing except these two kinds of trouble measure scalar curvature?

## Three events are enough to pose the question

Choose three events in a region. Designate two as the primary pair. Draw an arrow for every possible directed transmission, including one that could also go by relay. Assume the order has no cycles. The primary handoff succeeds if either event can send to the other. Charge one unit for a failed handoff. Also charge one unit whenever a site has two successors and one whenever it has two predecessors.

In a chain $a\prec b\prec c$, the direct comparison $a\prec c$ counts. The first event needs a second outgoing slot and the last needs a second incoming slot. No primary handoff fails. The bill is two. Delete the transitive comparison and the answer changes immediately.

<!-- figure orders -->

There are only four shapes up to reversal. Average over a uniformly chosen primary pair. In an antichain the bill is one. With exactly one arrow it is $2/3$. With two arrows forming a fork or a merge, the crowded site costs one and the two disconnected tips incur an expected $1/3$. The chain costs two.

Let $P$ be the probability a random pair is comparable. Let $Q$ be the average of the probabilities that a specified site precedes both others and that it follows both. Keeping the two directions in this definition matters in a time-asymmetric environment. With exchangeable site labels, linearity of expectation gives the mean bill

$$
W=1-P+6Q.
$$

So far there is no metric. Nor have we proved that this is the least cost of every possible implementation. The receipts have independent contents, the pending item needs separate storage and every comparable pair is tested. An alternative service sharing one flag among several obligations changes the question.

## Put the service in a small laboratory

We now supply a great deal of geometry. Take a smooth Lorentzian spacetime. Follow a short timelike geodesic with midpoint velocity $u$ and proper duration $\ell$. The causal interval between its tips consists of events reachable from the earlier tip that can also reach the later one. Draw the three events independently and uniformly in its spacetime volume. This sampling rule is itself an assumption about an apparatus.

Let $R$ be scalar curvature at the midpoint and $U=\operatorname{Ric}(u,u)$ the Ricci curvature in the chosen time direction. The latter can change as we change the velocity of the laboratory. The small-interval integrals for the symmetrized comparison in four spacetime dimensions give

$$
\begin{aligned}
P&=\frac1{10}\left[1+\ell^2\left(\frac{2R}{315}-\frac{2U}{105}\right)+O(\ell^4)\right],\\
Q&=\frac1{105}\left[1+\ell^2\left(\frac{R}{105}-\frac{U}{30}\right)+O(\ell^4)\right].
\end{aligned}
$$

These expansions are a substantive input. They integrate available future and past volumes inside the interval. For example, at a fixed first event, the chance that both others lie above it is the square of the available future volume fraction because the draws are independent. Averaging that square is different from squaring the mean. This is how the fork sees geometry that the pair misses.

Put the two expansions together. The contributions to the coefficient of $U$ are $1/525$ and $-1/525$. They cancel. The contributions to the coefficient of $R$ are $-7/11025$ and $6/11025$. They almost cancel. The surviving term is

$$
W=\frac{67}{70}-\frac{\ell^2}{11025}R+O(\ell^4).
$$

An observer charging for crowding and failed exchanges has constructed a scalar curvature statistic to this order. No field equation was used in taking this combination. A laboratory with access to only the bill would need precise calibration to measure such a small residual.

## In what sense does the number four emerge?

The small-interval calculations in integer dimension $n\geq3$ give a positive ratio $r_n$ of the opposing directional contributions. Equality of their magnitudes requires $r_n=1$. For the chosen service the general coefficients give

$$
r_3=\frac{99}{64},\qquad r_4=1,\qquad r_5=\frac{663}{1024},
$$

and

$$
\frac{r_{n+2}}{r_n}=\frac{3(3n+4)(3n+8)}{16(2n+3)(2n+5)}.
$$

Subtract the numerator from the denominator. The difference is $37n^2+148n+144>0$. Each parity sequence decreases. The odd sequence steps from above one to below one. The even sequence begins at one and stays below it thereafter. Only four cancels.

There are now two integers on our desk. The three of Chapter 7 counted coordinates of a normalized memory. The four here counts dimensions of an assumed spacetime in a test of a specified service. We have no theorem turning the first integer into the spatial part of the second.

**Change the price.** Multiply the charge for excess receipts by $1+\epsilon$. The four-dimensional coefficient of $U$ becomes $-\epsilon/525$. A small mismatch even changes the scalar term by $6\epsilon/11025$. Two outcomes that sound equally expensive in a verbal account must genuinely use equally priced resources.

## A reason to pay the same price

Suppose each extra slot is vulnerable to damage while occupied. Both demands use the same kind of physical bit for the same mean time. Repairs have a limited total activity $A$, which counts reverse flips as well as corrective ones. To see why activity matters, let the opposing stationary probability fluxes (occupation probability times transition rate) be $f$ and $b$, with $f-b=L>0$ and $f+b=A$. The entropy production rate of the pair in the model is

$$
(f-b)\log(f/b)=2L\,\operatorname{artanh}(L/A).
$$

At fixed net damage $L$, this expression grows without bound as $A$ approaches $L$ from above. The ability to make reverse moves has a thermodynamic value. The repair optimization in *The Cost of Measuring Geometry* adds passive damage and a common error target. Under its assumptions the optimum depends on the combined exposure. Equal extra exposures therefore have the same marginal price. The model gives a reason for the accounting rule and also suggests how it could fail.

The entropy rate above uses natural logarithms. For steady isothermal operation in this model, multiplying by $k_B T$ gives the dissipated power. It is this rate of energy use that the repair model prices. Integrating it over the time a machine runs gives an energy bill. Differentiating that bill with respect to the shape of the room is a tempting way to obtain a force. There is a problem with the temptation. We can choose to run the machine for twice as long.

## An experiment that really does measure a force

Consider instead a finite quantum register with a smoothly varying nondegenerate ground state $|\psi_s\rangle$, separated by a gap. The parameter $s$ controls a static geometry. The register's readout has the service probabilities at zero price. Let $\widehat C$ have the corresponding costs as its eigenvalues, and perturb the Hamiltonian by $e\widehat C$. A simple realization at zero price has Hamiltonian $\Delta(I-|\psi_s\rangle\langle\psi_s|)$, where the amplitudes of $|\psi_s\rangle$ are the square roots of the desired probabilities.

Differentiate the normalized eigenvalue equation. The terms involving derivatives of the eigenvector cancel, leaving

$$
\left.\partial_e E_0(s,e)\right|_{e=0}=W(s).
$$

If the conservative force conjugate to $s$ is $-\partial_s E_0$, its derivative with respect to price is $-\partial_s W$. Here we have built a transducer. The probabilities respond to the supplied geometry and an actual Hamiltonian perturbation feeds back on the force. Constructing this register from a prescribed distribution shows possibility. It leaves open why an autonomous world would realize this coupling.

## Two machines with one past

Return to the driven recorder. In the finite counterexample of *The Cost of Measuring Geometry*, two transition channels cross between the same geometric settings. A parameter $a$ between $-1$ and $1$ changes how a payload of energy $E$ affects the barrier on each route. At zero load the rates coincide across the family. Even a complete labelled history of transitions, heats and work at zero load has the same distribution.

Write $g$ for the signed geometric setting, $\beta$ for inverse temperature, $\nu$ for a coupling scale and $b_g$ for the common dimensionless drive. Give the record the sign $r$ and let $d$ fix its target reliability. Set $z=\beta\nu E$. The two rates for flipping $g$, along paths $c=+1,-1$, are

$$
k_c(g,r)=\frac{\kappa}{2\cosh b_g}
  \exp[-dgr-cg b_g+z(ca-g)] .
$$

Changing $a$ changes the derivative of a rate without changing that rate at $z=0$. Even under load, the $ca$ term cancels from the forward-to-reverse ratio on each path. This is why knowing the heat on each transition is insufficient.

Sum the paths. Up to a constant their rate is $e^{-dgr-gz}\cosh(b_g-ga z)$. The combined rate of the record flips in the repair model is proportional to $e^{-dgr}$. Ratios across the two kinds of flips verify the stationary weights

$$
\pi(g,r)\propto e^{dgr+gH(z)},\qquad
H(z)=z+\tfrac12\log\frac{\cosh(b_g+a z)}{\cosh(b_g-a z)}.
$$

Sum over $r$. The factor $2\cosh d$ cancels, so $\mathbb E[g]=\tanh H(z)$. Differentiate at zero to get

$$
\left.\frac{\partial\,\mathbb E[g]}{\partial E}\right|_{0}
=\beta\nu(1+a\tanh b_g).
$$

At the two extreme choices of $a$ the ratio of responses is $e^{2b_g}$. At $b_g=\log 2$ one machine responds four times as strongly as the other. Both can meet the same optimum for repairing the stored record.

This is the lamp at the door again. The complete unloaded history is the message and applying a load is the next action. Two runs can look different. But applying any decoder to identical probability laws produces identical output laws. It cannot almost surely return two different response coefficients. **Even perfect knowledge of the unloaded law leaves the response undetermined.**

We need another observation or another physical principle. In the next experiment, the observer will have to keep a record through repeated changes in the order of its own clock advances.

## Evidence and further reading

*The Cost of Measuring Geometry*, §§2–10 and 38–39, gives the service and small-interval expansions, building on causal diamond calculations by Roy, Sinha and Surya. Sections 11–16 give the repair model, conservative register and driven counterexample. These are conditional research arguments. The three-event laboratory, the optimized repair device and the conservative transducer need separate physical assumptions.

# A clock with no record of the order

Put two buttons on a machine. One advances all the clocks by a small amount. The other advances them by an amount that varies from place to place. Press both. Does the order matter?

If one button moves a conveyor and the other lowers a stamp, the answer may be obvious from the dent in the conveyor. A clock experiment needs a reason to treat the two orders as descriptions of the same history. Otherwise we have simply found another memory of what happened.

The next argument offers such a reason under unusually strict conditions. It uses the memory that is already at work. We ask how long it can keep doing its job when a piece of the routing history goes missing.

## Take out the common motion

Let the two orders act by invertible maps $A_s$ and $B_s$ on a space of physical data, where $s$ is the size of the step. After each round apply the same compensation $A_s^{-1}$. What remains is either the identity or

$$
R_s=A_s^{-1}B_s.
$$

The machine has to be able to perform this compensation repeatedly. If it heats up, wears down or records a code that changes the next operation, the following experiment has changed. We assume a family of states closed under the steps, an independent probability $q$ strictly between zero and one of applying $R_s$ each round, and no usable tag identifying the order. There is no intervention between rounds that can alter the two residual maps.

Begin at $z$. After $m$ rounds the terminal state is $R_s^K z$, where $K$ is binomial with parameters $m,q$. Now put the machine one move farther along the same orbit before starting. Its terminal state is $R_s^{K+1}z$.

Whatever the final apparatus reads, it can do no better at distinguishing these two starts than if we handed it the integer exponent. A deterministic map can combine possible outcomes. It cannot separate outcomes that were the same integer.

## A calculation one can see

For four fair rounds the two distributions of exponents have weights

$$
\frac{1}{16}(1,4,6,4,1,0),\qquad
\frac{1}{16}(0,1,4,6,4,1).
$$

Their total variation distance, half the sum of the absolute differences, is $6/16$. That number is also the largest entry of the first distribution. This coincidence is general. In a unimodal sequence the positive increments up to the peak telescope to the height of the peak. The negative increments afterward give the same total in absolute value.

<!-- figure shift -->

For a shift by $k$ places use the triangle inequality $k$ times. For every terminal observation, including an observation of the whole accessible state,

$$
\operatorname{TV}(\text{two output laws})
\leq k\max_j\Pr(K=j).
$$

At fixed $q$ the largest binomial mass tends to zero like $m^{-1/2}$. For $k=1$ the pair $z,R_s z$ becomes indistinguishable. If a reading $f$ is required to preserve some positive contrast between any two different values for arbitrarily many rounds, necessarily

$$
f(R_s z)=f(z).
$$

We did not assume linearity, a metric on state space or a quantum model. We did assume a very particular repetition rule. The conclusion concerns the protected readings. Other quantities might still change.

## Small steps and a fourth power

In many smooth systems the first discrepancy between the two orders is quadratic in the step. Both orders include the same first-order advances. Write

$$
R_s z=z+s^2 L(z)+O(s^3).
$$

Suppose a reading has $df_z(L)\ne 0$. A single step gives a tiny difference. To compare states a fixed distance apart in the reading, take $k=\lfloor\tau/s^2\rfloor$ for small fixed $\tau>0$. Under uniform local error bounds and a locally Lipschitz vector field, repeated small steps converge to the time-$\tau$ flow of $L$. This is Euler's method with mesh $s^2$ and an accumulated remainder of order $s$. The two initial readings can therefore be kept a fixed amount apart.

Yet their terminal contrast is at most of order $1/(s^2\sqrt m)$. If the machine must work through runs with $m s^4$ tending to infinity, a uniform positive contrast at that fixed separation is impossible. We need both the ability to execute so many rounds and a retention criterion uniform over the chosen initial pairs.

The fourth power has a simple origin. A drift of size $s^2$ takes about $s^{-2}$ moves to produce a fixed displacement. A random count needs about the square of that many rounds for its spread to cover the displacement.

## Suppose a little evidence survives

A useful refinement allows every choice to leave a noisy mark. Let $B_j$ be the indicator of the nontrivial residual at round $j$, and $Y_j$ its classical mark. Assume the pairs $(B_j,Y_j)$ are independent across rounds, with the mark depending on that round's choice and neither depending on the input. The final reader receives every mark. Define

$$
u_j=\Pr(B_j=1\mid Y_j),\quad
V=\sum_j u_j(1-u_j),\quad v=\mathbb E V.
$$

Conditional on the marks, $K$ is a sum of independent Bernoulli variables. Its probability mass is unimodal. One way to see this uses the standard preservation of log-concavity under convolution of nonnegative sequences without internal zeros. We can bound the peak directly. The squared modulus of one factor in its characteristic function is

$$
|1-u_j+u_je^{it}|^2=1-2u_j(1-u_j)(1-\cos t).
$$

Multiply the factors, take a square root and use $1-a\le e^{-a}$. On $[-\pi,\pi]$, $1-\cos t\ge2t^2/\pi^2$. Fourier inversion and a Gaussian integral bound every conditional point mass by $\sqrt{\pi/8}/\sqrt V$ for $V>0$.

Each summand of $V$ lies in $[0,1/4]$. Independence gives $\operatorname{Var}(V)\le v/4$, hence $\Pr(V<v/2)\le1/v$ for $v>0$. On the complementary event apply the conditional peak bound. Because both inputs have the same distribution of marks, the joint distance is the mean conditional distance. The result is

$$
\operatorname{TV}(\text{transcript and endpoint laws})
\leq\min\left(1,\frac1v+\frac{k\sqrt\pi}{2\sqrt v}\right).
$$

There is a converse if the orbit is free and the endpoint reveals its index. Subtract the conditional mean of $K$ from the observed index and compare the result with $k/2$. Chebyshev's inequality bounds the error under either start by $4v/k^2$. Thus for $k$ of order $s^{-2}$, $v s^4\to\infty$ erases the distinction, while $v s^4\to0$ permits recovery in the resolved model. These bounds do not settle the entire transition region.

## A single bit defeats the argument

**Try keeping exactly one global check.** Choose fair order bits for at least two rounds. Reveal only the parity of their sum. How much does this say about any individual choice?

Nothing. Fix one choice and there is still a fair bit among the others. Each individual posterior remains one half. Nevertheless, on a resolved free orbit we can distinguish the two adjacent starts perfectly. Compare the parity of the endpoint index with the stored parity of $K$. Equal means the first start. Different means the second.

The global bit makes the choices conditionally dependent. Adding up the separate uncertainties would now give the wrong prediction. The agreement bit in Chapter 5 has returned in another guise. A report which reveals nothing about any one part may settle the only question we ask about the whole.

## A clock that would fail our test in flat space

Even a clock in flat spacetime can give different answers after two finite advances. Take a flat initial line in one space dimension. Compare a uniform step of duration $s$ with a normal advance of profile $M(x)=b+ax$, positive on the patch. The latter maps the line to

$$
T=(b+ax)\sinh(as)/a,\qquad
X=((b+ax)\cosh(as)-b)/a .
$$

The spatial tangent is $(\sinh(as),\cosh(as))$. A uniform step after the tilted advance adds $s(\cosh(as),\sinh(as))$ in time and space. A uniform step first simply translates the tilted line upward by $s$. To compare at the same final position, correct the first height by the slope $\tanh(as)$ times the horizontal displacement. The time difference is

$$
s[\cosh(as)-\sinh(as)\tanh(as)-1]
=s[\operatorname{sech}(as)-1]=-\tfrac12a^2s^3+O(s^5).
$$

The term of order $s^2$ vanishes. A clock that resolves the cubic term can still tell the two endings apart. Demanding equality of every aligned reading at fixed step would reject this example. The next chapter uses the **infinitesimal** loop. To implement it through repetitions one must justify the small-step limit, compensation and continued access to both histories. A clock that leaves the apparatus in a single passage might allow only order $1/s$ trials. It cannot perform the long-run experiment above.

<!-- turn -->

## What can remain of a clock loop?

Let three scalar fields $\chi^1,\chi^2,\chi^3$ supply independent local directions. Their readings can serve as coordinates within a patch. Instead of asking for the temperature “here,” ask for it where the three readings take specified values. Express the metric in those same coordinates. If densities are included, transform their volume factors as well.

A change in the three readings at a coordinate point specifies a unique infinitesimal displacement $w$ by $d\chi^A(w)=\delta\chi^A$. Subtract the change due to this displacement from everything. The reference readings now stand still. If a separating family of relational readings is protected through the order experiment, the residual variation of all the tested fields at fixed addresses must vanish. The surviving change is one common spatial relabeling.

This is a conditional bridge from the survival of a distinction to a condition on the local equations of motion. Retaining only a single number, or even a few robust bits of a large machine, need not protect that separating family. A working clock must still earn this premise.

## Evidence and further reading

*The Cost of Measuring Geometry*, §§40–42, gives a finite quantum argument using volume contraction and the separate nonlinear repetition theorem used here. See *How an Observer Builds a Standard*, §§29–29F, for incomplete routing records and delayed questions. The flat-space correction and finite travel time appear in *What the Clock Gives Back*, §§34–35. The parity counterexample identifies the independence assumption that carries the bound. This chapter gives mathematical derivations for the specified tests. The availability of those tests in a self-maintaining apparatus is open.

# The price of a common history

Three clocks stand on a flexible surface. Advance them together. Then give each a little extra time depending on its position. On a second preparation, reverse the order. The clocks may now assign their readings to slightly different places.

We allow the observer to slide the map to make those readings agree. There is a catch. The rods measuring distance, the matter under observation and the apparatus itself must agree under the very same slide. A different map for each instrument would deprive the comparison of its meaning.

How much of a law of motion can this demand fix?

**What will be proved here.** We calculate the displacement and the relative coefficient that a shear test would measure. We outline the longer local classification in the clock supplement. It requires a common infinitesimal relabeling across a sufficiently rich set of preparations. Chapter 12 supplies one possible reason for such agreement if a separating family survives the specified experiment. The ability to keep any one bit alive would leave most of those comparisons untested.

**A reading key.** A lapse says how far local clocks advance normally to a spatial slice. A shift slides the addresses along the slice. Canonical momenta are the variables paired with the fields that determine their rates of change. Constraints restrict which initial fields and momenta may be prepared together. Changing a clock reading while holding the rest fixed can violate a constraint. This is why the proof must say which variations the laboratory can actually make.

## The cost of entry

So far the protected readings could belong to an arbitrary nonlinear system. We now make the most restrictive choice of model in the book. We assume a smooth three-dimensional spatial patch with a positive metric $h$, a canonical momentum density $\pi$ conjugate to it, and a common notion of local duration. This already assumes spatial dimension and a continuum. Neither is deduced from the binary memory.

Let $\mu=\sqrt{\det h}$, $P=\pi/\mu$ and $X=\operatorname{Ric}(h)-R(h)h/2$. In three dimensions this last tensor stores the intrinsic curvature information in a convenient form. So far it is just a coordinate in a space of local inputs. An optional scalar $\phi$ has momentum per unit volume $p$ and spatial gradient $q$. For each of several scalar records $\chi^A$, write $u_A$ for its momentum per volume and $t_A=|d\chi^A|_h^2/2$.

A duration profile $N$ supplies the generator

$$
H[N]=\int N\mu\left[C(h,P,X,\phi,p,q)+\sum_A E(u_A,t_A)\right]d^3x .
$$

The unknown smooth function $C$ can couple the displayed inputs. It has a nonsingular momentum Hessian. We exclude background tensors, derivatives of momenta and curvature, and second spatial derivatives of the scalar fields. The identical record channels enter additively. Within the admissible budget they allow independent tests. Their calibration includes $E(0,0)=0$, $E_u(0,t)=0$, $E_{uu}>0$ and $E_t>0$. The constrained preparation argument additionally uses an available channel whose energy at zero gradient grows without bound with positive momentum. They help generate the very motion they report.

These conditions say a great deal about what an instrument is. A repair mechanism with a preferred external time or a controller whose only available action is one global tick has no automatic place in this theorem.

## A way to measure the slide

Write $\delta_N F=\{F,H[N]\}$ for the infinitesimal advance of a quantity $F$. Take a constant unit advance near the region of interest and a variable profile $M$. The first difference of orders is measured by $\delta_M\delta_1-\delta_1\delta_M$ in the sign convention of the paper.

If only positive advances are available locally, add a positive constant to $M$. Its contribution to this bracket is zero, since a uniform advance commutes with itself. Subtract it in the calculation. At a point where $M=0$, put $m=dM$ and focus on one record, suppressing its index. The canonical equations give changes $\delta_M u=E_t\langle d\chi,m\rangle$ and $\delta_M(d\chi)=E_u m$. The loop on the record reduces to

$$
(\delta_M\delta_1-\delta_1\delta_M)\chi
=\partial_u(E_u E_t)\,\langle d\chi,m\rangle .
$$

Here $E_u$ and $E_t$ denote partial derivatives. A scalar transported by a displacement $w$ changes by $d\chi(w)$. Three independent gradients thus determine the candidate displacement. The metric provides a separate check of the answer.

To see why it is restrictive, suppose the displacement inferred from the records is $w=B\nabla M$. Choose $M$ with zero value and gradient at the comparison point, leaving its Hessian $S$ arbitrary. The change of the metric under the displacement, in an orthonormal frame at the point, is

$$
BS+SB^\top .
$$

This experiment determines $B$ completely. If a difference $D$ between two candidates gave zero for every symmetric $S$, choosing $S=I$ would make $D$ skew. The other tests then give $DS=SD$. Commutation with a diagonal matrix with distinct entries makes $D$ diagonal, and a skew diagonal matrix vanishes.

At fixed central data the metric coefficient of $S$ is independent of the record settings. The allowed variations must therefore give the same $B$. Each record with gradient row $r$ imposes

$$
rB=\partial_u(E_u E_t)\,r .
$$

Prepare weak gradients at rest in independent directions, allowing other data to absorb the remaining constraint budget. In the limit each direction has the same eigenvalue $c^2=E_{uu}(0,0)E_t(0,0)>0$. Thus $B=c^2 I$. Now vary one record through the allowed range. Its derivative $\partial_u(E_u E_t)$ must remain $c^2$. Integrate in momentum at fixed gradient from $u=0$. The condition $E_u(0,t)=0$ removes the integration constant, leaving $E_u E_t=c^2u$. Dividing the generator by $c$ sets $B=I$ in the resulting time units.

A device with no gradient response could have $E=u^2/2$. It is strictly convex in momentum yet gives $B=0$. The calibration and the permitted variations do real work here.

## How the kinetic term is selected

The full argument is a local classification. Here is a way to understand its key algebraic restriction. Let

$$
Z=C_P/2,\qquad v=C_p,\qquad
L=2P:Z+pv-C .
$$

The colon denotes contraction over the two tensor indices. Regularity lets us work with the velocities $Z,v$ instead of $P,p$. For symmetric three-by-three matrices let $A\mathbin{\#}B$ be the bilinear cross term of the cofactor matrix, namely $\operatorname{cof}(A+B)-\operatorname{cof}A-\operatorname{cof}B$.

In the Hessian experiment the calibrated loop forces $\delta_M Z=S$ and $\delta_M v=0$. The principal second-derivative variation of intrinsic curvature gives $\delta_M X=Z\mathbin{\#} S$. The cofactor of $Z$ has exactly this variation. Hence the combination

$$
Y=X-\operatorname{cof}Z
$$

does not move during this test. That observation lets one vary all six entries of $Z$ at fixed $Y$. The momentum equation supplies a second identity, $2\delta_M P=L_X\mathbin{\#}S$. Commuting the derivatives in two arbitrary matrix directions constrains the derivative $K$ of $L_X$ at fixed $Y$ by

$$
K(U)\mathbin{\#}S=K(S)\mathbin{\#}U .
$$

The algebra lemma in the clock supplement forces $K$ to be a scalar multiple of the identity on the six-dimensional space. The remaining steps are substantial. Integrability restricts the curvature and velocity dependence together. First-gradient tests remove the remaining variable coefficient, leaving boundary terms and a constant multiple of $\operatorname{tr}(X+\operatorname{cof} Z)$ in the gravitational sector. This paragraph is a guide to the proof in §§4–5 of the supplement. The loop calculation alone has not established those eliminations.

The final combination is easy to check. In three dimensions $\operatorname{tr}X=-R(h)/2$. In a basis diagonalizing $Z$, the trace of its cofactor is the sum of pairwise products of its eigenvalues. Thus the gravitational Lagrangian per unit volume has the form

$$
\mathcal L_g=\alpha\left[R(h)+ Z:Z-(\operatorname{tr}Z)^2\right].
$$

The same nonzero constant $\alpha$ multiplies spatial curvature and the two rates. A separate arbitrary price for changing shape would generally violate the shared clock test.

## Two ways through the last step

In the first route, the theorem assumes the total normal and spatial momentum constraints and their preservation. It tests configuration readings on a rich constrained family, on an open branch with the central contribution $C<0$. The supplement initially uses an extra scalar channel to balance energy while three gradients establish coordinates, then gives a three-channel version.

A stronger route tests the momentum densities as well. The inferred displacement is held fixed when comparing tensor values. The family must remain admissible under the advances and allow the specified local variations. In this route the density comparison forces the spatial constraint and its preservation yields the normal constraint. Calling this route free of assumptions about the dynamics would be a serious misreading. Even the ability to distinguish transport of a density from transport of a scalar is experimental content.

Assemble the slices with lapse $N$ and shift $N^i$, so

$$
g=-N^2dt^2+h_{ij}(dx^i+N^i dt)(dx^j+N^jdt).
$$

With $Z$ the normal rate of the metric, the Gauss–Codazzi identity converts the gravitational action to the scalar curvature action up to a divergence. For compactly supported variations, move the constant term into $\Lambda$. The action and its field equation are

$$
\begin{aligned}
S&=\int\!\left[\alpha(R(g)-2\Lambda)+\mathcal L_m\right]\,dV_g,\\
G_{\mu\nu}+\Lambda g_{\mu\nu}&=\frac{1}{2\alpha}T_{\mu\nu}.
\end{aligned}
$$

The apparatus belongs in $T_{\mu\nu}$. On the usual positive branch $1/G=16\pi\alpha$ in units with $c=1$. Synchronization alone fixes neither the sign nor the magnitude of the coupling. Admitting second derivatives of a scalar admits an escape through variable curvature coupling. And the shared geometry does not require every disturbance in every medium to move at one speed.

## An experiment with two bills

Here the two branches can finally make a joint prediction. It requires an additional identification. Suppose the price $e$ per receipt in Chapter 11 perturbs the **same conservative generator** as the local advances. Keep proper number density $\rho$, interval size $\ell$, units and the other responses fixed across a uniformly calibrated family. Suppose there is no additional price-dependent curvature term.

For the static comparison choose an ultrastatic patch $g=-dt^2+h_{ij}(x)dx^i dx^j$. The spatial metric is time independent, the lapse is one and the shift zero. The time components of curvature vanish, so the spacetime scalar measured in Chapter 11 equals $R(h)$. Instantaneous rest alone would leave second time derivatives free. Subtract the flat receipt term $67/70$ per sample at fixed proper volume. The coefficient of spatial curvature in the generator is $c_R=-\alpha$. The incremental change from the small-interval statistic is $-e\rho\ell^2 R/11025$ at this order. Comparing coefficients at zero price gives

$$
\left.\frac{\partial \alpha}{\partial e}\right|_0=\frac{\rho\ell^2}{11025}.
$$

Now use flat spatial slices for a second comparison. Choose $h=\operatorname{diag}(e^{2s},e^{-2s},1)$ with unit lapse and zero shift. Here $s$ measures the shear. The exponentials are independent of the receipt price. The three eigenvalues of the mixed normal rate are $\dot s,-\dot s,0$. The kinetic term is $2\alpha\dot s^2$. If we call its coefficient in the convention $\tfrac12 K_s\dot s^2$ the shear inertia, we obtain

$$
K_s=4\alpha,\qquad
\left.\frac{\partial K_s}{\partial e}\right|_0=\frac{4\rho\ell^2}{11025}.
$$

The joint prediction is $K_s'=-4c_R'$. The minus sign refers to the generator. The four comes from our choice of shear coordinate. Calling $2s$ the shear would divide the inertia by four. Chapter 11's fourfold response came from a tunable drive and has no bearing on this factor. The canonical form alone fixes the ratio in the given convention. The stronger physical test is the **absolute slope** $\alpha'=\rho\ell^2/11025$ with $\rho$ and $\ell$ fixed independently. Two fits can agree on their ratio and both miss that slope. These are coefficients to be fitted with other contributions controlled. A free shearing vacuum need not satisfy the constraints. A change in cooling power by itself would tell us neither coefficient.

## Where a clock can push back

We began with one lamp and two switches. A report that answered one question perfectly could be unfit for the next. The remedy was to specify the allowed continuation and retain the distinction it would need.

Our two machines induce the same probability law on unloaded histories. We have found a candidate continuation that could separate theories of their response. We have also found a reason, in a restricted experiment, for two apparently different clock orders to count as the same history. One result forces a distinction. The other forbids one.

The unfinished task is exact enough to attempt. Build a single model in which the records are formed, repaired and used as coordinates, the hidden orders and compensation are physically available, and changing the price of a record perturbs the measured generator. Then perform both coefficient comparisons. A model that passes only the static calculation has measured geometry. A model that passes only the clock theorem has shown compatibility with a law of motion. We still need the device that can do both for the same physical reason.

There is a way of asking about a force without asking a clock to remember the entire route. Couple a phase-locked oscillator to a weighted load $Q$ and let a rotor carry the live fields out and back. In the explicit Hamiltonian of *What the Clock Gives Back*, §§38–40, the live data $z$ follow the flow of a generator $\mathcal G$ for an effective time $s(1-\cos\theta)/\omega$. The rotor angle $\theta$ advances at frequency $\omega$. After a full turn the fields have returned. The oscillator's rotating momentum has changed by minus the impulse

$$
I(s)=\frac1\omega\int_0^{2\pi}Q(z(\theta))\,d\theta .
$$

The impulse repeats with the same phase. At $k$ turns its energy is $k^2 I(s)^2/(2M)$ for mass $M$, starting at rest. A usable reserve $E_s$ forces $|I(s)|\leq\sqrt{2ME_s}/k$. Expand the flow for small $s$. The mean of $1-\cos\theta$ is one, so

$$
\frac{\omega I(s)}{2\pi}=Q(z_0)+\frac{s}{\omega}X_{\mathcal G}Q(z_0)+O(s^2).
$$

If the reserve bound is $o(s)$ along the operating family, both displayed coefficients vanish. The fields can come home every turn while their controller runs out of energy. This second diagnostic depends on the assumed coupling to $Q$, phase locking, preparation and access to enough settings. What reason could force a physical contact to see the entire generator?

## Evidence and further reading

*The Cost of Measuring Geometry*, §§17–27, 34 and 40–42, and its supplement *Clock dynamics*, §§2–8, give the canonical argument, its two hypotheses on the data, and the comparison of coefficients. The derivation belongs to the tradition of reconstructing dynamics from the consistency of hypersurface deformations. The local classification is a manuscript result in a specified canonical class. Its realization by one autonomous microscopic system remains an open problem.

# What one bit can force

Imagine closing a box of a hundred interacting qubits. You know its Hamiltonian. You may arrange the input and build a reader for the output. At the last moment I cover one qubit. I even tell you which one.

You ask whether you can store a single bit until I call for it. In a broad family of boxes the answer is no. You ask instead for fifty bits, with one chance of failure in a hundred billion. The answer is yes.

The word doing all that work is *perfectly*. The first request allows no mistakes, at any time in an interval. The second allows a tiny error at whichever one time we choose to read. The gap is large enough to change how we should interpret an impossibility theorem about a physical observer.

## What a missing site can hear

Write $G$ for the time-independent Hamiltonian. Take two pure inputs $x,y$. If the accessible output states can be distinguished perfectly, their supports are orthogonal. Expand the two evolved vectors in a basis of the missing qubit. Every coefficient vector on the accessible side for one input must be orthogonal to every coefficient vector for the other. Thus for any operator $A$ on the missing qubit,

$$
0=\langle y|e^{itG}(I\otimes A)e^{-itG}|x\rangle
 =\sum_{ij}e^{it(E_i-E_j)}\bar y_i A_{ij}x_j ,
$$

where $A_{ij}$ denotes the matrix element of the extended operator between energy eigenvectors. This must hold throughout the interval, even if the decoder can change with time.

Assume the energies are simple, all ordered nonzero gaps are distinct, and one such $A$ has every off-diagonal entry nonzero. Distinct frequencies are linearly independent on any open interval. Differentiate at an interior point to get a Vandermonde system. Hence $\bar y_i x_j=0$ whenever $i\ne j$. Pick any occupied line of $x$. It is now the only possible line of $y$, and conversely. The inputs lie on the same ray. That contradicts distinguishability. Mixed preparations cannot help, since each nonzero pure component has output support inside the output support of its mixture.

These spectral conditions hold generically in the connected qubit graphs treated in *What One Bit Forces*. There, generic means outside a proper real algebraic exceptional set among the allowed one-site and edge coefficients. Symmetries can put a particular device inside that exception.

## How fifty bits slip through

Set $D=2^n$. We will choose $L$ groups of $r$ energy eigenvectors each, with $Lr\le D$. The message is the group. The machine can move within its group for as long as it likes. It need never take a message across a group boundary.

Suppose $j$ groups have been assigned. For each possible missing site $e$ let $P_e$ project onto the span of the earlier groups' supports after loss of that site. One pure state contributes rank at most two because the missing site is a qubit. Thus $\operatorname{rank}P_e\le 2jr$. For an unused energy vector $v$ define its score by

$$
s(v)=\sum_e \langle v|P_e\otimes I_e|v\rangle.
$$

We can afford a poor bound on individual scores if we know the total. Sum over a full energy basis. Each term contributes a trace of at most $4jr$, hence the total is at most $4njr$. The $r$ cheapest unused vectors together cost at most $4njr^2/(D-jr)$. Assign them the next label.

For any one erased site, compress its old projector, tensored with identity, to this new group. Its largest eigenvalue is bounded by its trace and therefore by the total score of those $r$ vectors. This step covers arbitrary superpositions within the group. Award the new label the additional orthogonal portion of the enlarged support. A state of the new group can be confused with an earlier group only through the old projection. Later portions are orthogonal to it. Assign leftover space arbitrarily.

The result is one fixed decoder for each missing site. The largest upper bound occurs at the last group,

$$
\Pr(\mathrm{error})\le
\min\left\{1,\frac{4nr^2(L-1)}{2^n-r(L-1)}\right\}.
$$

Put $n=100$, $r=2$, $L=2^{50}$. The fraction is below $1.43\times 10^{-12}$. No genericity was used. The decoder may be enormously expensive, the encoding depends on the box and the promise covers one read. It protects a classical label. The relative phases of a message in superposition across labels are a different service.

<!-- figure access -->

The quantifiers explain why no contradiction arises. The first argument needs only a nonzero overlap, however small. The second lives entirely inside the space between a nonzero overlap and a practically troublesome one. It would be a mistake to equate a zero-error obstruction with a bound on the lifetime of a biological or engineered recorder.

## Lose a time instead of a site

Uncover the site. This time the whole box is available at the end. During storage an extra interaction $C$ turns on once. The delay $u$ and duration $v$ have an input-independent distribution whose support contains an open region inside $0<u<u+v<T$. No other record of the schedule is available. After removing the known final free evolution, the possible operations are

$$
V(u,v)=e^{iuG}e^{ivG}e^{-iv(G+C)}e^{-iuG}.
$$

Average the output density matrices over this schedule. Can *any* pair of preparations still be perfectly distinguished?

**One-contact theorem, in the stated model.** Fix any connected graph on $n\ge7$ qubits. For generic $G$ with arbitrary one-site terms and pair terms along that graph, the answer is yes precisely when

$$
 C=aG+bI,\quad a,b\in\mathbb R .
$$

Here $C$ is Hermitian and may contain one-site and two-site terms on **any** pairs, even those absent from $G$, and a scalar. The same generic $G$ works for all these choices. Someone who knows the entire box can design the contact afterward. That freedom is what makes the conclusion restrictive.

If $C$ has the stated form, any two energy eigenlines retain their labels. The phases can change. The converse turns a question about a bit into a question about which matrix entries can vanish.

## Why the neighbors matter

Take the linear span of the possible $V(u,v)$. A functional that vanishes on the open set vanishes everywhere by real analyticity. It also vanishes on derivatives. Thus the span contains the identity and

$$
 i\partial_v V(u,0)=e^{iuG}Ce^{-iuG}.
$$

Resolve the distinct nonzero gaps as before. Every nonzero off-diagonal entry $C_{ij}$ puts the individual matrix unit $|i\rangle\langle j|$ in the span. This argument uses the derivative to identify a space of matrices. It never requires the experimenter to produce a pulse of zero duration.

Draw an edge between energy lines $j$ and $i$ whenever $C_{ij}\ne0$ and $i\ne j$. If an input $\rho$ has $\rho_{jj}>0$, every neighbor of $j$ lies in the support of the averaged output. Indeed, a vector in its kernel is orthogonal to the image of every $V\sqrt\rho$ on the support of the timing law, by positivity and continuity. It must then be orthogonal to the image of $|i\rangle\langle j|\sqrt\rho$. The latter image is exactly line $i$.

Pick one occupied line from each input. A common neighbor puts a nonzero direction in both output supports. Perfect decoding is impossible. If we picked the same line twice, one neighbor of that line suffices.

**Where the hard proof sits.** The spectral theorem in §10 of *What One Bit Forces* uses two distinct centers and $q_n=3n^2-n-22$ other energy lines. Assign each of these targets to either center. If both directed entries between each target and its assigned center vanish, the contact is in the span of $I,G$. For a Hermitian contact outside that span, fewer than $q_n$ targets can therefore miss either edge. Otherwise assign each target to a missing edge. Any two centers have at least $2^n-1-q_n$ common neighbors. At seven sites that is nine. Taking an arbitrary second center also handles two inputs with the same chosen line.

The computer checks exact rank witnesses on the eleven seven-vertex trees. Continuation of energy labels and induction by adding a leaf carry the result to generic coefficients and larger networks. Those steps require the proof in §§11–19.

<!-- turn -->

## What it costs to remove the schedule

Could an autonomous test make a similar comparison? *The Cost of Returning Ready* uses an auxiliary cursor. In live dimension $D$, prepare $4D^2+2$ disjoint paths with $D^2$ sites apiece. The cursor starts at their origins with equal weights, independent of the message. Let it move under one Hamiltonian

$$
 I\otimes G+A\otimes I+B\otimes C .
$$

Here $A$ carries site energies and nearest-neighbor hops, and $B$ modulates hops. Discard the cursor at the read. Theorem 18 says that for almost every such design in an open bounded parameter box, simultaneously for all Hermitian $G,C$ of that dimension and all positive observation times, a perfect bit survives precisely when $G,C$ have a common nontrivial reducing subspace. This means that both matrices preserve that subspace and its orthogonal complement.

One direction is visible. Prepare one message on each side of the split. No term moves the live material across it. The other direction needs the full rank argument of §§32O–Q. A separate mechanism now supplies the timing uncertainty. The auxiliary space costs order $D^4$, exponential in the number of live qubits. A hop controlled by a two-site contact can also require a three-site interaction in the enlarged system.

For the generic pairwise network above, a common subspace must be spanned by energy lines since $G$ has simple spectrum. A nontrivial split would disconnect the neighbor graph. Hence the spectral result again forces $C=aG+bI$. This combines two conditional results with different jobs. The cursor finds a split. The network theorem says which contacts can leave one.

One last check returns us to the force in Chapter 13. A probe completely insensitive to the live material has $a=0$. It passes. Moreover, a handle that merely rotates the entire generator by a unitary has first variation a commutator, with zero diagonal on every energy line. The equation $aE_i+b=0$ at two distinct energies then forces $a=b=0$. A physical, nonzero response needs a mechanism that survives this objection. The algebraic shape of an allowed contact does not supply one.

## Evidence and further reading

*What One Bit Forces*, §§2–8 and 10–23, gives the two readout questions, computer-assisted spectral argument and uniform approximation results. Sections 31–33 discuss internal translations. The finite certificates in the companion check integer ranks and coverage. *The Cost of Returning Ready*, §§32N–T, gives the autonomous test. These are manuscript results. The next chapter identifies the parts of a different return experiment checked in Lean.

# The experiment that chooses its own input

The reader at the door could try a switch. The observers in the last few chapters could prepare sets of states, change prices and ask for particular measurements. Where did all that freedom come from?

Try removing most of it. A packet enters once. Each lap carries part of its amplitude back to the entrance and the rest away. We can ask how much of the apparatus the returning packet tests without supplying any other input.

## One entrance, two routes

Let $U,V$ be linear isometries on one real or complex inner product space. Split a unit input $\psi$ equally between two routes, then recombine them. Send the sum back and the difference out. In the normalization of two balanced splitters, the maps to the two ports are

$$
K=(U+V)/2,\qquad L=(U-V)/2 .
$$

For the horizon under study the escaped parts never return. Each occupies a separate outgoing mode. There is no instruction to read out the difference port after each lap. The accumulated loss after $N$ returns is

$$
p_N=1-\|K^N\psi\|^2
   =\sum_{k=0}^{N-1}\|LK^k\psi\|^2 .
$$

Indeed the parallelogram identity gives $\|Kx\|^2+\|Lx\|^2=\|x\|^2$. Subtract consecutive squared norms and sum. Every term is nonnegative.

If no amplitude escapes, $L$ kills every arriving packet. Since $K+L=U$, that packet's next state is precisely what the first route would have produced alone. Induction replaces the unknown trajectory $K^k\psi$ by the known orbit $U^k\psi$. The converse follows by the same induction. Linearity now gives

$$
p_N=0\quad\Longleftrightarrow\quad
U=V\ \text{on}\ \operatorname{span}\{\psi,U\psi,\ldots,U^{N-1}\psi\}
\quad(N\geq1).
$$

**Try it with three positions.** Let $U$ cycle the basis $e_1,e_2,e_3$. Let $V$ agree on $e_1,e_2$ and send $e_3$ to $-e_1$. Enter at $e_1$. Two successful returns leave a completely wrong answer about the third. On that return all the amplitude goes out.

<!-- figure returns -->

A single initial state whose first $D$ iterates span a $D$-dimensional space tests equality everywhere after $D$ lossless laps. With $U=I$ and the same input, a sign change on $e_3$ can remain hidden forever. The number of trials by itself tells us very little. The relevant resource is the set of directions those trials visit.

## What a nearly perfect return buys

Write $a_k=K^k\psi$, $b_k=U^k\psi$. By isometry the discrepancy at step $k+1$ is at most the discrepancy at step $k$ plus $\|La_k\|$. Starting at zero and applying Cauchy–Schwarz gives $\|a_k-b_k\|^2\le k p_N$ for $k\le N$. Hence

$$
\sum_{k<N}\|a_k-b_k\|^2\le \tfrac12 N(N-1)p_N .
$$

In finite dimension stack the columns into matrices $A=[a_k]$ and $B=[b_k]$, $0\le k<N$. Suppose $BB^\dagger$ has smallest eigenvalue $\lambda>0$. The reverse triangle inequality applied to the adjoints gives

$$
\|A^\dagger x\|\ge
(\sqrt\lambda-\sqrt{N(N-1)p_N/2})\|x\|.
$$

We used the summed square bound to control the operator norm by the Frobenius norm. If the parenthesis is positive, apply the inequality to each conjugated row of $U-V$. Since $\|(U-V)A\|_F^2=4p_N$, we obtain

$$
\|U-V\|_F\le
\frac{2\sqrt{p_N}}{\sqrt\lambda-\sqrt{N(N-1)p_N/2}} .
$$

An exact spanning condition can hide directions that are almost never visited. The denominator tells us when the argument loses all power. A machine can return reliably and still give a useless accuracy certificate.

## A failure light that never comes on

The balanced comparison needs space for lost packets. Consider a different device with no clearing of a record. A binary flag divides a closed finite system into a ready sector and a failed sector. Its fixed Hamiltonian is

$$
\mathbb H=\begin{pmatrix}G&A^\dagger\\ A&B\end{pmatrix}.
$$

Here $A$ couples ready to failed. Start entirely ready in $\psi$. Suppose the failed sector has exactly zero population throughout some open interval. Every failed amplitude is analytic in time, so it vanishes identically. The ready equation then gives $x(t)=e^{-itG}\psi$. The failed equation gives $A x(t)=0$. Resolve the distinct frequencies. The contact kills each occupied energy projection of $\psi$.

Now use the generic network from Chapter 14. If $A$ is Hermitian up to a common phase and has at most two-site terms on the live qubits, even one dark energy line means that the corresponding Hermitian operator shares that line with $G$. It must be affine in $G$. Killing two lines of different energies forces both coefficients to vanish. An evolving superposition that keeps the flag exactly dark therefore rules out any such nonzero coupling.

If the entire enlarged Hamiltonian is pairwise, an off-diagonal term that flips the flag has only one live site left to act on. The resulting $A$ can be complex. The separate one-site image condition in the spectral proof says evaluation on an energy line is injective for that operator class. Then one dark line suffices. The failed block may still have entirely different dynamics. Only transfer between the blocks is excluded.

## The penalty for a small leak

Assume $G$ has a simple spectrum with minimum gap $\delta>0$, and $\mathbb H$ has spectral width $W$. Put $m=\min_i\|Ae_i\|$ on the normalized ready energy lines. For a normalized total eigenvector $(x,y)$ of energy $z$, choose the nearest ready energy $E_i$. Every other ready energy lies at least $\delta/2$ from $z$. The two block equations give

$$
\|x_\perp\|\le 2\|A\|\,\|y\|/\delta,\qquad
\|Ax\|\le W\|y\|,
$$

where $x=x_i e_i+x_\perp$. The second inequality uses the fact that the compression $B$ has numerical range inside the total spectral interval. Now $m|x_i|\le\|Ax\|+\|A\|\|x_\perp\|$. Add $m\|x_\perp\|$ and use $m\le\|A\|$. We obtain

$$
m\|x\|\le (W+4\|A\|^2/\delta)\|y\|.
$$

Square and use normalization. In the infinite-time average, distinct total energies dephase. Keep each degenerate eigenspace intact. Every normalized occupied projection obeys the bound, so the weighted average does too,

$$
\overline{p_{\rm fail}}\ \geq\
\frac{m^2}{m^2+(W+4\|A\|^2/\delta)^2}.
$$

This permits a very weak conclusion for a small gap, a nearly dark line or a badly detuned flag. Occupancy is also different from permanent death. A powered machine could tolerate excursions and repair them. The theorem never stipulated what the machine must do when the light comes on.

## Can the packet select its own reference?

So far a packet could have been born entirely inside a convenient small sector. A final calculation shows what changes if the material itself mixes. We need a fresh model and one important restriction on how the return is built.

Represent a pair of carriers by a $d$ by $r$ matrix $X$ of joint amplitudes with $\operatorname{tr}(XX^\dagger)=1$. An emitter splits the first carrier into messages $j$ by matrices $A_j$. A receiver accepts a coherent combination specified by matrices $B_j$ on the second. Use the convention

$$
\sum_j A_j^\dagger A_j=I_d,\qquad
\sum_j B_j^\dagger B_j=I_r,\qquad
K(X)=\sum_j A_j X B_j .
$$

Stack the matrices $A_jX$ horizontally into $Y$ and the $B_j$ vertically into an isometry $B$. Then $K(X)=YB$ and $\|Y\|_F=\|X\|_F$. Right multiplication by $B$ retains the part of each row in the accepted space. In squared norm the exact loss is $\|Y(I-BB^\dagger)\|_F^2$.

**Check the adjoint.** It is easy to put a dagger on the last $B_j$ while keeping the normalization above. That would allow probability to grow. Take $A_j=B_j=|0\rangle\langle j|$ for $j=0,1$ and $X=I/\sqrt2$. Both normalization sums are identity. The incorrectly oriented update returns $\sqrt2|0\rangle\langle0|$, whose squared norm is two. To write the update with $B_j^\dagger$ instead, one must reverse the receiver normalization as well. This elementary test caught an error in an earlier formulation.

Suppose there is a persistent mode $K(X)=zX$ with $|z|=1$. Zero loss forces $Y=YBB^\dagger=zXB^\dagger$. Read one block at a time,

$$
 A_jX=zX B_j^\dagger .
$$

Multiply by the adjoint and sum. The marginal $\rho=XX^\dagger$ is stationary under the free emission channel $\mathcal E(S)=\sum_j A_j S A_j^\dagger$. If this channel mixes to a unique full-rank state, $\rho$ has rank $d$. A receiver of dimension $r<d$ cannot support the mode.

For $r=d$ write $X=\sqrt\rho\,W$ with $W$ unitary. Rearranging the same equality gives

$$
 W B_j W^\dagger=z\sqrt\rho\, A_j^\dagger\rho^{-1/2}.
$$

The right side, apart from a common phase, is the stationary reverse of the emitter. Its normalization follows by summing the products of adjoints with the operators and using $\mathcal E(\rho)=\rho$. Thus the matched receiver is forced on the persistent mode, up to the choice of frame. If $\rho=I/d$, the mode is maximally entangled. With unequal stationary weights the weights of the entangled pair follow them exactly.

## What if nothing prepared that mode?

Suppose the two sides match as above. Every input matrix can now be written $ZX$ since $X$ is invertible. Substitution gives

$$
 K^N(ZX)=z^N\mathcal E^N(Z\rho)\rho^{-1/2}W .
$$

If the free channel mixes so that $\mathcal E^N(S)\to\rho\operatorname{tr}S$, the returned vector, up to phase, tends to $X\operatorname{tr}(Z\rho)$. Its success probability tends to $|\operatorname{tr}(X^\dagger ZX)|^2$. Conditional on survival, a product input with nonzero overlap approaches the same joint ray. The many discarded outcomes count. An orthogonal input receives no such guarantee.

This gives us a useful test on a selected pair. Let a disturbance on the first half have operators $D_l$ with $\sum_l D_l^\dagger D_l=I$. Apply it once, then allow the unaltered return to run. Sum the asymptotic surviving weights for the alternatives $D_lX$. The answer is

$$
 \sum_l|\operatorname{tr}(\rho D_l)|^2 .
$$

This is the entanglement fidelity. For one small unitary $e^{-is^2R}$ with Hermitian $R$, expansion of the trace gives a loss of $s^4[\operatorname{tr}(\rho R^2)-(\operatorname{tr}\rho R)^2]+O(s^8)$. Odd powers of $s^2$ cancel in the absolute square. Full rank makes the variance vanish only for scalar $R$. One selected pair can detect every nontrivial infinitesimal change of this kind. It cannot see a common phase.

## A guarantee over a finite run

A persistent eigenmode is a strong demand. Suppose instead that a pure joint packet makes $N$ attempts with positive total survival $s_N$. Write $s_0=1$, let $Y_t$ now denote the normalized first marginal after $t$ successful returns, and put $d_t=\tfrac12\|Y_t-\rho\|_1$. Suppose $\mathcal E^h$ contracts trace distance by a factor $c<1$ for an integer $h\ge1$.

The emitted vector and its normalized projection onto the accepted space have overlap $\sqrt{s_{t+1}/s_t}$. Tracing out the receiving side cannot increase the distance. Put $\eta_t=\sqrt{1-s_{t+1}/s_t}$. Then $Y_{t+1}$ is within $\eta_t$ of $\mathcal E(Y_t)$, and $\sum_{t<N}\eta_t^2\le-\log s_N$. Here the logarithm is natural. Iterating for $h$ steps gives

$$
 d_{t+h}\le c d_t+\sum_{j=0}^{h-1}\eta_{t+j}.
$$

Take the Euclidean norm of the sequence through time $N-1$. The initial $h$ entries cost at most $\sqrt h$. The remaining entries are bounded by a shifted copy with factor $c$ and $h$ shifted copies of the errors. The triangle inequality gives

$$
(1-c)\left(\sum_{t<N}d_t^2\right)^{1/2}
\le\sqrt h+h\sqrt{-\log s_N}.
$$

A pure pair with receiver dimension $r<d$ has first marginal of rank at most $r$. Test its support. It has probability one there, whereas $\rho$ assigns at most the sum of its largest $r$ eigenvalues. Write $\tau$ for the remaining mass. Then $d_t\ge\tau$ on every successful round. Consequently

$$
s_N\le\exp\left[-\left(
\frac{\max\{0,(1-c)\sqrt N\,\tau-\sqrt h\}}{h}
\right)^2\right].
$$

A small receiver faces a survival cost even without a specified test input. The channel must mix, the lost outputs must stay out, and the retained branch must be pure. A receiver with feedback or access to those outputs has a different problem. The logarithm of survival measures a loss of probability here. No heat cost has been assigned to it.

## Back at the door

A lamp told us everything we needed until someone asked about the next switch. In the last experiment, nobody handed the device a question. The test was whether any amplitude made it back. The routes themselves selected which differences would be costly. Once the free emission mixed the carrier, a receiver that could maintain one persistent mode had to reproduce a particular reverse operation.

The strongest conclusion is local to the mechanism. We know which features of it forced a large enough memory and which trials could expose a mismatch. We still need an account of why a self-maintaining device should face those trials, preserve that much information and couple to the same conservative generator that controls the geometry. That is a place to look for a counterexample as carefully as for a construction.

## Evidence and further reading

The shared Lean module **Observer.ReturnLoss** proves the telescope, the orbit and span criteria, and the summed squared discrepancy. The last singular-value estimate is derived on the page. **Observer.DarkPort** checks the mode and weighted average inequalities under explicit block, gap and dephasing hypotheses, plus the two-energy algebra for an affine coupling. The spectral input is in *What One Bit Forces*, §§10–19. **Observer.Receiver** proves the projection loss, the block relations, stationarity, the matched receiver and finite iterates under the stated factorization hypotheses. Its **wrong_adjoint** theorem also checks the failed convention. Mixing, the asymptotic fidelity and the finite-survival estimate are derived here and remain outside the formal proof.
