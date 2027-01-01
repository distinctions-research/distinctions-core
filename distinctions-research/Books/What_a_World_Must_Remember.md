# The question at the door

On your way out of a house, you glance at the lamp by the door. It is on.

Someone calls after you. “If I flip the switch in the first room, will the light go out?”

You know how the house is wired. There is a switch in each of two rooms, and either one, in the up position, is enough to light the lamp. You have seen neither switch. The one thing you did see, a moment ago and quite clearly, leaves the question open.

What would you have had to notice on your way through the house?

We can turn this small difficulty into an experiment. Imagine two houses that fit the same report. Let someone in each house follow the same instructions. Watch for the first moment when the answers differ.

By Chapter 11 the report will contain the probability law of an entire recorded history, down to the route of each transition and the heat exchanged along the way. Even that much knowledge will leave us in the doorway. Two machines agree on the law of every record we have taken. Apply the same small load to both and their responses differ by a factor of four.

Between the lamp and those machines lies a change in the role of the observer. Here at the door we are free to ask for a better report. A few chapters from now the reader will have to build a memory, pay for its mistakes and stay alive long enough to use what it knows.

## How to read the argument

In a difficult calculation, keep hold of the two situations the apparatus must tell apart. Often the crucial step is to find something it can do in one situation that would fail in the other. Once you can see that step, the coefficients have a purpose.

Chapters 1 to 3 begin with finite sets and probabilities. The harder examples use linear algebra and a bound on the growth of algebraic curves. Chapters 4 and 5 put the reader inside the experiment. Chapters 6 to 8 ask what shape a physical memory can have if it must take part in reversible operations.

Once there are two readers in different places, we can ask when one will hear from the other. Chapters 9 and 10 follow a signal. Chapters 11 to 13 ask how much a record can tell us about geometry and what it would take for the record to influence geometry in return. In the last two chapters we give up much of our control over the experiment. The apparatus will decide, by its own motion, which inputs ever reach the test.

The questions travel farther than any one proof. Each time the apparatus changes, watch for the new assumption. The notes at the end of each chapter distinguish calculations you can repeat here, arguments developed in the papers and individual statements checked in Lean. Even a fully checked implication leaves us the experimental task of finding out whether a physical memory meets its hypotheses.

The companion book, *How the Question Changed*, follows the investigation in the order that makes its surprises easiest to see.

## Three results worth the climb

**A longer life.** A reader with twelve units of reserve can survive 443 encounters on average under its best time-homogeneous policy if the reserve is its only memory. Give it a single sign to remember how its sensor is wired and the mean rises to 1,594,295. Rewire the sensor independently at each encounter and the advantage disappears. What lasted long enough to make that bit valuable?

**A missing disk.** An interval, a disk and a three-dimensional ball can each hold two perfectly distinguishable messages. Ask a memory to register a choice reversibly while leaving even a faint distinction on the original wire. Under the composition and symmetry assumptions of Chapters 6 and 7, the interval and the ball survive. The disk drops out.

**A word worth fifty bits.** Hide one site of the generic network in Chapter 14. No fixed code can keep a single bit perfectly readable throughout a time interval. In the same model a network of a hundred sites can carry fifty bits with a worst-case probability of error below two parts in a trillion for a single read. The word to watch is *perfectly*.

## How the questions connect

<!-- figure routes -->

Follow either path down the page. At Chapter 8 we supply a quantum pair. At Chapter 13 we ask whether two measurements could belong to one law. Chapters 14 and 15 take us back to the smallest possible sign of disagreement, a little light escaping from a path that ought to have brought it home.

# Before you flip the switch

Call back to the person inside the house. There is still time to ask about one switch. Which would you choose?

Write the two settings in room order, with $1$ for up. The light you saw rules out $00$. Follow the remaining three settings through a flip of the first switch.

<!-- figure switch -->

In $10$ the light will go out. In $01$ and $11$ it will stay on. A glance at the *other* switch would have told you which outcome to expect. If it was up, you could have walked straight past the first switch without looking at it at all.

Suppose a friend can inspect both switches just once and leave you a message. You must be able to report the light now and after any number of flips in the first room, without looking again. This time your friend must also allow for the possibility of finding the house dark.

If the second switch is up, one word will suffice for both $01$ and $11$. Call it *safe*. The lamp will stay on through every action you can take. When the second switch is down, call $00$ *dark* and $10$ *precarious*. Darkness is immediately visible. To distinguish precarious from safe, it takes one flip.

These **three messages** suffice for a lifetime of questions. Each flip exchanges dark and precarious, leaving safe alone. You can update the message yourself. And since each pair of messages gives different answers either now or after one flip, no two can be merged.

Give yourself permission to flip the second switch as well. The very first use of that permission takes $01$ to darkness and $11$ to light. Safe has split in two. Indeed, choose any two different settings and make the flips that take the first to $00$. Each flip is invertible, so the second must end somewhere else. You now need four messages. We can count the cost of a new permission before anyone has exercised it.

## A test for an honest summary

What made a word like *safe* sufficient? Let $X$ be the set of possible situations, $f(x)$ the answer you owe in situation $x$, and $q(x)$ the message you keep. A decoder $d$ must satisfy

$$
f(x)=d(q(x)).
$$

We can decide whether the task is possible before designing the decoder.

**Factorization criterion.** A decoder on the messages that occur exists exactly when

$$
q(x)=q(y)\quad\Longrightarrow\quad f(x)=f(y).
$$

For necessity, apply the decoder to the common message. For sufficiency, take any message that occurs and return the answer from any situation that produces it. The implication guarantees a unique answer. Defining the decoder only on the messages that occur covers even the case in which there are no situations and no available answers.

The criterion lets us rule out every decoder at once. The settings $10$ and $01$ earn the same report, *on*, and require different predictions for the next flip. Someone given only that report could spend a century on the calculation and still have no way to tell which prediction to make.

We will call a pair of alternatives a *distinction* for an observer when some test available to that observer separates them. A relay that chooses between two continuations can serve as an observer in precisely this sense.

## Give tomorrow's question a name

Imagine giving your friend a sheet of paper with a column for each experiment you might ever perform. The first column asks for the lamp as it is. The next asks for the lamp after one flip. All the other columns together will teach you nothing further about this lamp if you can flip only the first switch. Two flips bring you back to the beginning.

In general let $U$ be the actions available to you. Each action $u$ takes a situation $x$ to $T_u x$. A finite word $w$ of actions, read from left to right, takes it to $T_w x$. The empty word leaves it alone. The entire row of answers for $x$ is the function

$$
R_x(w)=f(T_w x).
$$

Write $x\sim y$ when the two rows agree in every column. The rows may be infinitely long. We need only ask which ones are equal.

**The smallest stable description.** The classes of $\sim$ give a machine that reports $f$ and updates under every action. Any deterministic summary that can do both exactly must distinguish different classes.

The column for the empty word gives the present answer for each class. To see how to update, retain just the columns whose words begin with $u$ and strike off that first letter. What remains of the row for $x$ is precisely the row for $T_ux$. Equal rows remain equal under this operation. Thus

$$
[x]\ \longmapsto\ [T_ux]
$$

defines a unique next class. Conversely, start a deterministic machine twice in the same summary state and give it the same sequence of actions. At every step it reports the same answer on both runs. If it is always correct, the situations it summarized must have agreed in every column. This proves minimality.

The argument is familiar from the minimization of deterministic automata. Here it suggests how to describe an object to an observer. Give its responses to all the interactions the observer can perform. Two physical devices with the same row are interchangeable for that purpose. A technician who can time the responses, inspect the wiring or measure a servicing cost has acquired new columns in the table.

## How to construct the classes

For a finite list of settings and actions we can find the classes without ever drawing that infinite table. Put all the lit settings in one pile and the dark settings in another. For each setting, list the piles reached by its possible actions, in the same order throughout. Split each pile according to those lists and repeat.

After the initial sorting the settings in a pile agree on experiments of length zero. After one split they agree through length one. Each round adds one possible first action to every experiment already covered. By induction, after $k$ rounds the piles express agreement on all words of length at most $k$.

A genuine split increases the number of nonempty piles. For finite $X$ there can be at most as many piles as situations. As soon as a round leaves the piles unchanged, they admit exact updates. By minimality all the differences a longer experiment might uncover are already visible.

There is a gift in the construction. Each time two settings part company we can write down an experiment that shows why. Take the action leading to different piles, then follow the experiment that separated those piles earlier. For the two kinds of light one letter suffices. Other machines can keep their difference hidden through a long succession of moves.

## A useful trap

Did the second switch actually cost us any storage? Three messages fit in a field of two binary digits. So do four.

Put three lamps in the house. They have independent settings, and you can operate and read each separately. With one switch per lamp under your control, all $3^3=27$ combinations of messages can occur. Any two combinations differ at some lamp, where at most one flip will tell them apart. Five binary digits suffice to encode the house. Give yourself both switches for each lamp and there are $4^3=64$ combinations. Now you need six digits.

The same argument for $n$ lamps gives $3^n$ messages and $\lceil n\log_2 3\rceil$ bits in a common fixed-length field, rising to $2n$ bits with both switches. The price of another distinction depends on how we buy storage.

Our saving relied on one reader being able to consult the whole record. What happens when different people hold different pieces of the evidence? Could we send them a single bit and have each learn something different from it?

## Evidence and further reading

The first six sections of *What can a distinction do?* give the finite framework. The earlier Lean project, module *Observers*, contains the factorization and stability statements under the names **factor_iff**, **future_stable** and **future_coarsest**. The switch calculation is an illustration developed here. The deterministic argument belongs to the classical tradition of equivalence by continuations, including the work of Moore, Myhill and Nerode. The model needs a new specification when answers can be noisy, a mistake has a price or only one future distribution matters.

# The last bit

Ada receives a public message and learns Ben's private bit. Ben hears exactly the same message and learns one of Ada's. The sender has spent a single bit. Where did the second answer come from?

Consider the two jobs separately. In the first Ada holds $a$ and wants $a+b$. Ben holds $b$ and need only report it. Throughout this chapter we add bits by exclusive or, so a bit added to itself vanishes. A sender who sees both inputs can simply announce $b$. At least one public bit is necessary. Hold $a$ fixed and change $b$. Ada's private evidence remains the same while her answer changes.

In the second job Ada holds $c$ and needs $c$, while Ben holds $d$ and needs $c+d$. By the same reasoning the price is one bit.

Now give each reader both jobs. Let the sender announce $b+c$. Ada adds $c$ and obtains $b$. Ben adds $b$ and obtains $c$. Each reader already held the key to the difficult question, in the very job that had seemed too easy to matter.

## Where the saving lives

We allow the sender to see the entire batch throughout. What varies is the reach of a reader. In a **separate read**, each answer may depend on the public message and the reader's private data for that job. In a **pooled read**, it may depend on the reader's private data for all the jobs. The price is the fewest bits in a fixed-length public message that guarantees every answer on every input. The sender and readers may use nonlinear rules.

To count what one message can buy, imagine writing it down in advance. That fixes a local rule for every answer. Call the inputs on which *all* these rules give the right answers the success set of the message. A sender with $k$ bits has at most $2^k$ such sets. They must cover the entire input space, though they may overlap. Wherever several messages work, the sender may choose among them.

Return to Ada and Ben. Fix $a,d$ and let $b,c$ vary. Under separate reads, any given message fixes Ada's answer on the first job and Ben's on the second. Those answers determine $b$ and $c$. Each message can cover only one of four possibilities, so two bits are necessary. Even a sender with sight of all four inputs cannot make up for the readers' inability to consult their other jobs.

For binary linear requests with disjoint private input sets within each job, the pooled price is at least half the separate price. Ada and Ben attain this saving exactly. Repeating a single task with unchanged ownership gives a different result. Whenever communication is necessary, the pooled price stays a strictly larger fraction than one half, even in the limit. The gap can depend on the task.

Let us find the exact price of one repeated task. To decide whether we can save the last bit, we will have to ask how many words an alphabet can arrange in threes.

## Four readers and eight bits

Four readers each hold one entry of the column $x=(a,b,c,d)^{\mathsf T}$. In order, they want the four coordinates of $Jx$, where

$$
J=\begin{pmatrix}
1&1&1&1\\
1&1&1&0\\
1&0&1&1\\
1&1&0&1
\end{pmatrix}.
$$

Broadcast $a+c,\ a+d,\ a+b$. Their sum is the first answer, since three copies of $a$ add to $a$. Each remaining reader adds a private bit to the corresponding broadcast bit. Three bits suffice.

Take two copies $x,y$. Each reader now holds two bits, one from each column. Instead of broadcasting six bits, send the four-bit column $M=Jx+y$. Multiplication over the binary field gives $J^2=J+I$, where $I$ is the identity. Hence

$$
Jx=M+y,\qquad Jy=JM+M+x+y.
$$

The first equation is easy to use. Each reader knows its own coordinate of $y$. The second takes a little more care. Anyone can compute $JM$ from the broadcast alone. Multiplying $M$ by $J$ brings in $J^2x$. The identity turns that term into $Jx+x$, a sum of the answer the reader has just recovered and the private bit the reader started with. The two columns on the right that contain private data are needed only one coordinate at a time.

Write $B_n$ for the pooled price of $n$ copies. Pair the copies and, if one remains, use three bits for it. This gives the upper bound in the exact formula

$$
B_n=
\begin{cases}
2n & n\text{ even},\\
2n+1 & n\text{ odd}.
\end{cases}
$$

What prevents a more ingenious code from distributing the cost of the unpaired copy among all the others?

## What equality forces

Gather the $n$ bits of each reader into a word. Now $a,b,c,d$ belong to $G=\mathbb F_2^n$. Hold the public message fixed and write $A,B,C,D$ for the four answer functions. Every successful tuple satisfies

$$
\begin{aligned}
 A(a)&=a+b+c+d, & B(b)&=a+b+c,\\
 C(c)&=a+c+d,   & D(d)&=a+b+d.
\end{aligned}
$$

Choose $a$ and $b$. The second equation determines $c$, then the first determines $d$. One message therefore covers at most $|G|^2$ of the $|G|^4$ possible inputs. This already costs us $2n$ bits.

Suppose those $2n$ bits suffice. With exactly enough room to cover every input once, each message must succeed on **every** pair $a,b$ with exactly one completion $c,d$. We can examine one such message in isolation.

First shift the origin to a successful tuple. Add that tuple coordinate by coordinate to the input and add its four answers to the corresponding outputs. For example, if the first coordinate was $a_0$, the translated decoder is $A'(a)=A(a+a_0)+A(a_0)$. The requests are linear, so their equations are preserved. The translated functions all take zero to zero. We drop the primes.

Put $F(b)=b+B(b)$. The unique successful completion is

$$
 c=a+F(b),\qquad d=A(a)+B(b).
$$

Substitute these values into the last two equations to obtain

$$
\begin{aligned}
 C(a+F(b))&=b+A(a),\\
 D(A(a)+B(b))&=a+F(b)+A(a).
\end{aligned}
$$

Only now do we use the full force of equality in the counting bound. We may set either input to zero while letting the other range over *every* word. In the first equation, $b=0$ gives $C=A$. Taking $a=0$ then gives $A(F(b))=b$. The alphabet is finite, so $F=A^{-1}$.

In the second equation, $b=0$ gives $D(A(a))=a+A(a)$. As $A(a)$ runs over all words $u$, we learn that $D(u)=F(u)+u=B(u)$. Finally take $a=0$. The second equation has become a rule for iterating a single reader's decoder,

$$
 B(B(b))=F(b)=b+B(b).
$$

Applying the identity with $B(b)$ in place of $b$ gives $B(B(B(b)))=b$. A fixed word would have to satisfy $b=b+b$. Only zero qualifies. Every other word belongs to a cycle of length three.

There are $2^n-1$ nonzero words. Since $2$ is congruent to $-1$ modulo three, we can divide these words into triples only for even $n$. For odd $n$ the extra bit is unavoidable. In particular one copy costs three.

We still owe the price of separate reads, where the sender may combine copies at will. On a single bit every Boolean function is affine. At a fixed message the successful inputs to one copy therefore solve affine equations. A nonempty solution set has size a power of two. Counting allowed four solutions, but even one message with four successes would force the impossible cycles just found for $n=1$. At most two solutions remain. Under separate reads the success set for a fixed message is a product over the copies, covering at most $2^n$ inputs out of $2^{4n}$. The price is exactly $3n$ bits.

## What a rate forgets

A catalogue listing only $\lim B_n/n$ would quote two bits per copy. A customer ordering three copies needs seven. In another construction, with 201 readers and a different request matrix, the exact bill is $117n+1$ for every positive $n$. The price per copy comes arbitrarily close to 117. No customer can place an order at that price.

The lengths at which a linear lower bound is attained obey a simple rule. If separate protocols attain it at lengths $m$ and $n$, running them side by side attains it at $m+n$. For our four readers these lengths are the positive even numbers. For the 201 readers the set is empty. A limiting rate has no place to record which orders can actually be filled.

What would we learn by keeping the entire curve of rates as the mix of jobs varies? And what if a customer were willing to accept an occasional mistake to save the last bit?

<!-- turn -->

## Can a curve remember the missing structure?

Take two prescribed batches $P,Q$ on 102 readers, with $t$ the fraction of batches of type $Q$. The limiting cost per batch in this construction is

$$
2359+1427t+D(t),\qquad D(0)=0.
$$

To see how the curve leaves its tangent at zero, look closely at the small excess $D(t)$. For some positive constants $u,v$ and all sufficiently small positive $t$, the paper proves

$$
u\,\frac{t}{\log_2(1/t)}
\ \le D(t)\le\
v\,\frac{t}{\sqrt{\log_2(1/t)}}.
$$

The upper bound says that $D(t)/t$ tends to zero. Yet by the lower bound, $D(t)/t^{1+\epsilon}$ grows without bound for every $\epsilon>0$. Try any power just a little higher than one and the excess eventually outgrows it. No single leading power fits.

The one-variable semialgebraic growth lemma says that a positive function described near zero by finitely many polynomial equalities and inequalities would have such a leading power. Even this one-parameter curve escapes that description.

The construction begins with four random variables and a proposed list of entropies for their subsets. Different communication tasks test those proposed values from above and below. Up to constant factors, the extra price measures how far the list lies from the closed cone of attainable entropy profiles. A question about the geometry of four random variables has become a feature of a bill anyone can read.

<!-- turn -->

## Does one missing bit matter in practice?

Now let the customer withhold one bit. An exact price tells us that *some* input must fail. The share of such inputs might still become vanishingly small as the order grows.

In an explicit task on 9,111 readers, each row and column of the request matrix contains at most three ones. The exact price is $5467n+1$. Take away the last bit. For independent uniform inputs, the probability that at least one answer is wrong is at least one percent at every positive length $n$, even with arbitrary encoders and decoders. This is a guarantee about the whole audience. It need not be the same reader who pays for the missing bit each time.

At length two we can say more. There is a scheme that gets every answer right half the time. No scheme can succeed more than five times in eight on average. The exact optimum between these bounds remains open.

The proof of the uniform one percent bound rests on stability. For a fixed message, a sufficiently large success set in this construction would give enough triples of words to recover an approximate addition table. The proof repairs the table and extracts a single family of operators. All the required identities must hold for that *same* family, which the construction excludes. A separate repair for each identity would miss the contradiction.

The last bit has now appeared in three different measurements. We can ask what it costs per copy in the limit, whether we can leave it out of a particular order, and how often someone pays for its absence with a wrong answer. Suppose all we could observe were the prices. How many orders would we need to place to learn what the instrument was doing?

## Evidence and further reading

*The last bit of a shared computation*, §§1–2, 5–6, 11.1 and 16, gives the pooling bounds, four-reader problem and 201-reader construction. The direct cycle proof above specializes the exact four-reader argument. The Lean theorem `Distinctions.Batch.attainable_closed` proves the concatenation implication from its stated price hypotheses.

*Composition and the entropy cone*, §§8–10 and 12.1, gives the sparse example and poses the two questions. *What interactions reveal*, §§4–6, supplies the curve argument and the original $2^{-15}$ bound. See *The success probability of a sparse broadcast*, p. 1, for the one percent bound and *A five-eighths bound for two repetitions*, Theorem 1, for length two. These are manuscript arguments. The arithmetic of concatenation alone would establish neither one.

# What rank misses

The instrument accepts an order and quotes the best price for communicating the answers. We can choose the mixture of jobs, read the price exactly and try again. The machinery inside is hidden. How many orders must we place before we can quote every future price ourselves?

We even know the form of the price law. In a construction with eight groups of five readers, the only unknown is a table with 100 rows, one for each job name, and eight columns of signs. Let $U$ be the list of columns, $u_i$ the sign in row $i$ of column $u$, and $p_i$ the fraction of the order bearing name $i$. The price in bits per instance is

$$
 C_U(p)=20+\frac12\sum_{u\in U}\left|\sum_i p_i u_i\right|.
$$

Each column contributes according to how far the order tips the balance between its two signs. The instrument accepts at most four names in any one experiment. Suppose we have to send the entire list of experiments to the laboratory before we see a single price.

## The one mixture we left out

Choose four names. On these four rows put all eight sign patterns with positive product, one pattern per column. Fill the other 96 rows with positive signs. Make a second table in just the same way, using the eight patterns with negative product.

An order missing even one of the four special names earns exactly the same price from both tables. On any three special rows every triple of signs occurs once in each table. The required product fixes the unseen fourth sign. Restricting the rows further preserves this agreement, whatever proportions we choose.

Try the four special names together, in equal shares. In the positive table the all-positive and all-negative columns each contribute one inside the sum. The other six are balanced. The price is 21. In the negative table every column splits three to one, contributing one half. The price is 22.

The laboratory could have chosen any four names for this trick. A fixed panel must cover all sets of four, and an experiment can cover at most one. We need at least

$$
\binom{100}{4}=3{,}921{,}225
$$

experiments. All that work to guard against a difference of one bit.

Let each answer help us choose the next experiment and **792 experiments suffice**. To see how, take one name as a reference. Reversing all the signs in any column preserves every price, so we may orient each column to make the reference sign positive. At first all eight columns look alike. As we learn more rows, sort the columns into classes by the patterns recovered so far.

Suppose five columns still look alike and we are about to learn a new row. If the difference between the numbers of new plus and minus signs within that class is one, we know how the class splits. Three columns acquire a plus and two a minus. We have no need to identify which three. The price ignores column order. The problem at each stage is to measure one such difference for each occupied class.

Take products of signs from rows we already know, including the empty product $1$. On the occupied patterns these products span all real-valued functions. Indeed, for a particular pattern, multiply a factor $(1+s)/2$ for each required plus and $(1-s)/2$ for each required minus, where $s$ is the sign on that row. The result is the indicator of the pattern. Expand it to get a linear combination of products.

Choose a basis of products on the occupied classes. For each basis member, multiply it by the sign in the new row and sum over columns. This correlation is a linear combination of the unknown differences, with the values of the basis member as coefficients. Inverting the basis gives every difference. With at most eight occupied classes, we need at most eight correlations for each of 99 new names.

Will each correlation fit within the four-name limit? Order the products first by degree, then lexicographically. Keep each whose values on the occupied patterns are independent of those already kept. Whenever we keep a product, we must have kept every subproduct. Otherwise write the subproduct as a linear combination of earlier products and multiply by the missing factors. After cancelling squares, all terms on the other side precede the whole product, contradicting our choice. A retained product of degree $h$ therefore brings at least $2^h$ members into the basis. There is room for at most three old names alongside the new one.

Here is how to read the correlation in a single price. Give the new row and all the chosen factors equal weights. If this makes an odd number of names, add the positive reference row at the same weight. For two signs $|a+b|=1+ab$. For four signs $s_1,\ldots,s_4$, counting minus signs gives

$$
2\left|\sum_i s_i\right|=3+\sum_{i<j}s_i s_j-s_1 s_2 s_3 s_4.
$$

Sum over columns, accounting for the equal weights and the price scaling. In the four-sign test every pair of old rows is already known. The lower-degree products involving the new row have been measured earlier, since the basis contains the subproducts. The last term gives the desired correlation.

The freedom to choose a basis for just the patterns that occur is what saves us millions of experiments. It is worth seeing how completely that freedom can lose its value when we change what we ask the instrument to certify.

## An audit with one passing path

This time a learner already has a copy of a table of distinct binary response profiles. It suspects that someone has shuffled the profiles among the sites. Label each site by its old profile $x$. A probe at $x$ asks a Boolean question $f$ about the profile $\pi(x)$ there now, where $\pi$ is the unknown permutation. Our sole task is to detect every change without error.

Follow an adaptive audit on the day nothing changed. We know every answer on this path before the audit begins. Write down the questions and their sites. Any shuffle passing the list would have led the adaptive procedure through exactly the same decisions to the very same verdict. If the audit is correct, the list alone suffices to certify the table.

Thus a fixed list can always match the worst-case cost of an adaptive audit. In the price experiment we had to learn how to answer for whichever table we found. Here only one table deserves to pass, and we know it by heart.

We can read a great deal from the list. Draw an arrow $x\to y$ whenever $x\ne y$ and profile $y$ would pass every test at site $x$. A directed cycle describes a shuffle that escapes detection. Give each site on the cycle the profile it points to, leaving everything else alone. Conversely every undetected nonidentity permutation contains such a cycle.

A finite nonempty graph without directed cycles has a site with no outgoing arrow. Otherwise we could keep following arrows until a site repeated. At that first site the questions isolate the old profile from every other possibility. Remove the site and repeat.

For the remaining set $T$, let $c(x,T)$ be the fewest allowed probes at $x$ that separate $x$ from every other member of $T$. Give it infinite cost if no such probes exist. Write $C(T)$ for the minimum worst-case total. Then

$$
 C(\varnothing)=0,\qquad
 C(T)=\min_{x\in T}\bigl(c(x,T)+C(T\setminus\{x\})\bigr)
$$

for nonempty $T$. Every correct list pays at least the cost of isolating some first site and certifying the rest. Conversely we can choose the cheapest such plan and carry out the isolations in order. The last site costs nothing. Its profile is the only one left.

## Four corners

Take the four profiles $00,01,10,11$. A single probe reads one parity, the sum modulo two of any selection of the bits, with permission to reverse the answer. Every nonconstant parity cuts the square into two pairs. How can the audit get started?

At $11$ check both bits. Once this site has passed, the first bit alone isolates $10$ among the remaining three. The second bit then isolates $01$, leaving $00$. The first site required two probes and the next two at least one apiece. Our four probes are optimal.

Now let the instrument read the product of the two bits in a single probe. Only $11$ gives one. The same audit costs three probes, the least possible since two untouched sites could trade profiles undetected. We have saved a reading by moving one operation inside the instrument.

## Counting independent questions

How well can we predict the bill from the number of independent questions? On a set $S$ of $n$ profiles, let $h(j)$ be the dimension over the binary field of the functions obtained by evaluating polynomials of degree at most $j$ on $S$. The sequence $h(0),h(1),\ldots$ is the rank profile.

Suppose a parity audit spends $r_x$ probes at site $x$. We can turn its list of answers into a single test for agreement with the old profile by multiplying

$$
 P_x(y)=\prod_{f\text{ asked at }x}(1+f(y)+f(x)).
$$

Each factor is one for agreement and zero for disagreement. Thus $P_x$ has degree at most $r_x$. It equals one at $x$ and vanishes on every later site in the elimination order. Put these values into a square array with rows and columns in that order. The diagonal consists of ones and all entries above it vanish. The rows are independent.

Consequently at most $h(j)$ sites cost $j$ probes or fewer. Count one unit for every site that costs more than zero, another for every site that costs more than one, and so on. This gives the rank lower bound

$$
 \sum_{x\in S} r_x\ \ge\ \sum_{j\ge 0}(n-h(j)).
$$

The square has ranks $1,3,4,4,\ldots$, yielding $3+1=4$. Here the count is exact. Yet our argument quietly dropped a condition. Each polynomial in the array had to factor into allowed tests that could all pass at the same site. How much could that condition cost?

## The first extra probe

Consider two tables of 37 eight-bit words. Both have ranks $1,9,37,37,\ldots$, so the parity lower bound gives $36+28=64$ for each.

The first table holds the zero word, the eight words with one bit set and the 28 words with two bits set. At each site check every position where the old word had a one. A passing shuffle leaves every old one in place. Since a permutation preserves the total number of ones, there is nowhere to put a new one. We have an audit for exactly $8+2\cdot28=64$ probes.

In the second table every pair of independent parities gives each of its four possible outcomes at least twice. The proof supplies the table and a complete finite check. No pair of probes can isolate the first site. At least one site must therefore contribute a unit to the count for $j=2$, where the rank bound charged us nothing.

To see what the extra probe buys, write the profiles as integers. At site 79 read the two lowest bits. The words passing both tests are

$$
15,\ 67,\ 79,\ 83,\ 131,\ 139,\ 147,\ 207,\ 215.
$$

Take the parity of the positions with weights $1,4,64,128$. Only 79 gives one. The rest of the verified order uses two probes at each of 27 sites and one at each of eight. The last needs none. The price is $3+54+8=65$.

Allow any quadratic polynomial as one probe. Both tables have full rank at degree two, so every function on either table is available, including each singleton indicator. Both prices fall to 36. Again, two untested sites could always trade places.

<!-- turn -->

## The price of building the question

Imagine equipping the instrument with a stock of products, each formed from two affine functions. We can use the same products at every site. All affine operations and routing are free. How many products must we install to reach 36 readings?

With $b$ products, the space of output functions has dimension at most $9+b$, counting the constant and eight coordinates. At 36 readings, every site except the last gets exactly one probe. Its agreement indicator therefore belongs to this same space, as does the constant one for the last site. The 37 indicators are independent, forcing $b\ge28$. Installing all 28 products of distinct coordinate pairs suffices on both tables.

The instrument maker pays once for the ability to ask a richer question. The auditor saves a little on every visit. Both of them have enjoyed one further privilege throughout the argument. Someone gave them an accurate copy of the old table. What would it take to learn the table and keep it useful while the world changed?

## Evidence and further reading

*How many experiments are enough?*, §§1–3, develops the sign-table construction and reconstruction algorithm. *What rank misses about an audit*, §§1–2 and 5, gives the elimination argument, explicit tables and shared-product bound. Its §4 extends the separation to an unbounded ratio on larger tables, a manuscript result.

In the Lean namespace `Distinctions.Fifty`, see `Adaptive.budget_iff_order`, `Adaptive.recurrence`, `adaptive_prices` and `expected_prices`. The last theorem preserves the two pairs of prices for zero-error randomized audits charged worst-case expected cost. Allowing a positive probability of error changes the problem.

# The bit that keeps a reader alive

A machine has two intake ports. At each encounter, one port adds a unit to its reserve and the other costs a unit. At zero the machine stops for good.

Its sensor can tell the two ports apart perfectly. Somewhere between the sensor and the intake, however, the leads may cross. The machine must use the sensor to find the means to go on using the sensor. If we can give it one bit of memory, what should it remember?

Start with twelve units in a reserve that holds twelve. In the model we are about to study, the best controller with an unchanging rule and only the reserve to remember by lasts 443 encounters on average. A controller that remembers one more sign lasts 1,594,295. The sign describes something the machine can discover about itself in a single encounter.

## What a learned answer needs to bring with it

Before tracing the leads, consider a learner that could afford to make mistakes indefinitely. It had a library of Boolean rules and could spend extra effort searching a larger set of templates. An earlier lesson, $Y$, combined a third input with the first two by exclusive or. The target would add a fourth. When should the learner spend the extra effort?

The experimenter marked the lesson boundary. In the $Y$-only comparison, a distractor replaced an earlier two-input lesson. Each condition reused the same 96 seeds with two families per seed. The extra search could try up to 1,000 templates per eligible step. Allowed to use that budget only before the target, the learner reached 94.50 percent target accuracy. Allowed to use it only on the target, the learner tried more than three times as many extra templates in total and reached 58.46 percent. Raising the latter limit to 30,000 brought the accuracy to 94.00 percent. The rate at which the learner could search mattered.

Something useful had survived the end of the earlier lesson. Could we move it? Train two learners, one with a narrow search and one with the wider search. At the boundary transplant only the arrays of saved rules. Leave the receiving learner's current rule, recent observations and prediction history in place. Give neither learner extra search on the target.

The narrow-search recipient of the wider archive reached 94.51 percent. Now shift the input addresses on the larger stored rules, keeping the number and size of the rules unchanged. Accuracy fell to 50.44 percent. A learner can carry a computation intact into the next lesson and lose almost everything it gained if it no longer knows where to look for the third input.

A later simulation let the learner try to recover the correspondence. In a series of workshops six output positions could rotate together. Each learner inherited a frozen family of hypotheses. One used the original coordinates. A second paid for observations to infer compatible coordinates. A third received the rotation itself.

When the rotation was drawn afresh in each workshop, the three methods used about 872, 455 and 353 probes per fault respectively, averaged over target workshops two through eight. All eventually found every fault. The savings from the old directions largely disappeared when the true directions of variation changed. And an apparently unique fit could mislead. In the rotation experiment all thirteen wrong commitments came from lineages whose training had missed a direction.

Those numbers belong to particular generators. They suggest a question we can settle exactly for the two intake ports. What evidence does a machine need to interpret a measurement it already knows how to make?

## A machine that learns from its own consumption

Label the ports $+1$ and $-1$. At encounter $t$ the good port $X_t$ is a fresh fair sign. The hidden polarity $C_t$ tells us whether the leads are straight or crossed. The machine sees only

$$
Y_t=C_t X_t.
$$

The initial polarity is fair and independent of the controller. After each encounter, whether the machine gained or lost, the polarity stays the same with probability $3/4$ and reverses otherwise. Each such draw is independent. Even if we knew the entire sequence of polarities, the raw sensor readings would still look like independent fair signs. Listening to the sensor alone can never tell the machine how it is wired.

The controller chooses a correction sign $A_t$ and uses port $A_t Y_t$. Write $R_t=+1$ for a gain and $-1$ for a loss. Starting full at capacity $B$, the reserve changes by $R_t$ up to the cap. A gain at the cap leaves it there. Even this outcome is legible, since a loss would have taken the reserve down one step.

Two signs multiply to $+1$ precisely when they agree, and each is its own inverse. Hence

$$
R_t=X_t A_t Y_t=A_t C_t,\qquad C_t=A_t R_t.
$$

The first equality describes what the machine received. The last tells it how the sensor was wired when it made the choice. A controller with a single writable sign $M_t$ can use the rule

$$
A_t=M_t,\qquad M_{t+1}=M_t R_t.
$$

Keep the sign after a gain. Reverse it after a loss. From the second encounter onward the sign holds the previous polarity exactly. In taking what it needs to stay alive, the machine has made a measurement of its own instrument.

## Why an unlimited notebook cannot help

Give a second controller every detail of its history, down to a perfect reading of the previous polarity. It still faces a fresh chance $1/4$ that the wiring has changed. The current sensor report is of no help in predicting that change because the good port is independently fair. Thus the chance of a gain is at most $3/4$ after every history. The one-bit controller attains that bound whenever it survives to act again. At the first encounter everyone has probability $1/2$.

This comparison holds for every survival deadline. To see it, simulate the two machines using the same uniform random number in $[0,1]$ at each step. Give each a gain when the number falls below its own conditional probability of success. Whenever the competitor gains, the one-bit controller gains too. The cap preserves the ordering of their reserves. On every paired run, if the competitor reaches a given date, so does the one-bit controller.

The notebook may contain a million encounters. All the advantage the machine can draw from them is already in its last reading of the leads.

## The size of the effect

We count encounters through the final loss. Once the sign is calibrated, let $T_i$ be the mean number remaining from reserve $i$. These means are finite. In any block of $B$ encounters the probability of dying is at least $4^{-B}$, since a succession of losses will drain even a full reserve.

Put $p=3/4$, $q=1/4$. Conditioning on the next encounter gives

$$
T_0=0,\qquad T_i=1+pT_{i+1}+qT_{i-1}\quad (0<i<B).
$$

At capacity a gain leaves us where we started, so $T_B=1+pT_B+qT_{B-1}$. To see what an extra unit buys at each level, set $d_i=T_i-T_{i-1}$. Rearranging gives

$$
d_B=4,\qquad d_i=4+3d_{i+1}.
$$

Read this recursion downward from the top. At capacity the last unit is worth four encounters. One level lower a unit is worth sixteen. The closer we come to losing the machine, the more future encounters a single unit can restore.

The solution is $d_i=2(3^{B-i+1}-1)$. Summing from the bottom to the top gives the mean from a full reserve with the sign already calibrated. At birth, however, the first gain probability is only $1/2$. The difference of $1/4$ costs exactly $d_B/4=1$ encounter in expectation. The mean from birth is therefore

$$
3(3^B-1)-2B-1.
$$

At $B=12$ this is 1,594,295 encounters. The probability of living forever is still zero.

<!-- figure reserve -->

<!-- turn -->

What can a machine do with the reserve alone? Even its present level carries traces of the past. Allow one live response state per level, the current sensor reading and fresh randomization, with the same rule at every date. A clock or a remembered direction of arrival would supply extra memory. The optimal rule alternates the correction with the parity of the reserve level. The harder optimization in *The Bit That Keeps the Sensor Alive* gives $3B^2+B-1$ encounters for this class, or 443 at capacity twelve.

The extra sign gives us two live states at each level. Double the reserve-only capacity to 24 and the two controllers have the same number of live states. Even then the reserve alone buys just 1,751 encounters. We have compared state counts. The physical costs of building a tank and a switch remain to be specified.

## What could overturn this conclusion?

Rewire the sensor independently and fairly at every encounter. The switch continues to record the previous polarity exactly. How much is that record worth now?

Every controller has probability one half of a gain. Solving the same difference equations gives $d_B=2$ and $d_i=2+d_{i+1}$. Both machines have mean lifetime $B(B+1)$. The switch has kept its accuracy and lost all its predictive value.

Conversely, let the probability of a polarity change depend on whether the machine gained or lost. The wiring itself can now carry a trace of the encounter. Exponential lifetime can occur without an extra switch. A long lifetime alone cannot tell us where the memory resides.

<!-- turn -->

## How much information did the switch buy?

Start $M_1$ with a fair toss independent of the world. Reverse both that toss and every polarity in a history, leaving the good ports alone. The controller's corrections and the sensor reports reverse together. The selected ports, outcomes and reserve levels stay unchanged. Histories reaching any encounter therefore come in equally likely pairs of opposite polarity.

Among survivors the stored sign says nothing about the fresh good port. The report alone says nothing either, since the polarity is fair.

The toss matters here. At capacity one, fix $M_1=+1$. Reaching the second encounter now tells us that $C_1=+1$. The second report alone predicts the good port with probability $3/4$. The mean lifetime is unchanged, yet survival has revealed part of what we meant to credit to the switch.

With fair initialization the current report remains fair even given the stored sign. On any surviving encounter after calibration, their product predicts the good port with probability $3/4$. All the remaining uncertainty comes from the fresh chance of a wiring error.

Writing $h_2$ for binary entropy, the information gained from a uniform prior, in bits, is

$$
1-h_2(1/4)=1+\tfrac14\log_2(1/4)+\tfrac34\log_2(3/4)\simeq0.189.
$$

One bit of hardware buys about a fifth of a bit of predictive information per encounter. At capacity twelve the mean lifetime rises more than three thousandfold. The recursion for $d_i$ shows why. The advantage acts repeatedly as the reserve approaches or recedes from a boundary beyond which there is no return.

All that evidence resides in a relationship. If we lose sight of one of the signs, is the evidence gone for good?

## Evidence and further reading

*When does search pay off?*, §§1–2, reports the timing and archive interventions. *Memory after change*, pp. 7–8, gives the workshop replay and controls. The numerical comparisons are empirical. *The Bit That Keeps the Sensor Alive*, §§2–5, specifies the allowed policies and proves the reserve-only optimum. The recurrence above is a direct calculation for the tracking policy. *How a System Forms* asks what relational information must survive when the individual parts maintaining one another are replaced.

# Where a forgotten bit goes

Put a bit $x$ beside a blank bit and exchange the two. Watch only the first position. Whatever you put there has been reset to zero.

Exchange the bits again. The original value returns.

At the next bench a colleague performs the same exchange. Between exchanges she takes away the second bit and puts a fresh blank in its place. You agree on the outcome of the first move for every possible input. At the second move she always sees zero.

Both of you could have measured the entire one-step input-output table without discovering the difference between your machines. Before we multiply a transition matrix by itself, we have a question to ask. What else must be put back the way it was?

## The exact size of an omission

Write $i$ for a preparation that builds a full state from a visible one and $\pi$ for the operation of reading the visible part back. We require $\pi i=I$, so the preparation preserves the visible input. For now take both maps to be linear, as for probability vectors when we supply the missing variables in a fixed independent state. Let $U$ be one linear step of the full dynamics. The visible operation, starting with the prescribed preparation, is $K=\pi U i$.

Running the full system for two steps without intervening gives $\pi U^2i$. Repeating the preparation between steps gives $K^2$. Their difference is exactly

$$
\pi U^2i-K^2=\pi U(I-i\pi)U i.
$$

Read from right to left. After the first step, $i\pi$ would rebuild the full state from what we can still see. Subtract this reconstruction from the actual state. What remains is everything a fresh preparation would remove. The leftmost $\pi U$ asks how much of that difference will come back into view at the next step.

For the exchange, write the two mean bit values as a column, with $i(x)=(x,0)$. Then $K=0$ and $\pi U^2i=I$. The whole original mean returns. A signal that takes a longer way home can escape even this comparison. Chapter 1 suggests how to look for it. Give every permitted return experiment a column of its own.

That prescription also lets us count what we missed. Take the linear span of the hidden differences reachable from the past. Map each difference to its row of responses in all the permitted future tests. A direction in the kernel of this map remains invisible to every such test. After we identify differences that give the same row, the rank tells us how many independent response directions survive. To convert that count into bits, or into the price of a physical memory, we need more information.

## Two fair bits can tell very different stories

Even when we can see both wires, we have to decide what to record about them. An apparatus prepares a pair of bits by one of two protocols. In the order $00,01,10,11$, their probabilities are

$$
P=\tfrac18(3,1,1,3),\qquad Q=\tfrac18(1,3,3,1).
$$

Inspect either wire. It is fair under both protocols. Ask instead whether the bits agree. They agree three times in four under $P$ and only once in four under $Q$.

How much evidence have we given up by keeping just this one answer? Use natural logarithms here. For finite distributions with $Q$ positive wherever $P$ is, the relative entropy is the mean log likelihood ratio under $P$,

$$
D(P\|Q)=\sum_{x:P(x)>0}P(x)\log\frac{P(x)}{Q(x)}.
$$

Every agreeing pair has likelihood ratio 3. Every disagreeing pair has ratio $1/3$. Consequently

$$
D(P\|Q)=\tfrac34\log 3+\tfrac14\log(1/3)=\tfrac12\log 3.
$$

The agreement report preserves the full likelihood ratio on every trial. We have forgotten whether we saw two zeros or two ones, and in the unequal cases which wire carried the one. For deciding between these two preparations we have lost nothing at all.

## What an honest report loses

Let $X$ denote the full observation and $Y=f(X)$ a finite report. Under either protocol, the probability of seeing a particular $x$ is the probability of its report $y$ times the conditional probability of $x$ within that class. Take the ratio, then the logarithm, then the average under $P$. The two factors give two contributions,

$$
\begin{aligned}
D(P\|Q)={}&D(P_Y\|Q_Y)\\
 &+\sum_{y:P_Y(y)>0} P_Y(y)\,
 D(P_{X\mid y}\|Q_{X\mid y}).
\end{aligned}
$$

The first line measures the evidence left in the report. The second measures what we could still learn by opening up each class. Every term on that line is nonnegative. To see this, apply $-\log z\geq 1-z$ to the ratio of conditional probabilities under $Q$ and $P$, then average under the conditional law of $P$. The line vanishes exactly when the two conditional distributions agree in every class reached under $P$.

For the agreement report, knowing that the bits match leaves $00$ and $11$ equally likely under either protocol. Knowing they differ leaves $01$ and $10$ equally likely. Within each class we have exactly the same uncertainty whichever protocol we began with.

Now use the report to operate on the apparatus. Keep the frequencies $P_Y$ of its answers. Each time we see $y$, replace the full observation by a fresh sample from the reference conditional $Q_{X\mid y}$. The new distribution $\widehat P$ has divergence $D(P_Y\|Q_Y)$ from $Q$, since all the within-class terms now vanish. The second line of the formula is precisely the decrease under this replacement. Writing the answer in a notebook need never touch the apparatus.

With the agreement report, replacement restores the law $P$. Try keeping the first bit instead. Its distribution already agrees with $Q$, so filling in the second bit from the reference conditional produces $Q$ itself. The whole $\tfrac12\log 3$ has disappeared from the device. An observer who kept a separate record of the old second bit may still hold evidence of the earlier preparation.

## Which way is time pointing?

Suppose someone hands you a film of a walker circling a ring of three sites. Can you tell which end to start from?

The walker starts uniformly. At each tick it independently takes one step clockwise with probability $p$ and counterclockwise with probability $1-p$, both positive. Stop the film anywhere and the walker is equally likely to be at any of the three sites. Now count $n_+$ clockwise and $n_-$ counterclockwise moves. Running the film backward exchanges the counts. The log ratio of the probability of the film to that of its reversal is

$$
(n_+-n_-)\log\frac{p}{1-p}.
$$

The mean per tick is $(2p-1)\log(p/(1-p))$. Every still frame is silent about the direction of time. One signed count keeps all the evidence in the ordered path for this comparison.

Change only the preparation. Toss a fair coin once for the entire film. On one face keep the bias, on the other reverse it. Hide the coin. Playing any film backward now simply exchanges the two terms of its mixture probability. The law of the film is exactly invariant under reversal. A long film can show a striking preference for one direction around the ring while giving no clue which end of the film came first.

At the first bench we needed to know what became of yesterday's second bit. Here we need to know what became of a single toss before the walk began. In both cases the prediction depends on which correlations are still present when the next comparison begins. Supplying a new environment between contacts spends a resource, however ordinary each fresh blank may look.

## What kind of memory can give up a record?

We can now ask two physical questions of a memory. Can it surrender a local distinction entirely through reversible contact with independently prepared surroundings? Can it register a distinction on another memory? A classical control bit illustrates how far apart these questions can be. With a sequence of reversible controlled flips it can write its value onto blank targets and keep its own value throughout.

*The Physics of Forgetting* takes the first route. It assumes a common center for fair mixtures, a continuously accessible reversible contact, fresh environments, finite-dimensional convex composition and sufficient separate tests. Its reconstruction argument requires every input to relax to the same local state. Seeing one signal disappear from one display would tell us far less. The supply of fresh surroundings is part of the specification.

We will follow the second route, where we can examine the assumptions and the geometry together in the formal development. Imagine preparing a memory, testing it and using it to leave a readable answer on another system. You may mix preparations. The probability of each test outcome then averages in the same proportions.

Give the memory room for exactly two perfectly distinguishable messages. How much can we learn about the shape of its possible states just from watching it write?

## Evidence and further reading

The finite chain rule and its equality case are checked in *Forgetting*, modules **Replacement**, **Conditional** and **Controls** of the shared Lean project. See **Swap** for the returning bit and **Records.Response** for the linear response map. *The Laws of Forgetting* distinguishes hidden evolution, reset and uncertain time. *Where the Arrow Begins* studies the resource supplied by ready states. *The Physics of Forgetting* develops the alternative relaxation argument. Its full reconstruction is a manuscript claim here. The three-site film is an elementary illustration of the likelihood calculation.

# Why a memory becomes round

You are told that a memory can carry two perfectly distinguishable messages. On a sheet of paper, draw all the states it could have.

A line segment is a natural first sketch. Put zero at one end, one at the other, and let each interior point stand for a lottery over the two. Now draw a disk. The ends of any diameter can play the part of zero and one. Turning the diameter gives you a new question you can ask of the memory. Does it give you room for a third message?

On a disk a nonconstant affine probability with minimum zero vanishes at a single point. To recognize a third message with certainty, one outcome would have to occur with probability one there and zero at *both* other messages. No such outcome exists.

Try a square. Give its states coordinates $(a,b)$ between $-1$ and $1$. Either $(1+a)/2$ or $(1+b)/2$ can serve as a probability. Again three messages are impossible. To see why, write the vector of outcome probabilities at each corner. Affineness requires the sums at opposite corners to agree because both diagonals have the same midpoint. Give three corners three distinct certain answers and the remaining vector must have a negative entry. Mixtures offer no escape. An answer certain on a mixture must be certain on every corner that contributes to it.

<!-- figure shape -->

A count of messages leaves all three drawings on the page. To choose among them, we must say what a memory has to *do*.

The decisive test for the square will take place halfway along an edge. The test for the disk will take another chapter. There we shall ask what remains of a message in the first memory once a second has registered it. On a first reading, follow these two experiments and the angular probability law that connects them. The calculus and the group arguments can wait for a second pass.

## Reading a state into another memory

Set two copies of the memory side by side. We shall call them the first and second wires. Prepare the second in a fixed pure blank $b$ and let a reversible gate $C$ act on the pair. Feed the first wire the state $x$ and the second ends in a pure pointer state $r$. Feed it $y$ instead and the pointer ends in $s$. A binary test tells $r$ and $s$ apart with certainty. This is a reader calibrated for $x$ and $y$. For now the reader may change the first wire as much as it likes.

The reader has to work inside a precise model of what can be prepared, combined and read.

* **One memory.** Preparations form a compact convex set $K$ spanning a finite-dimensional real vector space $V$. A linear functional $u$ gives total probability. A normalized state satisfies $u(x)=1$. A positive unnormalized state is a nonnegative multiple of a preparation. The number of independent directions in which a state can vary is $d=\dim\ker u$.
* **Two memories.** The pair has its own compact convex state space. Products $a\otimes b$ of independent preparations depend bilinearly on their inputs and span the joint space. Marginals, the states seen on the individual wires, are linear. A test on the first wire splits the second marginal into positive parts, one for each outcome. Taken together, these conditional outputs distinguish joint states.
* **Keeping a wire.** We may read the pointer and retain the first wire. Include the probability of the selected outcome in the weight of the retained state. This map is linear and both outcome branches are positive. On a product, the map multiplies the first state by the probability read on the second.
* **Capacity and registration.** We can distinguish two messages perfectly. Three are impossible, even with the sequential decoding procedure below. Every boundary preparation must occur as the selected input of some reader with an opposite partner.
* **Gates and wiring.** The reversible pair gates form a group closed in the forward and inverse matrices. We may couple the first wire by a permitted gate to a fresh partner in any chosen preparation, then discard that partner while preserving the second wire. This must work even if the original wires are correlated.
* **Calibration.** There are at most countably many templates for the blank, selected pointer and retaining map. A single device with two readout orientations would meet this count. For each advertised boundary point a technician may choose a different gate and opposite partner. The choice precedes the unknown trial. The same gate must work for both alternatives and all their mixtures.

One geometric term will tell us how much a single calibration can reveal. Call a state $m$ **full** if every preparation $v$ can contribute with positive weight to some decomposition of $m$. The weight may depend on $v$. These are exactly the points in the relative interior. From $v$ draw a segment through an interior point $m$. It continues a little beyond $m$, giving the desired decomposition. At a boundary point a supporting plane blocks some such continuation.

Registration therefore covers every state that fails to be full. On the square it covers the middle of an edge. A requirement confined to extreme points would miss the very experiment we need.

## The third message hidden in an edge

Take the two upper corners of the square. The horizontal coordinate tells them apart perfectly. Can a reader register their midpoint?

More generally, suppose a genuine mixture of two distinguishable inputs $a$ and $b'$ lies on the boundary. Calibrate the reader for that mixture. Its pointer $r$ is pure, so it cannot be a positive mixture of different preparations. By linearity both $a$ and $b'$ must produce the same pointer $r$.

The pointer has told us nothing about which of the two went in. Where did the difference go? A pure right marginal forces the output to be a product. Indeed, every test on the left splits the right state into multiples of itself. The resulting conditional outputs agree with those of the product of the marginals. By assumption that agreement determines the joint state.

We can therefore keep the first wire on the selected outcome, put back a copy of the known pointer $r$ and run the reader backwards. The original binary test separates $a$ from $b'$. If instead the opposite pointer appeared, we already know the input was the reader's other partner. We have decoded three messages perfectly.

The midpoint reader would exceed the capacity of the square. For any admissible shape, **every genuine mixture of perfectly distinguishable inputs is full**.

Consider what this implies for a single reader. Among the inputs giving $r$, choose a pure one. Such inputs exist because the states giving $r$ form a nonempty compact face. A strictly convex quadratic attains its maximum on that face at an extreme point. Paired with a pure blank, the chosen input gives a pure product. The gate preserves purity and the certain pointer factors out, so the residual state $a_1$ on the first wire is pure too.

Mix that input equally with an opposite one. On the selected branch the output is $a_1/2$. The mixture is full, so *every* preparation $v$ can contribute to it. By positivity each selected contribution must lie on the same ray, since a different direction would split a pure state. If $e(v)$ is the selected probability, the retained output is $e(v)a_1$. Reattach $r$, undo the gate and discard the blank. The resulting filter returns the chosen pure input $x$, weighted by that probability,

$$
M(C)v=e(v)x, \qquad e(x)=u(x)=1.
$$

The reversal restores every input giving $r$ exactly. The formula has room for just one such input, $x$. Since a reader exists at each boundary point, every boundary point is pure. The square has disappeared from our drawings. Many curved shapes remain.

## A smooth answer from irregular choices

Ask the technician for calibrations at two very close points on the boundary. Moving from one to the other might require a small adjustment to the gate or an entirely different design. We have no right to differentiate the technician's choices. Where, then, can we find a smooth quantity?

Hold the template fixed and vary the gate $W$ near a successful calibration $C$. Write $B_b$ for attaching the blank, $J$ for keeping the selected branch and reattaching its pointer, and $D$ for discarding the second wire. Read from right to left, the filter is

$$
M(W)=D W^{-1} J W B_b .
$$

In an ambient space we can vary the forward and backward matrices independently. The expression is then polynomial, even if the permitted pairs occupy a complicated subset of that space.

The answer we seek is a normalized eigenvector near $x$. To find it, set the following residual equal to zero,

$$
F(M,v)=u(Mv)v-Mv.
$$

At the calibrated filter $M_0=x e$ the derivative with respect to $v$ in direction $h$ is

$$
D_v F(M_0,x)h=e(h)x+h-e(h)x=h .
$$

The derivative is the identity. The analytic implicit function theorem gives a locally unique analytic solution $v=\xi(M)$ near $x$. Applying $u$ to the equation gives $u(\xi)=1$ since $u(M\xi)$ stays near one. For any nearby calibrated filter, the only normalized eigenvector with nonzero eigenvalue is its own selected answer. Thus the smooth solution recovers the answer wherever the calibration succeeds. Between calibrations it may leave the state space altogether.

There is another way to follow the answer, useful because the same expression works at every calibration. Start from a fixed full state $m$, run the filter twice, and normalize what survives,

$$
s(M)=\frac{M^2m}{u(M^2m)}.
$$

At calibration the denominator is $e(m)>0$. Along a two-sided differentiable curve of permitted gates let $L$ denote the derivative of the filter there. Differentiating the numerator gives

$$
e(m)Lx+e(Lm)x.
$$

The selected probability on $x$ peaks at one, so $u(Lx)=0$. Normalization cancels the term along $x$ and leaves exactly $Lx$. Differentiating the eigenvector equation gives the same velocity. The two descriptions need agree only to first order at calibration.

## Which velocities can a device make?

The two-pass calculation divides by the chance of success. A physical channel has to return a normalized state on *every* normalized input, with no wait for a favorable outcome. Can a channel through the identity give $x$ that same velocity?

Run $C$ with its blank and set the second output aside. Couple the first output to a fresh pointer $r$. Apply $C^{-1}$ followed by $W$ to these two wires and discard the fresh one. Bring back the original second output, apply $W^{-1}$ to the pair and keep the first wire. At $W=C$ the middle two gates cancel. The last gate then undoes the first, on every input.

On $x$ the selected pointer is certain. The complementary branch vanishes. A two-sided differentiable curve of positive states through zero must have zero derivative there, since both signs of the derivative would have to be positive. Thus to first order the discarded alternative contributes nothing at $x$. The circuit has the same first variation there as the selected filter. Products span the joint space, extending the wiring calculation to correlated states. The velocity $Lx$ is physically available.

## From one calibration to the entire boundary

Suppose an analytic scalar $f$ on $V$ is stationary along every velocity we have just made. Must it have the same value at opposite ends of the memory? The answer would be easy if we could steer from point to point. We still have to prove that we can.

Fix one template and compose $f$ with the two-pass formula. At a successful calibration the derivative vanishes along *every* differentiable curve of permitted gates through that point. The other gates on the curve need never be successful calibrations. This makes each boundary value a critical value of a function we can study in matrix coordinates.

Two facts let us count those values. First, the group of allowed forward and inverse matrix pairs is compact. Preservation of a compact spanning body bounds both matrices, and the group is closed. It can be described by simultaneous analytic equations. For instance, separate compact orbits by averaging polynomials over the group. A polynomial concentrated near one orbit gives different averages on two disjoint orbits.

Second, an analytic scalar on a set cut out by analytic equations has at most countably many such critical values. The idea is to descend in dimension. On a stratum where a constraint first has a nonzero derivative of order $k$, a suitable derivative of order $k-1$ vanishes and has nonzero gradient. Its zero set gives a local chart of smaller dimension. Pull back the remaining equations and continue. Countably many charts suffice in finite dimension.

Where every derivative of every constraint vanishes, analyticity removes the constraints on a common small ball. We are left with an ordinary critical point. If the scalar has a first nonzero derivative of order greater than one, a lower derivative gives the same descent. If all positive-order derivatives vanish, the scalar is locally constant. Again a countable base suffices.

We have countably many templates and at most countably many critical values for each. Between them they cover the boundary. But when $d\ge 2$ the boundary is connected. Follow rays out from a full state to see this. If $f$ took two different values there, continuity would give it every value in between. An interval cannot fit on our countable list. Hence **$f$ is constant on the boundary**.

## Two uses of constancy

We can now build a ruler from the preparations themselves. Gather all linear readings bounded in absolute value by one on $K$ and integrate the square of each reading,

$$
K^\circ=\{\ell\in V^* : |\ell(v)|\le 1\text{ for all }v\in K\},
\qquad q(v)=\int_{K^\circ}\ell(v)^2\,d\ell.
$$

Since $K$ spans, its polar $K^\circ$ is bounded. Since $K$ is bounded, the polar contains a neighborhood of zero. This makes $q$ positive definite. A channel $A$ pulls the polar into itself. Changing variables near the identity gives

$$
|\det A|\le1,\qquad |\det A|\,q(Av)\le q(v).
$$

At the identity both inequalities are equalities. Along a two-sided channel curve the first derivatives of the left sides must therefore vanish. Removing the determinant variation leaves zero first variation of $q$. The constancy result puts every boundary preparation on a single quadratic level.

In the plane $u=1$, the corresponding sublevel set is an ellipsoid. A ray from an interior point meets the edge of the memory just where it meets the edge of that ellipsoid. Every ray gives the same agreement, so the memory fills the ellipsoid. Center the coordinates, make them orthonormal for the quadratic form and rescale. Our drawing is now a unit ball. In one dimension it was an interval from the start.

The same argument tells us how far we can move along the surface. For a channel curve $A(t)$ through the identity, with derivative $B$ there, take many short steps,

$$
A(t/n)^n\longrightarrow \exp(tB)
$$

for both signs of time. These reversible limits belong to the connected group obtained from arbitrarily small local steps. If that compact group had two boundary orbits, an averaged polynomial could distinguish them. It would be stationary along every reader velocity, in violation of boundary constancy.

In dimension at least two we can therefore carry any boundary point to any other in the closure. Fix a positive step tolerance and a positive target error. A finite library of sequences then suffices for every ordered pair. The cost as both tolerances shrink remains undetermined.

## A test to take away

**Question.** A binary reading is certain at the unit vector $n$ and impossible somewhere else in the ball. What does it report at a unit vector making an angle of $60^\circ$ with $n$?

**Answer.** An affine reading $c+a\cdot z$ has extrema $c\pm\|a\|$. Here they are one and zero, with the maximum at $n$. Thus $c=1/2$ and $a=n/2$. The probability is $(1+\cos 60^\circ)/2=3/4$. We know how the answer depends on angle before we know how many directions the memory has. To count them, look at the wire the reader leaves behind.

## Evidence and further reading

*What a Memory Must Do*, §§6–12, presents the registration problem. In the Lean library, begin with `Access.full_pair`, `Access.reader_pure` and `Access.filter_eq` in the memory modules. The branch calculation is in `Branch.exists_analytic_unique` and `Branch.two_pass`. The global steps are `Critical.countable_constrained`, `Registry.boundary_constant`, `Registration.geometry` and `Registration.finite_transport`. The fixed positive noise case remains open.

# Why three directions survive

After a successful reading, cover the pointer. From the memory that supplied the message, can you still tell what it was?

The registration experiment of Chapter 6 allows a reader to swap the memory with its blank. The message is now on the pointer. Uncover it and the reading is perfect. Leave it covered and the first wire tells you nothing at all.

Ask that just one reader leave a trace. On its two certain inputs let the first wire finish in states $a_1$ and $a_0$ with $a_1\ne a_0$. Neither state has to resemble the input. Even an arbitrarily small separation will do.

We also need to know which local motions remain available in the presence of a second wire. The lifts of the finite local circuits belong to a closed family of physical pair channels containing the identity and closed under composition. Reversible members of that family count as permitted gates. Closure ensures that limits of physical circuits are still physical. We call this the **spectator condition**.

With those additions to the registration model, the ball of the previous chapter has either **one or three** independent directions. We shall follow the first faint trace of correlation to see why the disk fails and why there is no room for a fourth direction.

## A trace that can be measured

First we need a way to measure that trace. Call the joint output $Z$, its marginals $Z_L,Z_R$, and the probability of the selected answer $p$. Let $T$ keep the first wire on that answer, including the weight $p$. Chapter 6 showed that the selected branch lies on one pure ray for every input. The complementary branch does too, by positivity of the first marginal minus $T$ on the full mixture of the two calibrated inputs. Thus

$$
T(Z)=p a_1, \qquad Z_L=p a_1+(1-p)a_0.
$$

Run the reader again, this time pairing the left output of one trial with the right output of an independent trial using the same preparation. Neither marginal changes. On this product the retaining map gives $pZ_L$. Comparing the original and rearranged pairs gives

$$
T(Z)-T(Z_L\otimes Z_R)=p(1-p)(a_1-a_0).
$$

At a balanced reading the difference is a quarter of the residual separation, in any norm. Whenever the pointer is uncertain, the two preparations differ. The actual output is correlated and both marginals have lost purity. A pure right marginal would force a product. A pure left marginal would put both retained branches on its own ray, again giving zero difference.

A shared classical random variable can also correlate two wires. What will decide the dimension is the way this correlation begins as a reversible motion departs from the identity.

## An interaction close to doing nothing

Set the interval aside and suppose $d\ge 2$. Some reader velocity must be nonzero. Otherwise every sharp probability would pass the stationarity test of Chapter 6 and be constant on the boundary, yet one input gives certainty and another impossibility. Exponentiate a nonzero velocity and use transitivity to move its starting point to the selected input $x$. Denote the resulting velocity by $w$.

Write $c(t)$ for this local motion and $\widetilde c(t)$ for its lift to the pair. The spectator condition supplies the finite circuit lifts. Compactness gives limits for the motion and its inverse. Their action on products is prescribed, and products span, so the limits respect composition and really are inverses.

We can turn this local motion into an interaction by putting it between the reader run backwards and the reader run forwards,

$$
F(t)=C\widetilde c(t) C^{-1}.
$$

The reader $C$ could lie in a disconnected part of the gate group. Still, $F(0)$ is the identity and $F$ is a continuous one-parameter group. Feed it the fixed product $a_1\otimes r$. The inverse gate restores $x$ and the blank. By the time the reader sees them again, $x$ has moved to $c(t)x$.

Both states are unit vectors. The angular law of Chapter 6 turns their separation into the probability of the other answer,

$$
1-p(t)=\frac{\|c(t)x-x\|^2}{4}
       =\frac{\|w\|^2}{4}t^2+o(t^2).
$$

The difference between actual and independently paired outputs begins at order $t^2$, with coefficient $\|w\|^2(a_1-a_0)/4$. A velocity on one wire has predicted a correlation between two. At every sufficiently small nonzero time both marginals are inside the sphere.

## Two ways to influence a partner

A continuous one-parameter matrix group has a generator. One quick way to see differentiability is to average the matrices over a short interval starting at zero. This average is close to identity and hence invertible. Multiplying it by $F(t)$ translates the averaging interval by $t$, giving a differentiable function of $t$. Undo the fixed average to recover differentiability of $F$.

Consider any generator $B$ whose exponential preserves the pair body for positive and negative times. Start from a product with ball coordinates $x,y$. Fix $y$. The first marginal velocity is affine in $x$, say $Ax+b$. At a unit $x$ the squared radius is maximal at time zero, so $x\cdot(Ax+b)=0$. Substitute $-x$ and subtract. This forces $b=0$. The remaining identity $x\cdot Ax=0$ forces $A$ to be skew-symmetric.

Apply the same argument on the other wire. By bilinearity the initial velocities on products take the form

$$
\dot x=(A_B+\alpha_B(y))x,\qquad
\dot y=(D_B+\beta_B(x))y.
$$

The skew matrices $A_B,D_B$ describe rotations independent of the partner. The linear maps $\alpha_B,\beta_B$ tell us how a direction of the partner changes each rotation. Both maps depend linearly on $B$. If $\alpha_B=0$, the first marginal rotates autonomously on products and hence, by span, on *all* joint states. It keeps its radius. The generator $H$ of the reader motion has just taken that marginal inside the sphere. Thus $\alpha_H\ne 0$, even though the initial slope of the correlation vanished.

Could this influence run only one way? For every such generator we claim

$$
\beta_B=0\quad\Longrightarrow\quad\alpha_B=0 .
$$

To prove it, suppose the right marginal rotates autonomously. Fix the left input and a small time. For every unit right input $y$ the right output remains pure, so the joint output factors. Write the left output as $a+Sy$, the selected probability on the right as $c+\ell(y)$, and the retained output as $b+Ry$. All three are affine in $y$. The retaining rule on products gives

$$
b+Ry=(c+\ell(y))(a+Sy).
$$

Average this equation at $y$ and $-y$. We obtain $\ell(y)Sy=b-ca$. The right test is nonconstant near zero time because it separates two states at time zero. In dimension at least two its linear part $\ell$ has a unit vector in its kernel. That vector makes $b-ca=0$. Every unit vector outside the kernel then has $Sy=0$, and these vectors span. Hence $S=0$. Differentiate at zero time to obtain the claimed implication.

The proof needed only one nonconstant question on the right. In retaining the left wire we multiplied two affine expressions. The resulting quadratic term had nowhere to go in a linear experiment.

## Turning a direction into a rotation

The response in each direction now constrains the other. From them we shall build a map $j$ assigning a rotation generator to each memory direction. Guessing a cross product here would quietly decide the dimension before we have earned it.

Let $G$ consist of orthogonal first-wire motions that lift to symmetries of the pair body with the second wire untouched. It contains the transitive group we obtained operationally. Work on the linear span $M$ of all conjugates of $H$ by these lifts. Sums are still generators of body-preserving motions, by alternating short steps and taking a limit. Thus the implication between $\beta$ and $\alpha$ holds on the entire span.

Fix a partner direction $y_*$ for which $A(B)=\alpha_B(y_*)$ is nonzero for some $B$. When we conjugate $B$ by the lift of $g\in G$, the response $A(B)$ transforms by conjugation with $g$. The reverse response $\beta_B$ transforms by applying $g^{-1}$ to its argument.

Choose an invariant subspace of $M$ of least dimension on which $A$ survives. By the preceding implication $\beta$ survives there too. Pick one scalar component of $\beta_B(x)$ that is sometimes nonzero. As a linear functional of $x$ this component has the form $p(B)\cdot x$. Under $g$ the representing vector becomes $gp(B)$. Its range is therefore invariant and, by transitivity, fills the direction space.

Two choices of $B$ could give the same vector. Their difference lies in the kernel of $p$, a proper invariant subspace. By minimality $A$ vanishes there. Thus $j(p(B))=A(B)$ is unambiguous, linear and nonzero, with

$$
j(gx)=g j(x)g^{-1}.
$$

The kernel of $j$ is invariant. If it contained one unit vector it would contain every unit vector, so $j$ is injective.

There is still a physical issue. To use $j(x)$ as a velocity we need it to lie in the linear span of velocities of curves in $G$. Start with the actual reader motion. At each short step feed a fresh partner in state $y$ and keep the first output. In the limit the rotation generator is $A_H+\alpha_H(y)$. Subtract the generator obtained by feeding the center. This isolates $\alpha_H(y)$. Conjugation and linearity give the rest. Only the available reader motion required a physical circuit.

Differentiate the displayed relation along a group curve of velocity $D$. This gives $j(Dx)=D j(x)-j(x)D$. The formula is linear in $D$, so we can insert $D=j(y)$. With $[x,y]=j(x)y$ we have

$$
j([x,y])=j(x)j(y)-j(y)j(x).
$$

Because $j$ is injective, antisymmetry and the Jacobi identity for matrix commutators carry over to the directions themselves.

## The slowest plane

First, $j(x)$ kills only the axis through $x$ when $x\ne 0$. Here is a short spectral proof of the crucial exclusion. Suppose orthogonal unit vectors $x,y$ obey $j(x)y=0$. Their skew matrices commute. Over the complex numbers they are simultaneously unitarily diagonalizable, with entries $i a_k$ and $i b_k$. The operator norm of $j(x\cos\theta+y\sin\theta)$ is then

$$
\max_k |a_k\cos\theta+b_k\sin\theta|.
$$

Transitivity makes this norm independent of $\theta$, and injectivity makes it positive. Yet a sinusoid attains a fixed positive absolute value at only finitely many angles in a period. Even taken together, the finitely many sinusoids cannot cover the circle.

Fix a unit $x$ and put $X=j(x)$. Among the unit vectors perpendicular to $x$, choose a $y$ with the least speed $\mu=\|Xy\|>0$. Minimizing the quadratic form of $-X^2$ gives $X^2y=-\mu^2y$. Put $z=Xy/\mu$. We now have three orthonormal axes, with $[x,y]=\mu z$ and $[z,x]=\mu y$. Jacobi gives $[x,[y,z]]=0$, so the axis result puts $[y,z]$ along $x$. Skewness fixes the coefficient at $\mu$.

Could anything rotate outside these three axes? By skewness their orthogonal complement is invariant under $X,Y=j(y),Z=j(z)$. If the complement is nonzero, choose in it a slowest unit vector $u$ for $X$, of speed $\lambda\ge\mu$. Put $v=Xu/\lambda$, so $Xv=-\lambda u$. Consider the combinations

$$
w=Yu+Zv, \qquad s=Yv-Zu .
$$

The commutators give $Xw=(\lambda-\mu)s$ and $Xs=-(\lambda-\mu)w$. Both vectors belong to the complement, where every unit vector travels at least as fast as $\lambda$. Squaring the two speed inequalities and adding gives $\lambda^2(\|w\|^2+\|s\|^2)\le(\lambda-\mu)^2(\|w\|^2+\|s\|^2)$. Since $0<\mu\le\lambda$, both vectors must vanish. Substitute these zeros into $(YZ-ZY)u=\mu Xu$ to obtain

$$
\mu\lambda v=(Y^2+Z^2)v.
$$

Take the inner product with $v$. On the left is $\mu\lambda>0$. On the right is $-\|Yv\|^2-\|Zv\|^2$. There can be no extra plane. Three axes exhaust the memory.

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

<!-- turn -->

In this example density matrices are positive, product matrices span, and local tests determine the joint matrix. Perfectly distinguishable states have orthogonal supports, so the first wire cannot hold three such messages. Local quantum channels extend by identity on a spectator. Unitary gates form a closed group. This illustrates the operational assumptions. A formal instantiation of every interface in the proof library would be a further result.

The three directions count the independently variable real coordinates of *one memory*. The argument used product span and conditional tomography, the ability of conditional outputs to distinguish joint states. Without product span a joint motion could leave the subspace probed by its initial product data. Even with both assumptions we have yet to determine the cone of states on an array, the full set of instruments or the dimension of physical space.

What might two memories together tell us that neither one can say alone? In the next experiment the missing information is the order of two events.

## Evidence and further reading

*Why Three Directions?*, §§1–8, develops the marginal argument and considers a relaxation of product span. The Lean library now assembles the single-memory implication in `Registration.bit_or_three`, `Registration.dimension_three` and `Registration.qubit`. Follow `Registration.trace_gap`, `Registration.onset`, `Derivation.reciprocity` and `MarginalData.intertwiner` for the main steps. The formal proof uses a real peak-speed argument in `Peak.lean` for the axis exclusion, where this chapter used simultaneous diagonalization. The last plane is excluded in `NoExtraPlane.lean`. Constructing and verifying a model of the full registration interface is a separate task.

# The history neither reader can see

A technician has two switches on one half of a memory pair. One flips a bit. The other changes a phase. She tosses a fair coin to decide which to press first, puts the coin away and sends the two halves to different rooms.

In one room Ada has the half the technician touched. In the other Ben has the half she left alone. Repeat the preparation and the chosen sequence as often as they wish. Either reader may try every measurement on the half in hand. Neither can improve on a guess about the order of the switches.

Bring together just **one sign from each room, from the same trial**, and the order is certain.

Chapter 7 gave us coordinates for a single memory. For this experiment we supply two complex qubits with the ordinary tensor product, a pure joint preparation and specified controls. Later we shall ask how much of that joint description an experiment can justify.

## A switch that changes no counts

Write $|01\rangle$ for zero in Ada's room and one in Ben's, with $|0\rangle$ and $|1\rangle$ the basis vectors. A normalized vector $v$ represents a pure state with matrix $vv^\dagger$, where the dagger means conjugate transpose. The probability of a measurement effect $E$ is $v^\dagger Ev$. To find the state seen in one room, sum over the mutually exclusive basis alternatives in the other. Start the two memories in

$$
|\Omega\rangle=\frac{|00\rangle+|11\rangle}{\sqrt 2}.
$$

Either room alone sees a fair mixture with density matrix $I/2$. The technician's switches act on Ada's side by the matrices

$$
X=\begin{pmatrix}0&1\\1&0\end{pmatrix},
\qquad S=\begin{pmatrix}1&0\\0&i\end{pmatrix}.
$$

Read products from right to left. If $S$ goes first, it multiplies $|11\rangle$ by $i$ and leaves $|00\rangle$ alone. Then $X$ flips Ada's bit in both terms. Reverse the order and the phase lands on the other term. The final states are

$$
|\psi_{XS}\rangle=\frac{|10\rangle+i|01\rangle}{\sqrt 2},
\qquad
|\psi_{SX}\rangle=\frac{i|10\rangle+|01\rangle}{\sqrt 2}.
$$

Both marginals are still $I/2$. Even comparing the ordinary bit readings gives $01$ or $10$ with equal probabilities in either case. Yet the two joint states are orthogonal. Their inner product is $(i-i)/2=0$. To read the order we need a test sensitive to the relative phase.

How do they get the order back? Ada measures $X$. Ben measures the matrix $Y$ defined by $Y|0\rangle=i|1\rangle$ and $Y|1\rangle=-i|0\rangle$. Each records an eigenvalue, either $+1$ or $-1$. The product of the two signs measures $X\otimes Y$. On the only two terms present it acts by

$$
|10\rangle\mapsto i|01\rangle,\qquad
|01\rangle\mapsto-i|10\rangle .
$$

The first output is an eigenvector with eigenvalue $+1$, the second with eigenvalue $-1$. Matching signs mean that $S$ came first. Opposite signs mean that $X$ came first. Each sign is fair. Their agreement remembers the coin toss.

The limits on access matter. Ada receives her final memory alone. A log of the presses, a second system coupled to the switches during the trial or a message from Ben would all change what she could learn.

## The trap in a minus sign

**Question.** Replace $S$ by $Z$, which multiplies $|1\rangle$ by $-1$. The two switches anticommute. Can the readers still recover the order?

**Answer.** Now $XZ=-ZX$, so the two outputs differ by an overall sign. Every probability depends on $vv^\dagger$, and $(-v)(-v)^\dagger=vv^\dagger$. Even bringing both memories to the same laboratory leaves the order unreadable. A coherent comparison with a reference path could reveal such a sign. This experiment has no reference path.

We can now pose the general problem. When do two different matrix products leave different physical records, with both local records unchanged?

## Exactly when order can survive

Arrange the coefficients of a pure pair into a matrix $A$, with Ada's label indexing the row and Ben's the column. The state has coefficients $A_{ij}$ in front of $|ij\rangle$, with $\sum_{ij}|A_{ij}|^2=1$. The local density matrices in this convention are

$$
\rho_A=AA^\dagger,\qquad
\rho_B=(A^\dagger A)^{\mathsf T}.
$$

Ada's unitary $U$ changes the amplitude matrix to $UA$. Ben's matrix automatically stays fixed. Ada's becomes $U\rho_A U^\dagger$, so her record stays fixed precisely when $U$ commutes with $\rho_A$.

In fact all pure alternatives with these two local records arise this way. If Ben sees the same matrix, the two sets of columns have the same Gram matrix of inner products. Taking each column in one set to its partner in the other preserves the norm of every linear combination. Even dependent columns therefore define an isometry between the spans. Complete orthonormal bases to extend the isometry to a unitary. Equality of Ada's marginals makes it commute with $\rho_A$.

Allow Ada every unitary that preserves her marginal. For a pure pair of binary memories, **two such operations can leave different joint records in opposite orders exactly when $\rho_A=I/2$**.

If the eigenvalues of $\rho_A$ differ, all those unitaries are diagonal in the same basis, even if one eigenvalue is zero. Their products agree in either order. If the eigenvalues coincide, both are $1/2$ and $A$ is a unitary divided by $\sqrt 2$. Our original switches work for every such $A$. If $XSA$ and $SXA$ differed only by an overall phase, multiplying on the right by $A^{-1}$ would give the same relation between $XS$ and $SX$. We have just seen that they can give orthogonal outputs.

An observed order signal under these assumptions certifies equal weights. Silence is harder to interpret. An apparatus restricted to diagonal controls would stay silent even at equal weights.

## A ruler made from two records

The hidden alternatives have a geometry of their own. At equal weights remove an overall phase from the unitary $\sqrt 2 A$ to make its determinant one. Four real numbers $r_0,r_1,r_2,r_3$ then suffice to write the amplitude matrix,

$$
A(r)=\frac{1}{\sqrt 2}
\begin{pmatrix}
r_0+i r_1 & r_2+i r_3\\
-r_2+i r_3 & r_0-i r_1
\end{pmatrix},
\qquad \sum_{j=0}^3 r_j^2=1.
$$

Two choices of the removed phase give determinant one. They turn $r$ and $-r$ into the same physical label. The labels therefore fill a three-dimensional sphere with opposite points identified. The overlap of two representatives is $\operatorname{Tr}(A(r)^\dagger A(s))=r\cdot s$. Their angular distance is $\delta=\arccos|r\cdot s|$.

Ada and Ben can measure this distance without agreeing on qubit axes. Prepare one pair with label $r$ and another with label $s$. In each room measure the operation that swaps the two halves present there, recording its sign. The product of the signs measures the swap of the two *whole* pairs. On $v\otimes w$ that swap gives $w\otimes v$, whose inner product with the original state is $\langle v,w\rangle\langle w,v\rangle$. The mean product of signs thus estimates $\cos^2\delta$. The rooms still need matched samples and a way to compare reports.

Write one label into $L$ independent pairs. Ada could assemble her entire archive and make any collective measurement on it. The state would still be $(I/2)^{\otimes L}$ for every label, as would Ben's. Yet the overlap between joint archives for $r$ and $s$ is now $(r\cdot s)^L$ and its squared magnitude is $\cos^{2L}\delta$. For $\delta=\pi/3$ and $L=3$, the absolute overlap is $1/8$. A projection onto one archive accepts the other with probability only $1/64$.

At small angles, $\log\cos\delta=-\delta^2/2+O(\delta^4)$. If $\delta=c/\sqrt L$, the squared overlap tends to $e^{-c^2}$. This is a resolution scale for these repeated preparations. Replacing the ideal comparison with a finite physical reference can limit the resolution again.

For example, the passive receiver in *Where a History Can Go* holds $M$ reference pairs and drives a detector at strength $g$. The detector should flip on a match. For product sources and that particular pulse, the probability of a false flip tends uniformly to zero at every separation above a shrinking cutoff $\Delta$ exactly when

$$
\min(L,M)\sin^2\Delta\longrightarrow\infty,
\qquad g/\sin^2\Delta\longrightarrow 0.
$$

The smaller collection sets the first limit. Even a million archive pairs cannot compensate for a fixed supply of reference pairs. The second limit is a cost in time. As the alternatives approach one another the drive must weaken, lengthening the interrogation.

## Who supplies the joint model?

In the two rooms we began by giving each reader a tensor factor. Suppose instead that all we have is a finite table of outcome probabilities at chosen settings. Can an experiment tell us which joint descriptions admit that table?

A **commuting model** uses a single Hilbert space. Each effect in one reader's family commutes with every effect in the other's. A **tensor-product model** assigns the readers separate factors and lets each act on their own. Separate factors give commuting effects immediately. The reverse direction takes work.

In *One Local Probe*, Ada can alternate reversible pulses with changes of frame. Without a pulse her detector is dark. Frame changes alone at either end leave the joint click statistics unchanged. Ben chooses a setting and reports an outcome. Neither observer can change the other's marginal probabilities by choosing a setting.

Measure a small positive click rate $q$ averaged over a pulse and its inverse. For each pair of frames compare two opposing pulses, averaging over both orders and both orientations. Let $d_b(g,h)$ be the joint probability of a click and Ben's outcome $b$ in this comparison, and $q_b$ its single-pulse counterpart. For a fixed Ben setting form

$$
K_b(g,h)=\frac{q_b}{q}-\frac{d_b(g,h)}{2q}.
$$

Do these numbers behave like inner products? To find out, consider a sequence of experiments with $q$ tending to zero. Switch four pulse insertions independently on and off. The sixteen settings give sixteen probabilities. Require their mixed alternating sum to become negligible compared with $q$ for each Ben setting and outcome, in every allowed finite context of frames and pulse words.

A further calibration ties the pulses to the original table. For binary Ada each setting $x$ has a marked frame $g_x$. Write $e$ for the unchanged frame and $y$ for Ben's setting. Require $q_b/q$ to approach $p(b\mid y)$ and $d_b(e,g_x)/(4q)$ to approach $p(-,b\mid x,y)$. The opposing pulses account for the factor four.

Under these conditions averaging signed pulse sequences recovers a quadratic form in the signed repetition counts. Its values come from click probabilities and so are nonnegative. In the limit the kernels are positive. Their sum gives a space of history vectors on which frame changes act by translations. The kernels for individual outcomes give positive operators commuting with those translations.

The manuscript characterizes the finite bipartite tables admitting the calibrated experiment by the commuting model. To characterize finite-dimensional tensor-product realizations it asks for an extension with **finite rank of the limiting aggregate kernel**. Finite dimension lets us separate the commuting measurement algebras into blocks with a shared block label. A finite table puts no such bound on the rank of the whole experiment. Lean verifies the finite commuting construction from the kernel hypotheses for binary Ada and finite Ben outcomes. The full equivalences are manuscript results.

## A third reader changes the problem

Let Cara join the experiment. Ben and Cara make separate local measurements and pool their answers. Count their two settings as one setting and their two answers as one answer. Repeat with each reader in turn as the one left alone. If all three splits admit quantum descriptions, can we put them together into one description for all three rooms? An example adapted in *One Local Probe* from work of Acín and collaborators shows the difficulty.

Write $|\pm\rangle=(|0\rangle\pm|1\rangle)/\sqrt 2$. Consider four product vectors

$$
|000\rangle,\quad |1{+}{-}\rangle,\quad
|{-}1{+}\rangle,\quad |{+}{-}1\rangle .
$$

Every two vectors give opposite answers to the same basis measurement at some site. They are mutually orthogonal. Now try to find a product vector perpendicular to all four. At any one site the list uses four distinct rays. A local vector can rule out only one ray, so three sites can exclude at most three of the four vectors.

Let $P$ project onto their span. Compactness gives a strictly positive minimum $\gamma$ of its expectation on normalized product vectors. For $0<\epsilon\le\gamma$ with $\epsilon<1/2$, form

$$
W=\frac{P-\epsilon I}{4-8\epsilon}.
$$

The trace of $W$ is one. On the orthogonal complement of the span it is negative, yet every product of positive local effects has nonnegative expectation by spectral decomposition. Separate local instruments on one instance give consistent probabilities, even with local auxiliary probes. Add up the probabilities of the four indicated events and we find

$$
\operatorname{Tr}(WP)=\frac{4-4\epsilon}{4-8\epsilon}>1.
$$

The events belong to different settings, so this sum need not obey an ordinary normalization rule. The obstruction comes from their pairwise exclusions. In a common commuting model the corresponding projectors would be pairwise orthogonal, forcing the sum to be at most one. Local dilation extends the argument to general measurement effects. The example leaves open what happens when each site can entangle several independent copies. A stronger experiment in the paper lets a coherent comparison probe visit several sites in separate calibration trials.

<!-- turn -->

We still owe a proof that the pooled experiments pass. For Ben and Cara's local effects $B_b,C_c$, contract $W$ against $B_b\otimes C_c$ to obtain matrices $\tau_{bc}$ on Ada. Testing against every rank-one effect on Ada proves $\tau_{bc}\geq0$. Their sum is the same state $\rho$ for every pair of settings. In the eigenbasis of $\rho$, purify it as $\sum_i\sqrt{\lambda_i}|ii\rangle$. On the other half, use the effects

$$
F_{bc}=(\rho^{-1/2}\tau_{bc}\rho^{-1/2})^{\mathsf T}
$$

on the support of $\rho$. They are positive and sum to identity there. The unnormalized conditional state is $\sqrt\rho\,F_{bc}^{\mathsf T}\sqrt\rho=\tau_{bc}$. Repeat for each split. The three constructions need not agree.

The restriction on measurements matters. The vector $|0\rangle\otimes(|01\rangle-|10\rangle+|11\rangle)/\sqrt3$ is orthogonal to the four displayed vectors. It is a product across this split, with an entangled second factor. Its expectation of $W$ is negative. Allowing an arbitrary joint measurement on the grouped wires would invalidate the test.

Ada and Ben have measured an angle between histories. That angle tells us nothing about the distance between their rooms. We have allowed them to compare reports without counting the time it takes. How soon can a choice made here change a reading there?

## Evidence and further reading

*Where a History Can Go*, §§3–4, 16F and 16I, develops the hidden labels, the swap experiment and finite reference costs. The Lean results in `Distinctions.Blind` include `orbit_iff`, `order_iff`, `fiber_iff`, `archive_blind` and `archive_overlap`. See *One Local Probe*, §§2–10 and 25–26, for the calibration, the three-reader example and the stronger joint test. The finite reconstruction is `ProbeKernels.finite_commuting`. The extra finite algebra step is discussed in *When Observers Compare*.

# How soon can anyone tell?

Run a wire from one room to a lamp in the other. Send a zero and the lamp stays dark. Send a one and it stays dark again. Has the message reached the second room?

A visitor watching the lamp can tell us only that it did not light. An engineer might open the housing and test the circuit. A reader who kept a coherent reference from the start might recombine it with a state inside. Which of these readers do we mean when we say that a signal has arrived?

Give the receiver a yes-or-no reading $P$. In the quantum model $P$ is an effect, an operator between zero and the identity. Its expectation gives the probability of yes. To measure how much the sender's choice can change that probability, put

$$
 \Delta(t)=\left|\Pr(\text{yes at }t\mid 1)
                   -\Pr(\text{yes at }t\mid 0)\right|.
$$

A bound for one $P$ limits one instrument. A bound for every effect limits every decision the receiver can make from the state in hand at time $t$. If the receiver kept a transcript of earlier measurements, that transcript belongs to the state too.

## A route through memory

Begin with a device small enough to follow by eye. It has three real coordinates $(x,m,y)$. The source $x$ and a memory $m$ share a room. Put the receiver $y$ as far away as you please. The device can perform two reversible operations,

$$
 E(x,m,y)=(m,x,y),\qquad R(x,m,y)=(x,y,m).
$$

Test each operation separately on every input of the form $(x,0,0)$. Under $E$ the signal stays in the source room. Under $R$ nothing changes at all. Now run the operations in succession,

$$
 (1,0,0)\ \xrightarrow{E}\ (0,1,0)
             \xrightarrow{R}\ (0,0,1).
$$

Both swaps preserve the norm. The failure lies in the test. We tried $R$ only with a blank memory, and $E$ filled it. A restriction on signal speed must hold throughout every sector the signal can enter, including a memory intended for local use.

## A lamp that never seems to fire

Even a test made in the right room can miss the signal. Let the lamp count excitations and give the receiver a second way to read the same device. In units with $\hbar=1$, keep a reference branch at zero energy. On the active branch, order the two levels as ready and excited. For a fixed positive mismatch $q$ use the Hamiltonian

$$
 H(q)=\begin{pmatrix}
 1 & \sqrt N\\
 \sqrt N & N(1+q)
 \end{pmatrix}.
$$

The sender's choice sets $q$. Begin with equal coherent amplitudes in the reference and ready levels. The mean energy is $1/2$ for every $N$. The active Hamiltonian is positive because the first diagonal entry is positive and the determinant is $Nq$.

The large eigenvalue is $N(1+q)+O(1)$. The product of the eigenvalues is $Nq$, so the smaller one tends to $q/(1+q)$. Its eigenvector is almost the ready state. Indeed the first row of the eigenvalue equation makes the ratio of excited to ready amplitudes $(\lambda-1)/\sqrt N$ at eigenvalue $\lambda$.

The initial amplitude on the high-energy eigenvector is therefore of order $N^{-1/2}$. So is the excited component of the low-energy eigenvector. Even if both contributions add perfectly, the excitation probability remains $O(1/N)$ at every time. Yet the ready component keeps turning relative to the reference. Its phase approaches

$$
 -t\,\frac{q}{1+q}
$$

at each fixed time $t$.

**Question.** Can the two messages become perfectly distinguishable in the limit in which the lamp goes dark?

**Answer.** Choose $q=1$ or $q=3$. The limiting phase rates are $-1/2$ and $-3/4$, a difference of $1/4$. At $t=4\pi$ one component has made a full turn and the other a turn and a half. The active branch approaches a plus sign for $q=1$ and a minus sign for $q=3$. These two superpositions are orthogonal. Recombine the paths and the receiver can read the message.

We set $q$ by hand, so the lamp alone tells us nothing about the distance a message had to travel. In *The Price of a Front* a moving record supplies a changing mismatch. For the nearer launch the mismatch reaches zero at the predicted arrival time. Earlier, while both mismatches are still positive, the two launch choices already give different values. Integrating the phase rates can reveal the choice before either mismatch vanishes. This route depends on a supplied comparison between the moving record and a reference.

How strong must the coupling be to permit such a reading? Consider reduced Hamiltonians $K_0+Nq_s(t)D$, where $s$ labels the message. The two messages share the same time-independent nonnegative $K_0$. The operator $D$ vanishes on the ready sector and dominates the identity on the excited sector. Assume a common initial receiver, a positive mismatch bounded away from zero on a fixed interval, bounded variation, nonnegative internal electronics and vanishing error in the reduction to the detector model.

Under these hypotheses the paper proves a protection result. If the initial energy is $o(N)$ and the coupling out of the ready sector has operator norm $o(\sqrt N)$, the two full receiver states approach each other in trace distance throughout that interval. Our lamp spends little energy at launch but couples the two levels at exactly the scale $\sqrt N$.

## Who prepared the listener?

The receiver knew how to hold a reference and compare it with the active branch. How long would it take to build such a listener out of blank cells?

In one construction the elementary cells start in a product state and the apparatus builds the histories it compares. This settles a question about initial correlations. The synchronized clocks, a mark of direction and the interaction that compares the histories all come with the apparatus. Their cost is a separate question.

A startup theorem isolates one part of the cost. Give a fixed finite controller $N$ slots. Designate $r$ of them as seeds, $1\le r\le\sqrt N$. These may be correlated with the controller. All the others start in the same pure blank. Build a positive time-independent Hamiltonian $H_N$ by averaging a fixed bounded interaction of fixed order over choices of slots and multiplying by $N$. Let the initial state $\Psi$ have mean energy $O(r)$. If $P_0$ projects onto the sector where all the original blanks remain blank, the theorem gives

$$
 \left\|(I-P_0)e^{-itH_N}\Psi\right\|
 \le C\left(\sqrt{r/N}+|t|r/\sqrt N\right).
$$

Square the left side to obtain the probability of finding a change among those blanks. To keep that probability bounded away from zero requires time at least of order $\sqrt N/r$. With a single seed, quadrupling the number of slots doubles the scale of this lower bound. An excitation delivered already spread across the apparatus would give the listener a different beginning.

## Two accounts on one machine

How could we test for a route we never thought to inspect? One clue lies in *who* changed the energy. Consider a finite-dimensional machine with Hamiltonian $H$ and two ports, A and B. Each port admits a compact unitary group of controls. Controls at different ports commute, and the observables of a port form the algebra generated by its controls.

In a calibration run the two ports act at independent Poisson times of positive rates, drawing controls independently from the invariant probability measure on their groups. A control $g$ changes the energy operator by $g^\dagger H g-H$. Bring each change back to the initial frame by conjugating with the evolution up to that intervention. Let $W_A(T)$ be the sum for A through time $T$.

Keep a separate account for B. When we add the two, successive changes telescope to $U_T^\dagger H U_T-H$, where $U_T$ is the entire evolution. The total stays bounded forever, even as the two accounts may fluctuate in opposite directions. To quantify the fluctuations at A, measure

$$
 D_A=\lim_{T\to\infty}\frac{\mathbb E\|W_A(T)\|_{\mathrm{HS}}^2}{T},
 \qquad \|X\|_{\mathrm{HS}}^2=
 \frac{\operatorname{tr}(X^\dagger X)}{\dim\mathcal H},
$$

where $\mathcal H$ is the state space of the machine. The rate has units of energy squared per time. It describes fluctuations of an operator and gives no direct reading of heat.

Now set the random controls aside. In a separate run A encodes a message by doing nothing or applying an allowed control to a common preparation. The machine evolves freely and B reads an effect. *What Two Observers Owe* proves that $D_A=0$ exactly when A can never change B's statistics, for any such choice of preparation, encoding, time and effect. The two ports need no access to the intervening systems.

To relate these experiments, the proof subtracts a bounded endpoint correction from A's account. The remaining increments have zero conditional drift, turning the rate into a sum of squares. When every square vanishes, $H$ splits into commuting terms $K+J$. The term $K$ commutes with B's observables and $J$ with A's.

To see why that split prevents transmission, evolve B's test backwards. Only $J$ acts on it. The original test and $J$ both commute with the encoding at A, so the evolved test does too. The converse needs the freedom to vary the preparation. A single well-chosen input can conceal a channel.

## Why distance brings a factorial

Knowing that two ports can communicate leaves us a basic uncertainty. Do they touch, or does a third port carry the message? To answer it, equip the machine with many ports. Assume their commuting algebras together generate the full matrix algebra on the invariant working sector, with full unitary control at each port. These assumptions give a tensor decomposition. By varying the calibration rates, the paper identifies the joint interaction terms. Join two ports by an edge whenever they occur together in such a term.

Put the receiver $k\geq1$ edges from the sender. Immediately after encoding, the two preparations agree on the joint state of the sender's entire complement. Sort the ports into layers by distance from the sender, starting at zero and merging all distances of $k$ or more into the last layer. A single interaction can touch at most two adjacent layers. An interaction reaching any farther would itself give a shorter path.

Let $h_j$ collect the terms across layers $j,j+1$. We are free to transfer single-layer terms to the evolution of that layer alone. After doing this as economically as possible, the width of the remaining interaction is

$$
 c_j=2\inf_{A,B}\|h_j-A\otimes I-I\otimes B\|,
$$

where $A,B$ are Hermitian and the norm is the operator norm. An allowed scalar shift centers the spectrum. In the frame moving with the separate layers, the remaining interaction can rotate but keeps its support and width. After encoding we require the same schedule of private controls for both messages.

Work back from the reading at $t$. Let $P_j(s)$ be the receiver effect propagated backwards to $s$ using only bonds numbered $j$ and higher. The last effect $P_k$ uses no bonds. Removing one bond at a time, measure the change by $d_j(s)=\|P_j(s)-P_{j+1}(s)\|$.

Start at the receiver's own bond. Subtracting $I/2$ from an effect leaves norm at most $1/2$ and leaves every commutator unchanged. The commutator with the bond has norm at most the width times this norm. Integration gives $d_{k-1}(s)\le c_{k-1}(t-s)/2$.

At an earlier bond $j$, the effect $P_{j+2}$ lies entirely beyond the reach of $h_j$. In the commutator with $P_{j+1}$ we can subtract $P_{j+2}$ without changing the answer. The same integration now gives

$$
 d_j(s)\le c_j\int_s^t d_{j+1}(v)\,dv.
$$

Each integration adds one power of time and divides by the new exponent. The evolution omitting bond zero cannot see the encoding. Comparing each of the two messages with this common prediction costs at most $d_0(0)$ apiece. Thus

$$
 \Delta(t)\le\frac{t^k}{k!}\prod_{j=0}^{k-1}c_j.
$$

If two bonds must act in sequence, the two times fill half a square. Three ordered times occupy one sixth of a cube. The factor $1/k!$ is the fraction of the available time volume in which influence can cross the bonds in order.

## Where the blind readers return

The width $c_j$ is also the greatest difference in mean bond energy between two states with **identical marginals on both layers**. Each layer alone can be blind to the whole difference. Subtracting a single-layer term leaves it unchanged, giving the upper bound. For equality use operator-norm duality. A Hermitian dual witness of trace norm one annihilating every single-layer term has zero partial traces. Its positive and negative parts each have trace one half. Double them to obtain the required two states.

Choose maximizing pairs on every even bond. These bonds are disjoint, so we can take a product of all the plus states and another product of all the minus states. Use identical preparations on leftover layers. Every skipped bond sees the same product of marginal states in both experiments. The difference in total energy is exactly the sum of the even widths. It cannot exceed the spectral diameter of $H$, its largest eigenvalue minus its smallest. Repeat for odd bonds. We obtain

$$
 \sum_{j<k} c_j\le 2\operatorname{diam}(H),\qquad
 \Delta(t)\le\left(\frac{2e\,t\,\operatorname{diam}(H)}{k^2}\right)^k,
$$

by the arithmetic-geometric mean inequality and $k!\ge(k/e)^k$.

The budget in this bound is the full spectral range of the machine. Even a preparation of very low energy can live in a machine with a large range. And a limit on early arrival settles only half the question. Can anyone prepare a message that makes the journey as fast as the bound allows?

## Evidence and further reading

*The Price of a Front*, §§16–19B, treats the moving comparison. *The Observer Builds a Listener*, §§1–17, separates operation from startup. *What Two Observers Owe*, §§2–4, 10, 13–14 and 27, gives the account equivalence and the optimized width argument.

In Lean, `Front.Shortcut.passing` and `Front.Shortcut.full_jump` describe the hidden route. Under `Observer.Horizon`, `encoder_estimate` and `work_cone` establish propagation bounds with specified commutators, central shifts and width estimates. The latter assumes a vanishing weighted sum of squared defects with adequate coverage. The stochastic account equivalence and the optimization over arbitrary single-layer terms are separate manuscript arguments. All these Lean names are relative to `Distinctions`.

# Measuring the shape of a journey

Imagine drawing a map of a transparent material. At every point you measure the speed of a long wave and mark off the distance it travels in one second. A colleague uses the map to send a message. The message arrives early.

Perhaps your colleague found a channel you missed. There is a stranger possibility. You measured your wave perfectly. The message took exactly the same links, in the same material, with a different choice of wave.

## A packet beats the map

Let $L(k)$ be the frequency of a wave of momentum $k$. To carry a message we gather waves of nearby momenta into a packet. For a small momentum difference $u$, expand the phase to first order,

$$
(k+u)x-L(k+u)t\simeq kx-L(k)t+u\big(x-L'(k)t\big).
$$

At $x=L'(k)t$ the term that distinguishes the nearby momenta vanishes. Their envelope travels at the group velocity $L'(k)$. Take a signed dispersion along one direction given by

$$
L(k)=\sin k-\tfrac18\sin 3k.
$$

The two terms describe interference between hops of length one and three. At the crossing $k=0$, the slope is $1-3/8=5/8$. At $k=\pi/3$, the cosine of $3k$ is $-1$ and the slope is $1/2+3/8=7/8$. By concentrating the second packet near this momentum we can approach seven fifths of the speed on the map without changing a single coupling.

<!-- figure band -->

We need never find the fastest packet to disprove this map. One early arrival is enough. To justify a map we face the harder task of ruling out every such arrival.

## The extra freedom in a fifth hop

Can we vary the speed from place to place while ensuring that the low-frequency slope bounds the entire band? Begin with a twice differentiable signed band near zero and $L'(0)>0$. A maximum of $|L'|$ at zero requires $L''(0)=0$. We also want $L(0)=0$. In a sum of shifted sines let $u_j$ be the value of the length-$j$ term at zero. Its second derivative there is $-j^2u_j$. For hops of lengths one and three the two conditions become

$$
u_1+u_3=0,\qquad u_1+9u_3=0.
$$

The only solution is zero. Give the wave one more way to move, a hop of length five. The vector $(2,-3,1)$ is perpendicular to both $(1,1,1)$ and $(1,9,25)$. We can now move along an entire line while satisfying both conditions.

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

The last term tells us what the extra path has bought. Its effect on the slope is small close to zero. Could it still make a distant momentum faster? Put $z=\sin k$. The derivative of this term is $16s z^3(4-5z^2)$. On $[-1,1]$ the function $z(4-5z^2)$ takes its extreme values at the endpoints or at $z^2=4/15$. Their magnitudes are below $3/2$. We can therefore bound the speed everywhere,

$$
\begin{aligned}
|L_s'(k)|&\leq a|\cos k|+3d+5e+24s z^2\\
&\leq v(s)-(a/2-24s)z^2,\qquad v(s)=a+3d+5e.
\end{aligned}
$$

The second line uses $\sqrt{1-z^2}\leq1-z^2/2$. Since $24s\leq0.45$ and $a/2>0.49$, the correction can only lower the bound. At zero the speed reaches $v(s)$. A measurement made at the crossing now tells us something about every wave in the band.

## Turning speeds into distances

To put these measurements on a map, give the material three axes. Multiply the signed response on each axis by a different Pauli matrix and add. The matrices anticommute, so the cross terms cancel on squaring, leaving the sum of the three squared responses times the identity. Fix the longitudinal slope at one and allow the transverse speeds to vary smoothly with longitudinal position $x$. Freeze the coefficients at one point. For any covector $p$ the directional derivative of the matrix Hamiltonian satisfies

$$
\|\partial_p H\|^2\leq p_x^2+v_y(x)^2p_y^2+v_z(x)^2p_z^2.
$$

At a common node the bound is attained. Think of $p$ as the gradient of a function drawn on the map. The quadratic form on the right bounds the squared rate at which a wave can climb that function. Its inverse measures travel time along a displacement,

$$
d\ell_{\mathrm{opt}}^2=dx^2+\frac{dy^2}{v_y(x)^2}+\frac{dz^2}{v_z(x)^2}.
$$

A local speed tells us how to draw a short stretch of the map. Can a freely travelling message follow it across the entire material? Theorem 8 in *The Geometry of Possible Interactions* considers a fixed smooth torus, the specified one-particle Hamiltonians on finer meshes, and two fixed open regions $E,F$ at positive optical distance $D$. Let $P_E,P_F$ project onto their sites and let $h$ be the mesh size. For free evolution,

$$
\lim_{h\downarrow0}\ \sup_{0\leq t\leq T}
\left\|P_F e^{-itH_h/h}P_E\right\|=
\begin{cases}0 & T<D,\\1 & T>D.\end{cases}
$$

The norm chooses the most favorable launch state, which may vary with the mesh. Before the optical deadline even this best choice fails in the limit. Give the sender any positive margin beyond $D$ and some choice succeeds with probability tending to one. The theorem leaves the exact deadline open.

The early result must cover every launch. Choose a smooth approximation to a distance function separating the regions and multiply amplitudes by the exponential of this function divided by $h$. The speed bound limits how fast the weighted norm can grow. Before the deadline it cannot grow enough to pay the weight of a substantial amplitude in $F$. On-site pulses commute with the weight. Even strong local steering under the paper's control rules cannot close the gap. The schedule itself must carry no message.

For a late deadline one launch will do, but it has to work. The proof trims a minimizing geodesic at both ends so that the distance phase is regular along the segment used. It constructs a polarized moving envelope along that segment and controls the error as the mesh shrinks. Free motion suffices. The cost of preparing the packet, the operation of a receiver and the spread of a many-body disturbance each require further estimates.

## Counting arrivals without a stopwatch

Now take away the arrival times. Let a device capture the particle at a common unknown rate $\gamma$ at every address, stop its motion and record only where it stopped. How much of the map survives in a list of addresses?

In a particular two-axis family with the shorter one-and-three hops, let $q$ be the probability of an odd-parity arrival and $p_2$ the probability of a specified two-site displacement. Set $r=\gamma^{-2}$ and let $\mu$ be the known direct-hop intensity sum in this normalization. At large capture rate the expansion reads

$$
q=2\mu r+O(r^2),\qquad p_2=6cr^2+O(r^3).
$$

The coefficient $c$ records interference between two-hop histories. The odd arrivals give a way to eliminate the unknown rate. Squaring the first expression and dividing into the second gives $2\mu^2p_2/(3q^2)=c+O(q)$. A common rate can thus disappear from the answer. Rates that vary by site could imitate a change of material. And the small denominator $q^2$ warns us that estimating this ratio may take many trials.

<!-- turn -->

To understand the stability of such an inversion, suppose the normalized measurements on a closed admissible region have the form $M(x)=x+R(x)$, with $R$ of Lipschitz constant $c_0<1$. Let $P$ be a nonexpansive projection fixing the region. Given data $d$, start inside and set $x_{n+1}=P(d-R(x_n))$. Compare this update with the identity $x=P(M(x)-R(x))$ for the true point. At each step the old error shrinks by a factor of at most $c_0$ and the data error adds at most $\|d-M(x)\|$. Summing the geometric series gives

$$
\|x_n-x\|\leq c_0^n\|x_0-x\|+\frac{\|d-M(x)\|}{1-c_0}.
$$

More iterations can remove the uncertainty in our starting point. The data error survives. The shared Lean library proves the bound under the contraction hypothesis. Establishing that hypothesis for a family of detectors is the difficult physical step.

## A clock the map cannot see

**Try a rescaling.** Suppose a spacetime metric has the form

$$
g=N(x)^2\big(-dt^2+d\ell_{\mathrm{opt}}^2\big),\qquad N(x)>0.
$$

Double $N$ in one room. How much does the coordinate travel time of a light ray change? On the ray's tangent the metric vanishes, so the positive factor cancels. Every light travel time stays the same. A clock at rest in that room accumulates proper time $N(x)\,dt$. Its reading doubles.

Even an entire map of travel times has left one function undetermined. We could put clocks in the rooms, introduce matter sensitive to the factor or impose a field equation to select a metric. In the last case the equation has helped us calibrate our clocks. Their agreement with the calibration can hardly count as independent evidence for it.

<!-- turn -->

## When a reflection helps

Can a wave reveal the workings of the instrument that measures it? The clue is a small reflection where the wave enters. In the scalar guide model of *How an Observer Builds a Standard*, $B$ is a dimensionless Hermitian matrix on $n$ addresses. Every entrance has hopping $g\sqrt{1-c}$ with a common known nonzero mismatch $c$, and $\|B\|+|c|<1$. The response samples a resolvent along $u+c/u$ for $|u|=1$. The mismatch stretches the circle into an ellipse, giving a second relation between points of the response.

Assume $B$ has a simple eigenvalue whose eigenvector is nonzero at every address. Launch from each address in turn. For every destination measure the cosine moments on the first outward passage. Theorem 4A shows that in the ideal limit the lags through $\max(n,2n-4)$ determine $B$ up to a choice of phase at each site. The proof compares rational functions on the ellipse and uses the shared eigenvector to align their phases. Changing the phase convention at a site changes no recorded intensity.

Much of the experimental burden rests on the word *outward*. A quiet interval between clicks cannot certify that no wave has yet reflected from the end of a finite device. Theorem 4B treats a finite window of distributed copies with a specified operation for recording the result. Identifying the generator still leaves the observer with the work of implementing it.

Our map has acquired a physical cost. It takes apparatus to compare two paths, collect their signals and keep the comparison available. Could the cost of making these records tell us which geometries a physical system can sustain?

## Evidence and further reading

*How an Observer Builds a Standard*, §§18–18D, gives an alternative measurement with a common, imperfect entrance. Its reconstruction and finite-window recording conditions differ from the click experiment above.

*The Geometry of Possible Interactions*, §§19–26 and 35–39, gives the detector models. Sections 40–42 derive the band calculation, §§43–47 the propagation bound and §§48–50 the matching free arrival. These are manuscript arguments. For the separate normalized inverse theorem see **Calibration.error** and **Calibration.recover** in the shared Lean module **Observer.Inverse**. The two-hop detector and the three-hop speed construction have different coefficients and measurement requirements.

# A bill written in curvature

Imagine receiving an invoice for a small communications network. The invoice tells you how often a message had to wait and how often a site needed a second slot to file a receipt. It gives no distances, no travel times and no map.

Under a particular rule for selecting the sites, a little of the curvature of spacetime survives in those two columns. To find it, we can begin with just three events.

## Three events are enough to pose the question

Choose two of the three events as the primary pair. Whenever a transmission from one event to another is possible, draw an arrow, even if the message could also travel by relay. We assume a causal order, so no chain of arrows can lead back to its starting point.

Each event has room for one incoming and one outgoing receipt. A second receipt of either kind costs one unit. If neither member of the primary pair can send to the other, the pending request also needs a place to wait. Charge one unit for that place.

Try a chain $a\prec b\prec c$. Remember to draw $a\prec c$. The primary pair can always communicate. The two outgoing arrows at $a$ and the two incoming arrows at $c$ each cost one extra slot. The bill is two. If we had drawn only the arrows needed to reconstruct the order, the same three events would have cost us nothing in extra receipts.

<!-- figure orders -->

Choose the primary pair uniformly. Up to reversal, three other shapes are possible. With no arrows every request waits, at a cost of one. With one arrow, two of the three pairs have to wait, at a mean cost of $2/3$. A fork or a merge costs one extra receipt at the crowded site and another $1/3$ on average for the pair of disconnected tips.

Write $P$ for the probability that a random pair is comparable. For a specified event, average the probability that it precedes both others and the probability that it follows both. Call this average $Q$. The two probabilities can differ. With exchangeable labels each of the three events contributes $2Q$ in expected extra receipts. Adding the cost of a pending request gives the mean bill

$$
W=1-P+6Q.
$$

The counting used only the arrows. Its meaning depends on the service offered. Every comparable pair is tested, each receipt carries independent contents and a pending request needs its own slot. A single flag that can discharge several obligations would have a different price.

## Put the service in a small laboratory

To ask what those arrows measure, we now supply the geometry. Take a short timelike geodesic in a smooth Lorentzian spacetime. Call its proper duration $\ell$ and its velocity at the midpoint $u$. Signals sent from the earlier tip can reach some events soon enough for a reply to arrive at the later tip. These events fill the causal interval. Draw three events independently from its normalized spacetime volume.

A laboratory moving through the midpoint samples curvature in two ways. The scalar curvature $R$ belongs to the point. The contraction $U=\operatorname{Ric}(u,u)$ can change with the velocity of the laboratory. In four spacetime dimensions the small-interval integrals give

$$
\begin{aligned}
P&=\frac1{10}\left[1+\ell^2\left(\frac{2R}{315}-\frac{2U}{105}\right)+O(\ell^4)\right],\\
Q&=\frac1{105}\left[1+\ell^2\left(\frac{R}{105}-\frac{U}{30}\right)+O(\ell^4)\right].
\end{aligned}
$$

To see what the second integral adds, fix the first event and shade the fraction of the interval in its future. Call that fraction $x$. The chance of finding the second event there is $x$. The chance of finding *both* remaining events there is $x^2$. Now move the first event. Averaging $x^2$ retains the variation of the shaded fraction that we would lose by squaring its mean. The fork can see something the pair misses.

Read the expansions one column at a time. In $1-P+6Q$ the coefficients of $\ell^2 U$ are $1/525$ and $-1/525$. They cancel exactly. The coefficients of $\ell^2 R$ are $-7/11025$ and $6/11025$. Their sum is $-1/11025$.

$$
W=\frac{67}{70}-\frac{\ell^2}{11025}R+O(\ell^4).
$$

To this order the laboratory can change its velocity and carry the same answer away. We have a statistic for scalar curvature, obtained without a field equation. The smallness of the surviving coefficient tells us how carefully the two charges would have to be calibrated.

## In what sense does the number four emerge?

Was it an accident of the dimension that the velocity disappeared? Let $r_n$ be the ratio of the magnitudes of the two opposing directional terms in the small-interval calculation for integer dimension $n\geq3$. We need $r_n=1$. For this service the first three values are

$$
r_3=\frac{99}{64},\qquad r_4=1,\qquad r_5=\frac{663}{1024},
$$

and

$$
\frac{r_{n+2}}{r_n}=\frac{3(3n+4)(3n+8)}{16(2n+3)(2n+5)}.
$$

The denominator of this last fraction exceeds the numerator by $37n^2+148n+144$. Follow the odd dimensions and the ratio steps across one, from $r_3$ to $r_5$, then keeps falling. Follow the even dimensions and it starts at one and falls. Four is the only dimension in the range where the directional terms cancel.

Chapter 7 also singled out an integer. Its three counted coordinates of a normalized memory. Here four counts dimensions of a spacetime we supplied before drawing any events. To identify the first three with the spatial directions of the second experiment we would need a further argument.

**Change the price.** Charge $1+\epsilon$ for an extra receipt while keeping the waiting charge at one. The coefficient of $\ell^2 U$ becomes $-\epsilon/525$ and the coefficient of $\ell^2 R$ changes by $6\epsilon/11025$. The cancellation has turned a matter of bookkeeping into a physical question. Why should two quite different demands cost the same?

## A reason to pay the same price

Suppose a waiting request and an extra receipt each occupy the same kind of vulnerable bit for the same mean time. Repairing a bit consumes some of the machine’s limited activity. Both a correction and its reverse count toward this limit.

Let $f$ and $b$ be the stationary forward and backward probability fluxes, each an occupation probability times a transition rate. Fix their difference $L=f-b>0$ and their sum $A=f+b$. Substituting $f=(A+L)/2$ and $b=(A-L)/2$ gives the entropy production rate of this pair of transitions,

$$
(f-b)\log(f/b)=2L\,\operatorname{artanh}(L/A).
$$

As the allowed activity $A$ falls towards the net flux $L$, the backward flux goes to zero and the price diverges. A machine that can afford some backward moves has an advantage. In *The Cost of Measuring Geometry*, the optimization also accounts for passive damage and a common error target. Under those conditions the optimum depends on the combined exposure. An extra bit held for the same time then has the same marginal price in either column.

The logarithm is natural. In steady isothermal operation, multiply this rate by $k_B T$ to obtain dissipated power. We could run the machine for an hour, add up the energy it used and differentiate that bill with respect to the shape of the room. Would the result be a force on the walls?

Run the same machine for two hours. Our proposed force has doubled.

## An experiment that really does measure a force

We can arrange for a receipt to have a price even while the apparatus stands still. Let a parameter $s$ control a static geometry. Prepare a finite quantum register whose Hamiltonian has a smoothly varying, nondegenerate ground state $|\psi_s\rangle$ separated by a gap. At zero price its readout has the service probabilities. For instance, take their square roots as the amplitudes of $|\psi_s\rangle$ and use $\Delta(I-|\psi_s\rangle\langle\psi_s|)$ with $\Delta>0$.

Now assign to each outcome its cost as an eigenvalue of $\widehat C$ in the readout basis. Add $e\widehat C$ to the Hamiltonian and call the ground energy $E_0(s,e)$.

Differentiate the eigenvalue equation with respect to the price $e$ and take its inner product with the normalized ground state. The two terms involving the derivative of the state cancel. The remaining expectation of $\widehat C$ is precisely the mean bill,

$$
\left.\partial_e E_0(s,e)\right|_{e=0}=W(s).
$$

The force conjugate to $s$ is $-\partial_s E_0$. Its response to price at zero is therefore $-\partial_s W$. This apparatus converts a probability into a force response because we put the price into its Hamiltonian. Could we infer that coupling from a record of the apparatus at work?

## Two machines with one past

Give an observer an extraordinary archive. Every transition in a driven recorder has been labelled with its route, heat and work. The observer even knows the exact probability law of that whole archive. There is one restriction. All the records were made before we applied a load.

In the finite example of *The Cost of Measuring Geometry*, two routes connect the same geometric settings. A parameter $a\in[-1,1]$ determines how a payload of energy $E$ changes the barriers along the routes. At zero load every value of $a$ produces the same archive law.

Write $g$ for the signed geometric setting, $\beta$ for inverse temperature, $\nu$ for a coupling scale and $b_g$ for the common dimensionless drive. Give the record the sign $r$ and let $d$ fix its target reliability. Set $z=\beta\nu E$. The two rates for flipping $g$, along paths $c=+1,-1$, are

$$
k_c(g,r)=\frac{\kappa}{2\cosh b_g}
  \exp[-dgr-cg b_g+z(ca-g)] .
$$

At $z=0$ the parameter $a$ has disappeared. Look again at the rates under load. Reversing the jump changes $g$ to $-g$ on the same route $c$. The term $zca$ has the same sign in both exponents and cancels from their ratio. Even the heat of an individual transition can miss the part of the rate that matters to the response.

The sum over routes tells a different story. It is proportional to $e^{-dgr-gz}\cosh(b_g-ga z)$. The combined rate of record flips in the repair model is proportional to $e^{-dgr}$. Checking the ratios for both kinds of flips gives the stationary weights

$$
\pi(g,r)\propto e^{dgr+gH(z)},\qquad
H(z)=z+\tfrac12\log\frac{\cosh(b_g+a z)}{\cosh(b_g-a z)}.
$$

<!-- turn -->

Sum over $r$. The factor $2\cosh d$ cancels, so $\mathbb E[g]=\tanh H(z)$. Differentiate at zero to get

$$
\left.\frac{\partial\,\mathbb E[g]}{\partial E}\right|_{0}
=\beta\nu(1+a\tanh b_g).
$$

Set $b_g=\log 2$, so $\tanh b_g=3/5$. At $a=1$ the slope is $8\beta\nu/5$. At $a=-1$ it is $2\beta\nu/5$. One machine responds four times as strongly as the other. In general the ratio is $e^{2b_g}$. Both machines can attain the same optimum for repairing their records.

We have come back to the lamp. The report has grown to include a law over entire histories. The next action is to put a weight on the machine. Individual histories vary, but a decoder given the same input law must have the same output law. It cannot return the two different slopes with certainty.

Now turn the question around. A future action can require a record of a difference. Can the need to keep a record alive ever force it to be indifferent to the order of two actions?

## Evidence and further reading

*The Cost of Measuring Geometry*, §§2–10 and 38–39, gives the service and small-interval expansions, building on causal diamond calculations by Roy, Sinha and Surya. Sections 11–16 give the repair model, conservative register and driven counterexample. These are conditional research arguments. The three-event laboratory, the optimized repair device and the conservative transducer need separate physical assumptions.

# A clock with no record of the order

You have two buttons. One advances every clock by the same amount. The other gives the clocks at one end of the room a little more time than those at the other. Press both buttons, then look for a trace of the order in which you pressed them.

There is no general reason for that trace to be absent. Let one button move a conveyor and the other lower a stamp. A glance at the position of the ink settles which button went first. Why should a clock be any less able to remember?

We will ask the clocks to keep something else safe. Each round some information about the order will be lost. By following what happens to two possible starting states, we can see which readings have any chance of surviving.

## Take out the common motion

Call the invertible maps for the two orders $A_s$ and $B_s$, where $s$ measures the size of a step. After either order, apply $A_s^{-1}$. In the first case the apparatus is back where it started. In the second it has made the residual move

$$
R_s=A_s^{-1}B_s.
$$

The compensation must work again on the next round. Assume the steps keep us within an allowed family of states, no usable tag of the order survives, and no intervention between rounds can change the two residual maps. Each round independently leaves the residual move with probability $0<q<1$. A motor that wears down or a controller that consults yesterday’s choice could invalidate this description.

Start one copy at $z$ and another one move ahead, at $R_s z$. After $m$ rounds their respective endpoint laws are those of $R_s^K z$ and $R_s^{K+1}z$, where $K$ has the binomial law with parameters $m,q$.

Suppose a reader at the end finds the apparatus three moves from $z$. Did it make three moves, or did it start one move ahead and make two? Even a perfect measurement of the endpoint has to contend with that ambiguity. Giving the reader the exponent itself can only help, since the exponent determines the endpoint.

## A calculation one can see

For four fair rounds the two distributions of exponents have weights

$$
\frac{1}{16}(1,4,6,4,1,0),\qquad
\frac{1}{16}(0,1,4,6,4,1).
$$

Line up the columns. The excess in the first row, in sixteenths, is one, then three, then two. The total, $6/16$, is the total variation distance, equivalently half the sum of all the absolute differences. It is also the height of the peak. For any unimodal sequence of probabilities the positive increments telescope up to the peak and the negative ones telescope back down.

<!-- figure shift -->

Move the row $k$ places to the right, one place at a time. By the triangle inequality, for starts $z$ and $R_s^kz$ and any terminal observation, even one of the whole accessible state,

$$
\operatorname{TV}(\text{two output laws})
\leq k\max_j\Pr(K=j).
$$

At fixed $q$ the largest binomial mass falls as $m^{-1/2}$. For adjacent starts the contrast therefore tends to zero. Now suppose that whenever two initial values of a reading $f$ differ, the final reader must retain some positive contrast for that pair, however many rounds pass. The only way to meet this requirement for the two starts above is to have

$$
f(R_s z)=f(z).
$$

The requirement to remember one thing has imposed an invariance. We used no metric on the state space and no linear or quantum model. What mattered was being able to repeat precisely the same experiment after the order record had gone missing. A reading outside the protection requirement can change freely.

## Small steps and a fourth power

If the clocks advance by very small amounts, an adjacent pair of starting states may already be too close to matter. We can ask for a comparison between starts whose readings stay a fixed distance apart. Suppose the two orders have the same first-order motion and write their leading discrepancy as

$$
R_s z=z+s^2 L(z)+O(s^3).
$$

Choose $z$ where the directional derivative $df_z(L)$ is nonzero. Take $k=\lfloor\tau/s^2\rfloor$ residual moves for a small fixed $\tau>0$. This is Euler’s method with mesh $s^2$. Under uniform local error bounds and a locally Lipschitz field $L$, the accumulated remainder is of order $s$ and the endpoint tends to the time-$\tau$ flow of $L$. For sufficiently small $\tau$ the limiting reading differs from its initial value.

The initial contrast now stays appreciable. The terminal contrast is at most of order $1/(s^2\sqrt m)$. Along runs with $m s^4\to\infty$, a uniform positive lower bound on that contrast is impossible. This conclusion requires a machine that can run that long and a guarantee that applies uniformly to the chosen pairs.

The fourth power has two sources. A step of size $s^2$ takes about $s^{-2}$ repetitions to accumulate a visible displacement. The spread of the hidden count grows only as the square root of the number of rounds. It takes about $s^{-4}$ rounds to cover the distance we have just made visible.

## Suppose a little evidence survives

Now let the reader have a record from *every* round. Let $B_j$ indicate whether the residual move occurred on round $j$ and let $Y_j$ be a noisy classical mark left by that choice. Assume the pairs $(B_j,Y_j)$ are independent across rounds and their laws do not depend on the input. Once the marks are read, how much uncertainty about the total count remains? Write

$$
u_j=\Pr(B_j=1\mid Y_j),\quad
V=\sum_j u_j(1-u_j),\quad v=\mathbb E V.
$$

Here $V$ is the conditional variance of the count $K$ and $v$ its mean over transcripts. Indeed the choices remain independent Bernoulli variables once the marks are given. Their sum has a unimodal mass function by preservation of log-concavity under convolution of nonnegative sequences without internal zeros. We can bound the peak using a single factor of the characteristic function,

$$
|1-u_j+u_je^{it}|^2=1-2u_j(1-u_j)(1-\cos t).
$$

Multiply the factors, take a square root and use $1-a\le e^{-a}$. On $[-\pi,\pi]$, $1-\cos t\ge2t^2/\pi^2$. Fourier inversion and a Gaussian integral bound every conditional point mass by $\sqrt{\pi/8}/\sqrt V$ for $V>0$.

Each summand of $V$ lies in $[0,1/4]$. Independence gives $\operatorname{Var}(V)\le v/4$, hence $\Pr(V<v/2)\le1/v$ for $v>0$. On the complementary event apply the conditional peak bound. Because both inputs have the same distribution of marks, the joint distance is the mean conditional distance. The result is

$$
\operatorname{TV}(\text{transcript and endpoint laws})
\leq\min\left(1,\frac1v+\frac{k\sqrt\pi}{2\sqrt v}\right).
$$

If the orbit is free and the endpoint reveals its index, the reader can also exploit a small residual variance. Subtract the conditional mean of $K$ from the observed index. The two possible means of this difference are zero and $k$. Use $k/2$ as a threshold. Conditional Chebyshev followed by averaging bounds the error under either start by $4v/k^2$.

For $k$ of order $s^{-2}$, $vs^4\to\infty$ erases the distinction. With a resolved orbit, $vs^4\to0$ permits recovery. These estimates leave a transition region.

## A single bit defeats the argument

Keep just one bit of the entire transcript, the parity of $K$. Assume at least two rounds and fair, independent choices. What can that bit tell us about the first round?

Fix the first choice either way. At least one other fair choice remains, so either parity is still equally likely. The same argument applies to every individual round. Yet for adjacent starts on a resolved free orbit, the reader need only compare two parities. If the endpoint index has the stored parity the start was $z$. If the parities differ the start was $R_s z$. The test never errs.

Conditioning on a global parity makes the choices dependent. Adding their individual posterior variances would give the wrong uncertainty for the sum. Here is the agreement bit of Chapter 5 again. Every part can remain obscure while the one fact we wanted about the whole is perfectly clear.

## A clock that would fail our test in flat space

Before making invariance a law for physical clocks, try it on a laboratory in flat spacetime. Start with a straight spatial line at a single time. Compare a uniform advance of duration $s$ with a normal advance whose profile $M(x)=b+ax$ is positive on the patch. For $a\ne0$ the latter takes the line to

$$
T=(b+ax)\sinh(as)/a,\qquad
X=((b+ax)\cosh(as)-b)/a .
$$

The spatial tangent is $(\sinh(as),\cosh(as))$. A uniform step after the tilted advance adds $s(\cosh(as),\sinh(as))$ in time and space. A uniform step first simply translates the tilted line upward by $s$. To compare at the same final position, correct the first height by the slope $\tanh(as)$ times the horizontal displacement. The time difference is

$$
s[\cosh(as)-\sinh(as)\tanh(as)-1]
=s[\operatorname{sech}(as)-1]=-\tfrac12a^2s^3+O(s^5).
$$

The quadratic discrepancy has vanished. A sufficiently good clock still sees the cubic one. If we demanded equality after *finite* steps even this flat laboratory would fail.

The next chapter tests an infinitesimal loop. Using repetitions to justify that test requires small steps, reliable compensation and access to both orders over the required lifetime. A clock that crosses the apparatus once might allow only order $1/s$ trials. The gap between that lifetime and $s^{-4}$ is a physical limitation of the argument.

## What can remain of a clock loop?

Imagine writing the address of a thermometer as the readings of three fields at its location. If the fields $\chi^1,\chi^2,\chi^3$ have independent gradients, those readings supply local coordinates. We can ask for the temperature at that address even after a change of map. Express the metric in the same coordinates, and for a density include the change of volume as well.

At a given coordinate point, a change in the address readings specifies a unique infinitesimal displacement $w$ through $d\chi^A(w)=\delta\chi^A$. Subtract the effect of that displacement from every field. By construction the three reference readings now stand still. The test is what happens to the thermometer, the rods and everything else.

If the protected readings separate the possible relational data and the repetition hypotheses apply, the remaining change at fixed addresses must vanish. Only one common spatial relabeling survives. A machine that protects a few counters may pass every test it faces without ever facing this one. How much can the stronger demand tell us about the motion of its parts?

## Evidence and further reading

*The Cost of Measuring Geometry*, §§40–42, gives a finite quantum argument using volume contraction and the separate nonlinear repetition theorem used here. See *How an Observer Builds a Standard*, §§29–29F, for incomplete routing records and delayed questions. The flat-space correction and finite travel time appear in *What the Clock Gives Back*, §§34–35. The parity counterexample identifies the independence assumption that carries the bound. This chapter gives mathematical derivations for the specified tests. The availability of those tests in a self-maintaining apparatus is open.

# The price of a common history

Imagine laying two transparent maps over one another. On each map a clock is marked wherever its hands gave a particular reading. The clocks advanced in one order on the first map and in the opposite order on the second. Slide the marks into agreement.

Now look through the two sheets at the rods, the matter under observation and the machinery that drove the clocks. Do *they* coincide? We have already used up our freedom to move the map. In a region where three readings specify a position, everything else must agree under the very same displacement.

How much of a law of motion could be fixed by that small word, *same*?

We will calculate the displacement and use it to compare two measurable coefficients. Between those calculations lies a longer classification argument. We follow its central step here and point to the proof in the clock supplement. It requires agreement under a common infinitesimal relabeling across a rich family of preparations. Chapter 12 offers a reason for such agreement if a separating family of readings survives repeated changes of order. The survival of one bit would leave nearly all these tests undone.

Two kinds of motion will occur at once. The *lapse* says how far each clock advances along the normal to a spatial slice. The *shift* slides the addresses along the slice. Each field has a partner, its canonical momentum, that helps determine the field’s rate of change. Constraints restrict which fields and momenta can be prepared together. Even turning one clock by hand while holding everything else fixed might violate a constraint.

## The cost of entry

We could perform the repetition experiment of Chapter 12 on a nonlinear system without ever assigning a distance to two points. Now we assume a continuum, three spatial dimensions, a positive metric $h$ on a smooth patch, its conjugate momentum density $\pi$ and a common unit of local duration. This is the strongest choice of physical setting so far.

We need names for the quantities a local clock may encounter. Write $\mu=\sqrt{\det h}$ for the volume factor and $P=\pi/\mu$ for the momentum per volume. In three dimensions the tensor $X=\operatorname{Ric}(h)-R(h)h/2$ contains the intrinsic curvature information. Here it enters as an allowed input to the dynamics.

An optional scalar $\phi$ has momentum per unit volume $p$ and spatial gradient $q$. Each record is itself a scalar field $\chi^A$, with momentum per volume $u_A$ and half the squared gradient $t_A=|d\chi^A|_h^2/2$.

A duration profile $N$ supplies the generator

$$
H[N]=\int N\mu\left[C(h,P,X,\phi,p,q)+\sum_A E(u_A,t_A)\right]d^3x .
$$

Read the two terms separately. The unknown smooth function $C$ may couple all its displayed inputs and has a nonsingular momentum Hessian. We exclude background tensors, derivatives of momenta and curvature, and second spatial derivatives of the scalars.

Each record contributes its own copy of the energy function $E$. The records admit independent tests within the available budget. We take $E(0,0)=0$, $E_u(0,t)=0$, $E_{uu}>0$ and $E_t>0$. On constrained preparations we also need an available channel whose energy at zero gradient grows without bound as its positive momentum increases.

Notice where we have put the clocks. They occupy a term in the generator. The very instruments by which we read the motion help produce it. A controller whose only instruction is to advance the entire apparatus by one tick would lack the independent variations this experiment needs.

## A way to measure the slide

Write $\delta_N F=\{F,H[N]\}$ for the infinitesimal advance of a quantity $F$. Take a constant unit advance near the region of interest and a variable profile $M$. The first difference of orders is measured by $\delta_M\delta_1-\delta_1\delta_M$ in the sign convention of the paper.

If only positive advances are available locally, add a positive constant to $M$. Its contribution to this bracket is zero, since a uniform advance commutes with itself. Subtract it in the calculation. At a point where $M=0$, put $m=dM$ and focus on one record, suppressing its index. The canonical equations give changes $\delta_M u=E_t\langle d\chi,m\rangle$ and $\delta_M(d\chi)=E_u m$. The loop on the record reduces to

$$
(\delta_M\delta_1-\delta_1\delta_M)\chi
=\partial_u(E_u E_t)\,\langle d\chi,m\rangle .
$$

Subscripts on $E$ denote partial derivatives. Compare the right side with the change $d\chi(w)$ caused by a displacement $w$. Three independent gradients give three projections of $w$ and therefore determine it. We can now set the clocks aside and read the metric.

Suppose the records indicate $w=B\nabla M$. Choose the profile $M$ to have zero value and zero gradient at the comparison point, leaving its Hessian $S$ arbitrary. The point itself stays put. Its neighbours can move, stretching the distances between them. In an orthonormal frame at the point the resulting metric change is

$$
BS+SB^\top .
$$

This is enough to recover $B$. If two candidates agree in every test, their difference $D$ satisfies $DS+SD^\top=0$ for every symmetric $S$. Taking $S=I$ makes $D$ skew. Then $DS=SD$. A diagonal $S$ with distinct entries forces $D$ to be diagonal too, and the only skew diagonal matrix is zero.

Hold the central data fixed. The metric coefficient of $S$ is then independent of the record settings. Whatever record we prepare within the allowed range must give the same $B$. In particular its gradient row $r$ obeys

$$
rB=\partial_u(E_u E_t)\,r .
$$

First prepare weak gradients at rest in independent directions. Let the other data absorb the remaining constraint budget. In the limit every direction has eigenvalue $c^2=E_{uu}(0,0)E_t(0,0)>0$. Consequently $B=c^2 I$.

Now vary a record. Its derivative $\partial_u(E_u E_t)$ must stay equal to $c^2$. Integrate at fixed gradient from zero momentum. The calibration $E_u(0,t)=0$ fixes the integration constant, so $E_u E_t=c^2u$. Dividing the generator by $c$ sets $B=I$ in the resulting time units.

What if the records could vary in momentum but felt no gradient? Take $E=u^2/2$. It is strictly convex in momentum and still gives $B=0$. The ability of a clock to sense its neighbours was part of the measurement.

## How the kinetic term is selected

The clock test has fixed a displacement. To find out what it says about the cost of changing the metric, we need one quantity that can be varied and another that stays still. Pass from momenta to velocities by writing

$$
Z=C_P/2,\qquad v=C_p,\qquad
L=2P:Z+pv-C .
$$

The colon contracts the two tensor indices. The nonsingular Hessian makes this change from $P,p$ to $Z,v$ locally invertible. For symmetric three-by-three matrices write $A\mathbin{\#}B=\operatorname{cof}(A+B)-\operatorname{cof}A-\operatorname{cof}B$. In this dimension each cofactor is quadratic, so this cross term is bilinear.

Return to the test with Hessian $S$. The calibrated loop forces $\delta_M Z=S$ and $\delta_M v=0$. The principal second-derivative variation of intrinsic curvature gives $\delta_M X=Z\mathbin{\#}S$. We can recognize that variation in another guise. It is the change in $\operatorname{cof}Z$ when $Z$ changes by $S$. Thus

$$
Y=X-\operatorname{cof}Z
$$

stays still while all six independent entries of $Z$ can vary. The momentum equation supplies $2\delta_M P=L_X\mathbin{\#}S$. Take the test in two arbitrary symmetric directions $U,S$ and commute the derivatives. Writing $K$ for the derivative of $L_X$ with respect to $Z$ at fixed $Y$, we get

$$
K(U)\mathbin{\#}S=K(S)\mathbin{\#}U .
$$

The algebra lemma in the clock supplement makes $K$ a scalar multiple of the identity on this six-dimensional space. This is where the calculation on the page hands over to the classification proof in §§4–5 of the supplement. Integrability ties the allowed curvature and velocity terms together. Tests with nonzero first gradients remove the remaining variable coefficient. Up to boundary terms the gravitational part is a constant multiple of $\operatorname{tr}(X+\operatorname{cof}Z)$. Each of those eliminations needs an argument beyond the Hessian test.

We can verify the combination it leaves. In three dimensions $\operatorname{tr}X=-R(h)/2$. Diagonalize $Z$. The trace of its cofactor is the sum of the three pairwise products of eigenvalues, or $[(\operatorname{tr}Z)^2-Z:Z]/2$. Absorbing the common factor into a constant $\alpha$ gives the gravitational Lagrangian per unit volume

$$
\mathcal L_g=\alpha\left[R(h)+ Z:Z-(\operatorname{tr}Z)^2\right].
$$

The same nonzero number $\alpha$ now appears twice. It sets the coefficient of spatial curvature and the scale of the kinetic term. If we change the cost of shearing the surface independently of its curvature, the clocks and rods may no longer agree about how to align the maps.

## Two ways through the last step

In the first route, the theorem assumes the total normal and spatial momentum constraints and their preservation. It tests configuration readings on a rich constrained family, on an open branch with the central contribution $C<0$. The supplement initially uses an extra scalar channel to balance energy while three gradients establish coordinates, then gives a three-channel version.

A second route asks more of the instruments. They must also test the momentum densities, holding the inferred displacement fixed when comparing tensor values. The family must stay admissible under the advances and permit the specified local variations. On this route the density comparison forces the spatial constraint. Its preservation yields the normal constraint. The added power lies in a very particular measurement, the ability to tell transport of a density from transport of a scalar.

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

The instruments belong in $T_{\mu\nu}$. In units with $c=1$ the usual positive branch has $1/G=16\pi\alpha$. Synchronization alone fixes neither the sign nor the magnitude of the coupling. Allow second derivatives of a scalar and a variable curvature coupling can enter. Even within the specified class, sharing a geometry leaves room for disturbances to travel at different speeds in different media.

## An experiment with two bills

Imagine dividing a laboratory in two. One team measures the energy of stationary curved rooms. The other measures the inertia of rooms that change shape without changing volume. Neither team sees the other’s data. Can the first predict what the second will find?

For a prediction we need a physical identification. The price $e$ per receipt in Chapter 11 must perturb the **same conservative generator** that advances the clocks. Keep the proper number density $\rho$ of samples, interval size $\ell$, units and other responses fixed throughout a uniformly calibrated family. Exclude any additional price-dependent curvature term.

For the static comparison choose an ultrastatic patch $g=-dt^2+h_{ij}(x)dx^i dx^j$. The spatial metric is time independent, the lapse is one and the shift zero. The time components of curvature vanish, so the spacetime scalar measured in Chapter 11 equals $R(h)$. Instantaneous rest alone would leave second time derivatives free. Subtract the flat receipt term $67/70$ per sample at fixed proper volume. The coefficient of spatial curvature in the generator is $c_R=-\alpha$. The incremental change from the small-interval statistic is $-e\rho\ell^2 R/11025$ at this order. Comparing coefficients at zero price gives

$$
\left.\frac{\partial \alpha}{\partial e}\right|_0=\frac{\rho\ell^2}{11025}.
$$

Now use flat spatial slices for a second comparison. Choose $h=\operatorname{diag}(e^{2s},e^{-2s},1)$ with unit lapse and zero shift. Here $s$ measures the shear. The exponentials are independent of the receipt price. The three eigenvalues of the mixed normal rate are $\dot s,-\dot s,0$. The kinetic term is $2\alpha\dot s^2$. If we call its coefficient in the convention $\tfrac12 K_s\dot s^2$ the shear inertia, we obtain

$$
K_s=4\alpha,\qquad
\left.\frac{\partial K_s}{\partial e}\right|_0=\frac{4\rho\ell^2}{11025}.
$$

Before opening the two sets of measurements, write down $K_s'=-4c_R'$. The sign comes from the generator. The factor four comes from our shear coordinate. Calling $2s$ the shear would divide the inertia by four. The fourfold response in Chapter 11 arose from an adjustable drive and has a different origin.

Both teams could agree perfectly on this ratio and still refute the proposed receipt mechanism. The canonical form already fixes the ratio. What the receipt model adds is the **absolute slope** $\alpha'=\rho\ell^2/11025$, with $\rho$ and $\ell$ measured independently. We must fit the coefficients while controlling other contributions. A freely shearing vacuum need not satisfy the constraints, and a change in cooling power alone would tell us neither slope.

## Where a clock can push back

The lamp and the load taught us to look for a difference that a later action could expose. The clocks asked us to find a difference that the apparatus must be able to disregard. The two demands meet in the experiment we have just described.

To perform it, we would have to make and repair the records that serve as coordinates, supply the hidden orders and their compensation, and let the price of those same records change the generator we measure. Only then would the two slopes test a common mechanism.

A smaller experiment lets us feel one difficulty immediately. Where should we look for a force if the clock brings everything we are watching back to its starting point?

Look at what made the journey possible. Couple a phase-locked oscillator to a weighted load $Q$ and let a rotor carry the live fields out and back. In the Hamiltonian of *What the Clock Gives Back*, §§38–40, the rotor angle $\theta$ advances at frequency $\omega$. The live data $z$ follow the flow of a generator $\mathcal G$ for an effective time $s(1-\cos\theta)/\omega$. After one full turn this time is zero again. The oscillator’s rotating momentum, however, has changed by minus the impulse

$$
I(s)=\frac1\omega\int_0^{2\pi}Q(z(\theta))\,d\theta .
$$

The impulse repeats with the same phase. At $k$ turns its energy is $k^2 I(s)^2/(2M)$ for mass $M$, starting at rest. A usable reserve $E_s$ forces $|I(s)|\leq\sqrt{2ME_s}/k$. Expand the flow for small $s$. The mean of $1-\cos\theta$ is one, so

$$
\frac{\omega I(s)}{2\pi}=Q(z_0)+\frac{s}{\omega}X_{\mathcal G}Q(z_0)+O(s^2).
$$

If the right side of the impulse bound is $o(s)$ along the operating family, both displayed coefficients must vanish. The fields can come home on every turn while their controller runs out of energy. This diagnostic still depends on the preparation, the phase lock, access to enough settings and above all the coupling to $Q$. How much could the survival of even one bit tell us about what a contact feels?

## Evidence and further reading

*The Cost of Measuring Geometry*, §§17–27, 34 and 40–42, and its supplement *Clock dynamics*, §§2–8, give the canonical argument, its two hypotheses on the data, and the comparison of coefficients. The derivation belongs to the tradition of reconstructing dynamics from the consistency of hypersurface deformations. The local classification is a manuscript result in a specified canonical class. Its realization by one autonomous microscopic system remains an open problem.

# What one bit can force

I give you a box of a hundred interacting qubits and a complete description of its Hamiltonian. You may choose the input and build a reader. Just before you read, I cover one qubit and tell you which one it is.

Here are two orders for that same box. Keep one bit perfectly readable whenever I call for it during an interval. Or keep fifty bits readable with a probability of error below two parts in a trillion at the time I choose. In both orders you get a single read.

For a broad family of boxes you can fill the second order and must decline the first. The difference lies in a word that usually sounds like praise. Here *perfectly* is a mathematical condition, and even one missing site can make it impossible.

## What a missing site can hear

Let $G$ be the time-independent Hamiltonian. Prepare either $x$ or $y$, two pure states. Perfect readout after one site is lost requires orthogonal supports on the accessible sites. Expand each evolved vector in a basis of the missing qubit. Its two coefficient vectors span the corresponding accessible support. So each coefficient for $x$ must be orthogonal to both coefficients for $y$. We can put any operator $A$ we like on the missing qubit and still obtain

$$
0=\langle y|e^{itG}(I\otimes A)e^{-itG}|x\rangle
 =\sum_{ij}e^{it(E_i-E_j)}\bar y_i A_{ij}x_j ,
$$

where $x_j,y_i$ are energy coordinates and $A_{ij}$ is the matrix element of the extended operator between the corresponding energy eigenvectors. Even a reader that changes with the time of the call needs this equality throughout the interval.

Suppose the energies are simple, all ordered nonzero gaps are distinct and one such $A$ has every off-diagonal entry nonzero. Each nonconstant frequency in the sum then has just one possible source. Differentiate at an interior point, starting with the value itself. The resulting Vandermonde system separates the distinct frequencies, so $\bar y_i x_j=0$ whenever $i\ne j$.

Choose an occupied line $j$ of $x$. It is the only possible line for $y$. Applying the same argument in reverse leaves $x$ on that line too. The supposed messages differ at most by a phase. Mixing inputs cannot help, since the output support of every positive-weight component lies inside that of the mixture.

These spectral conditions hold generically in the connected qubit graphs treated in *What One Bit Forces*. There, generic means outside a proper real algebraic exceptional set among the allowed one-site and edge coefficients. Symmetries can put a particular device inside that exception.

## How fifty bits slip through

A different construction starts with the energy lines themselves. Set $D=2^n$ for $n$ qubits and sort some of the lines into $L$ groups of $r$ eigenvectors each, with $Lr\le D$. A message names a group. Free evolution can change every relative phase within the group without ever changing the label. Our task is to read that label through the remaining $n-1$ sites.

Assign the labels one at a time. Suppose we have used $j$ of them. For each site $e$ that might go missing, let $P_e$ project onto the span of the earlier groups’ supports after that loss. In the basis expansion above each pure state contributed at most two vectors, so $\operatorname{rank}P_e\le 2jr$. Score an unused energy vector $v$ by the total overlap it would have with the old labels,

$$
s(v)=\sum_e \langle v|P_e\otimes I_e|v\rangle.
$$

We can find inexpensive vectors without knowing anything about the shape of a single eigenstate. Sum the scores over a complete energy basis. For each site the trace of $P_e\otimes I_e$ is at most $4jr$. At most $4njr$ of total score is therefore available to the $D-jr$ unused vectors. The $r$ cheapest together cost at most $4njr^2/(D-jr)$. Give them the next label.

Fix the missing site. As each new group joins the list, assign it the part of the enlarged support orthogonal to the old one. The only possible error on a new input is a projection into that old space. Later additions are orthogonal to the whole space we have just built.

What about a superposition of the new vectors? Compress $P_e\otimes I_e$ to their span. Its largest eigenvalue is at most its trace, which is bounded by the total score we just paid. This covers every superposition and therefore every possible time of the call. Assign any unused space arbitrarily.

The result is one fixed decoder for each missing site. The largest upper bound occurs at the last group,

$$
\Pr(\mathrm{error})\le
\min\left\{1,\frac{4nr^2(L-1)}{2^n-r(L-1)}\right\}.
$$

Put $n=100$, $r=2$, $L=2^{50}$. The fraction is below $1.43\times 10^{-12}$. This construction works for every Hamiltonian in the model. Its decoder could be enormously expensive and the encoding depends on the box. The guarantee covers a single read of a classical label. Preserving a relative phase between *different* labels would require more.

<!-- figure access -->

In the first argument we used only that a matrix element was nonzero. We never asked whether it was large enough to spoil a measurement at any prescribed accuracy. Fifty bits fit in that distinction. A theorem about perfect records, by itself, can tell us very little about the useful life of a physical recorder.

## Lose a time instead of a site

I take my hand away from the missing site. You may now read the entire box. This time I withhold one entry from the logbook. An extra interaction $C$ acted once during storage, and the entry would have told you when.

Let its delay $u$ and duration $v$ have an input-independent distribution whose support contains an open region inside $0<u<u+v<T$. No other timing record is available. After removing the known final free evolution, the possible operations are

$$
V(u,v)=e^{iuG}e^{ivG}e^{-iv(G+C)}e^{-iuG}.
$$

Average the output density matrices over this schedule. Can we find even one pair of inputs that the reader can still tell apart perfectly?

**One-contact theorem, in the stated model.** Fix any connected graph on $n\ge7$ qubits. For generic $G$ with arbitrary one-site terms and pair terms along that graph, the answer is yes precisely when

$$
 C=aG+bI,\quad a,b\in\mathbb R .
$$

The contact $C$ may be any Hermitian sum of a scalar, one-site terms and two-site terms, even on pairs absent from $G$. The quantifier matters. Choose a generic $G$ once. A designer can study it in full before specifying $C$. Even with this advantage the designer has only the two parameters in the display.

The easy direction takes two energy eigenlines as messages. The contact can turn their phases without moving either line. For the converse we will look for an energy line that both messages could reach. Even one such shared destination will spoil perfect decoding.

## Why the neighbors matter

First take the linear span of the possible $V(u,v)$. Any linear functional vanishing on the open set of schedules vanishes on the entire family by real analyticity, and hence on its derivatives. In finite dimension these functionals determine the span. It contains the identity and

$$
 i\partial_v V(u,0)=e^{iuG}Ce^{-iuG}.
$$

As before, distinct nonzero energy gaps let us separate the individual frequencies. Each nonzero off-diagonal entry $C_{ij}$ puts the matrix unit $|i\rangle\langle j|$ in the span. The derivative at zero serves to identify a vector space. The laboratory never has to make a pulse of zero duration.

Draw a graph with an energy line at each vertex. Join $j$ to $i$ whenever $i\ne j$ and $C_{ij}\ne0$. If the input $\rho$ occupies $j$, meaning $\rho_{jj}>0$, the support of the averaged output contains *every* neighbour of $j$.

To see this, take a vector in the kernel of the averaged state. The integrand of its expectation is a squared norm. By positivity and continuity the vector is orthogonal to the image of $V\sqrt\rho$ throughout the support of the timing law. The same holds for every matrix in the span in place of $V$. Put in $|i\rangle\langle j|$. Its product with $\sqrt\rho$ has image exactly line $i$.

Choose one occupied line from each input. Any common neighbour belongs to both output supports. Even if the two chosen lines coincide, a single neighbour of that line suffices to rule out perfect readout.

The remaining work is to show how difficult it is to keep two lines apart. The spectral theorem in §10 of *What One Bit Forces* takes two distinct centres and $q_n=3n^2-n-22$ other energy lines. Assign each target to either centre. If both directed entries between each target and its assigned centre vanish, the contact lies in the span of $I,G$.

Suppose a Hermitian contact lies outside that span. Each target failing to be a common neighbour is missing at least one edge. Assign it to a centre for which the edge is missing. Hermiticity makes the reverse entry vanish too. There can be at most $q_n-1$ such targets, by the theorem. Of the $2^n-2$ potential neighbours at least $2^n-1-q_n$ remain. Already at seven sites that is nine. If both inputs occupied the same line, choose any other line as the second centre.

The computer checks exact rank witnesses on the eleven seven-vertex trees. Continuation of energy labels and induction by adding a leaf carry the result to generic coefficients and larger networks. Those steps require the proof in §§11–19.

## What it costs to remove the schedule

We have taken away the timing record but still asked someone to arrange the contact. Can the apparatus itself make the times uncertain? In *The Cost of Returning Ready*, a cursor travels on disjoint paths. For a live system of dimension $D$ there are $4D^2+2$ paths with $D^2$ sites apiece. The cursor starts at their origins with equal weights, independently of the message. The whole system evolves under

$$
 I\otimes G+A\otimes I+B\otimes C .
$$

Here $A$ carries site energies and nearest-neighbor hops, and $B$ modulates hops. Discard the cursor at the read. Theorem 18 says that for almost every such design in an open bounded parameter box, simultaneously for all Hermitian $G,C$ of that dimension and all positive observation times, a perfect bit survives precisely when $G,C$ have a common nontrivial reducing subspace. This means that both matrices preserve that subspace and its orthogonal complement.

To see one direction, prepare one message on either side of the split. No term in the Hamiltonian moves the live material across it. The converse uses the rank argument of §§32O–Q.

Count the sites that replaced the schedule. The cursor needs $(4D^2+2)D^2$ of them, exponential in the number of live qubits. A hop controlled by a two-site contact can also cost a three-site interaction in the enlarged system.

<!-- turn -->

For the generic network considered above, $G$ has simple spectrum. A common reducing subspace must therefore be spanned by energy lines. A nontrivial split would disconnect the neighbour graph, which forces $C=aG+bI$ by the spectral result. The cursor tests whether there is a split. The network theorem tells us which contacts can leave one.

A silent probe passes that test. Set $a=0$ and the probe need feel nothing of the live material. Even a handle that rotates the whole generator by a unitary has a first variation given by a commutator with zero diagonal on every energy line. If that variation is affine in $G$, then $aE_i+b=0$ at two distinct energies forces $a=b=0$.

To measure the force of Chapter 13 we would have to explain why the probe responds at all. For our last experiment we will take away one more freedom, the ability to choose a fresh input.

## Evidence and further reading

*What One Bit Forces*, §§2–8 and 10–23, gives the two readout questions, computer-assisted spectral argument and uniform approximation results. Sections 31–33 discuss internal translations. The finite certificates in the companion check integer ranks and coverage. *The Cost of Returning Ready*, §§32N–T, gives the autonomous test. These are manuscript results. The next chapter identifies the parts of a different return experiment checked in Lean.

# The experiment that chooses its own input

Most of the readers in this book have enjoyed an extraordinary privilege. They could try another input. A second switch, a different load, a clock given a little more time at one end of the room. Even the last chapter let us design two messages.

Send a single packet into an apparatus and close the entrance behind it. Each time the packet completes a circuit, some of it may escape. Whatever comes back will be the input for the next circuit. No one outside can choose the second question.

How much can the apparatus learn about its own two routes in this way?

## One entrance, two routes

Let $U,V$ be linear isometries on the same real or complex inner product space. A balanced splitter sends a unit packet $\psi$ along the two routes in equal parts. A second splitter recombines them, sending the sum back to the entrance and the difference out through a side port. Together the splitters give

$$
K=(U+V)/2,\qquad L=(U-V)/2 .
$$

Assume that each escaped portion has its own outgoing mode and stays outside for the duration of the experiment. There is no need to inspect the side port after every lap. After $N$ laps the total probability lost from the returning path is

$$
p_N=1-\|K^N\psi\|^2
   =\sum_{k=0}^{N-1}\|LK^k\psi\|^2 .
$$

Apply the parallelogram identity to get $\|Kx\|^2+\|Lx\|^2=\|x\|^2$, then subtract consecutive squared norms. The sum has a useful feature. No term can hide a loss on an earlier lap.

If the sum is zero, $L$ annihilates every returning packet. Since $K+L=U$, on each such packet the whole apparatus behaves exactly like the first route alone. We can replace the unknown inputs $K^k\psi$, one at a time, by $U^k\psi$. The same induction in reverse gives sufficiency. By linearity,

$$
p_N=0\quad\Longleftrightarrow\quad
U=V\ \text{on}\ \operatorname{span}\{\psi,U\psi,\ldots,U^{N-1}\psi\}
\quad(N\geq1).
$$

Watch the apparatus choose three questions. Let $U$ cycle the basis $e_1,e_2,e_3$. Let $V$ agree on the first two vectors and send $e_3$ to $-e_1$. Enter at $e_1$. The sum port returns $e_2$, then $e_3$. On the third lap the amplitudes arrive with opposite signs. The entire packet leaves by the side port.

<!-- figure returns -->

A single packet can test equality on a $D$-dimensional space in $D$ lossless laps if its first $D$ inputs span the space. Now set $U=I$ and let $V$ change only the sign of $e_3$. Start again at $e_1$. An eternity of returns will never test $e_3$.

We know exactly how much the silence at the side port has told us. It certifies agreement on the directions the packet has visited.

## What a nearly perfect return buys

With a small leak, the next question drifts a little from the one we meant to ask. Let $a_k=K^k\psi$ be the actual input and $b_k=U^k\psi$ the input along the first route. Since $K=U-L$, the next discrepancy is at most the present one plus $\|La_k\|$. Sum from the common start and apply Cauchy–Schwarz. We get $\|a_k-b_k\|^2\le k p_N$ for $k\le N$, and hence

$$
\sum_{k<N}\|a_k-b_k\|^2\le \tfrac12 N(N-1)p_N .
$$

How well do the intended inputs cover the space? In finite dimension form the matrices of columns $A=[a_k]$ and $B=[b_k]$ for $0\le k<N$. The least total squared overlap of a unit direction with the intended inputs is the smallest eigenvalue $\lambda$ of $BB^\dagger$. Suppose $\lambda>0$. The reverse triangle inequality gives

$$
\|A^\dagger x\|\ge
(\sqrt\lambda-\sqrt{N(N-1)p_N/2})\|x\|.
$$

We used the summed square bound to control the operator norm by the Frobenius norm. If the parenthesis is positive, apply the inequality to each conjugated row of $U-V$. Since $\|(U-V)A\|_F^2=4p_N$, we obtain

$$
\|U-V\|_F\le
\frac{2\sqrt{p_N}}{\sqrt\lambda-\sqrt{N(N-1)p_N/2}} .
$$

The denominator measures a weakness of exact tests. A direction can belong to the span through a component so small that even a minute leak could conceal a large error there. When the parenthesis ceases to be positive, the estimate no longer certifies agreement.

## A failure light that never comes on

The side port spent a fresh outgoing mode on every lap. Close the apparatus completely. Give it one binary flag and leave that flag inside, free to turn on and off. In the ready and failed sectors the fixed Hamiltonian has blocks

$$
\mathbb H=\begin{pmatrix}G&A^\dagger\\ A&B\end{pmatrix}.
$$

Here $A$ couples ready to failed. Start with the ready packet $\psi$ and suppose the failure light stays exactly dark throughout an open time interval. In a finite system each failed amplitude is analytic in time, so it must vanish identically. With no amplitude returning from the failed sector, the ready component is $x(t)=e^{-itG}\psi$. The other block equation now says $Ax(t)=0$. Separating frequencies shows that the contact annihilates every occupied energy projection of $\psi$.

Now use the generic network from Chapter 14. If $A$ is Hermitian up to a common phase and has at most two-site terms on the live qubits, even one dark energy line means that the corresponding Hermitian operator shares that line with $G$. It must be affine in $G$. Killing two lines of different energies forces both coefficients to vanish. An evolving superposition that keeps the flag exactly dark therefore rules out any such nonzero coupling.

If the entire enlarged Hamiltonian is pairwise, an off-diagonal term that flips the flag has only one live site left to act on. The resulting $A$ can be complex. The separate one-site image condition in the spectral proof says evaluation on an energy line is injective for that operator class. Then one dark line suffices. The failed block may still have entirely different dynamics. Only transfer between the blocks is excluded.

## The penalty for a small leak

How much time must a light that *can* turn on spend lit? Let $G$ have simple spectrum with minimum gap $\delta>0$ and let the full Hamiltonian $\mathbb H$ have spectral width $W$. On normalized ready energy lines define $m=\min_i\|Ae_i\|$. For a normalized total eigenvector $(x,y)$ of energy $z$, choose the nearest ready energy $E_i$. Every other ready energy is at least $\delta/2$ from $z$. The two block equations then imply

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

A small gap, a nearly dark energy line or a badly detuned flag can make this estimate weak. More important, the fraction of time the light is on says nothing by itself about whether the machine dies. We have yet to specify what it does when the light comes on.

## Can the packet select its own reference?

A packet that stays on one ray can escape almost every test. What if one half of the apparatus, left to itself, eventually forgets every initial condition? Can a pair of carriers still keep a joint state alive? We return to a device that can lose a packet and specify how the second carrier receives it.

Arrange the joint amplitudes of two carriers in a $d$ by $r$ matrix $X$, normalized by $\operatorname{tr}(XX^\dagger)=1$. On the first carrier an emitter divides the packet among messages $j$ using matrices $A_j$. On the second a receiver accepts a coherent combination specified by $B_j$. We use

$$
\sum_j A_j^\dagger A_j=I_d,\qquad
\sum_j B_j^\dagger B_j=I_r,\qquad
K(X)=\sum_j A_j X B_j .
$$

Stack the $A_jX$ horizontally to form $Y$ and the $B_j$ vertically to form an isometry $B$. The normalization of the emitter gives $\|Y\|_F=\|X\|_F$. The receiver keeps $K(X)=YB$. To see exactly what it discarded, project each row of $Y$ onto the accepted space. The retained rows form $YBB^\dagger$ and the squared norm lost is $\|Y(I-BB^\dagger)\|_F^2$.

**A probability of two.** In an earlier formulation the last factor in the update was $B_j^\dagger$ with the normalization just displayed. Try $A_j=B_j=|0\rangle\langle j|$ for $j=0,1$ and $X=I/\sqrt2$. Each normalization sum is the identity. Yet the misplaced adjoint gives $\sqrt2|0\rangle\langle0|$, with squared norm two. The update above instead gives $|0\rangle\langle0|/\sqrt2$ and probability one half. The convention with a final adjoint is possible only if we change the receiver normalization to match it.

Now ask for a joint state that comes back on every pass up to a phase, $K(X)=zX$ with $|z|=1$. There is no loss, so $Y=YBB^\dagger=zXB^\dagger$. Every block of this one equality gives a constraint,

$$
 A_jX=zX B_j^\dagger .
$$

Multiply each side by its adjoint and sum over messages. The first marginal $\rho=XX^\dagger$ must be stationary under the free emission channel $\mathcal E(S)=\sum_j A_j S A_j^\dagger$. If the channel mixes to a unique full-rank state, $\rho$ has rank $d$. Yet a $d$ by $r$ matrix $X$ can supply rank at most $r$. The receiver must have at least as many dimensions as the emitter.

For $r=d$ write $X=\sqrt\rho\,W$ with $W$ unitary. Rearranging the same equality gives

$$
 W B_j W^\dagger=z\sqrt\rho\, A_j^\dagger\rho^{-1/2}.
$$

Apart from the shared phase, this is the stationary reverse of the emitter. To check its normalization, multiply the adjoints by the operators, sum, and use $\mathcal E(\rho)=\rho$. At equal dimensions the requirement that *one* joint state return has fixed the entire receiving operation up to a choice of frame and phase. When $\rho=I/d$ the pair is maximally entangled. Otherwise its squared Schmidt coefficients are precisely the stationary weights.

## What if nothing prepared that mode?

So far we have used a persistent state to infer the receiver. Turn the argument around. Build the matched receiver with $r=d$, then let a different packet arrive. Since $X$ is invertible we can write every input matrix as $ZX$. Repeated substitution gives

$$
 K^N(ZX)=z^N\mathcal E^N(Z\rho)\rho^{-1/2}W .
$$

Suppose $\mathcal E^N(S)\to\rho\operatorname{tr}S$. After removing the common phase, the surviving vector tends to $X\operatorname{tr}(Z\rho)$. For a normalized input the limiting success probability is $|\operatorname{tr}(X^\dagger ZX)|^2$.

Even a product input with nonzero overlap approaches the same joint ray *conditional on survival*. The price is in the discarded outcomes. An orthogonal input has limiting success probability zero.

This gives us a useful test on a selected pair. Let a disturbance on the first half have operators $D_l$ with $\sum_l D_l^\dagger D_l=I$. Apply it once, then allow the unaltered return to run. Sum the asymptotic surviving weights for the alternatives $D_lX$. The answer is

$$
 \sum_l|\operatorname{tr}(\rho D_l)|^2 .
$$

This is the entanglement fidelity. For one small unitary $e^{-is^2R}$ with Hermitian $R$, expansion of the trace gives a loss of $s^4[\operatorname{tr}(\rho R^2)-(\operatorname{tr}\rho R)^2]+O(s^8)$. Odd powers of $s^2$ cancel in the absolute square. Full rank makes the variance vanish only for scalar $R$. One selected pair can detect every nontrivial infinitesimal change of this kind. It cannot see a common phase.

## A guarantee over a finite run

A finite experiment need never encounter an exact eigenmode. Let a pure joint packet attempt $N$ returns, with positive probability $s_N$ of surviving them all. Set $s_0=1$. Write $Y_t$ for the normalized first marginal after $t$ successful returns and let $d_t=\tfrac12\|Y_t-\rho\|_1$. Suppose $\mathcal E^h$ contracts trace distance by a factor $c<1$ for an integer $h\ge1$.

There is a tension between two facts. If the receiver accepts almost everything, it scarcely changes the emitter’s marginal. If the receiver is too small, that marginal must keep away from the very state to which the emitter would take it.

The emitted vector and its normalized projection onto the accepted space have overlap $\sqrt{s_{t+1}/s_t}$. Tracing out the receiving side cannot increase the distance. Put $\eta_t=\sqrt{1-s_{t+1}/s_t}$. Then $Y_{t+1}$ is within $\eta_t$ of $\mathcal E(Y_t)$, and $\sum_{t<N}\eta_t^2\le-\log s_N$. Here the logarithm is natural. Iterating for $h$ steps gives

$$
 d_{t+h}\le c d_t+\sum_{j=0}^{h-1}\eta_{t+j}.
$$

Take the Euclidean norm of the sequence through time $N-1$. The initial $h$ entries cost at most $\sqrt h$. The remaining entries are bounded by a shifted copy with factor $c$ and $h$ shifted copies of the errors. The triangle inequality gives

$$
(1-c)\left(\sum_{t<N}d_t^2\right)^{1/2}
\le\sqrt h+h\sqrt{-\log s_N}.
$$

With a receiver of dimension $r<d$, the marginal of the pure pair has rank at most $r$ at every successful return. Test whether the state lies in its support. The answer is certain for $Y_t$, while $\rho$ puts at most the sum of its largest $r$ eigenvalues there. Call the remaining mass $\tau$. The trace distance must therefore satisfy $d_t\ge\tau$ on every round. Substitution gives

$$
s_N\le\exp\left[-\left(
\frac{\max\{0,(1-c)\sqrt N\,\tau-\sqrt h\}}{h}
\right)^2\right].
$$

At fixed $\tau>0$, $c<1$ and $h$, the bound eventually falls exponentially with the number of returns. The lifetime penalty comes from mixing, the purity of the retained branch and permanent loss of rejected outputs. A receiver that can recover those outputs or use additional feedback faces a different experiment. Here $-\log s_N$ measures lost probability. We have assigned it no heat cost.

## Back at the door

At the door we were free to ask about either switch. Here no one handed the receiver a list of questions. The returning packet chose the next input, and the directions it visited determined which disagreements could cost it a return. Once the emitter mixed to a full-rank state, the survival of a single joint mode fixed the matched receiver at equal dimensions.

One freedom remains so familiar that we might have missed it. In every circuit we knew which exit led back to the entrance. What becomes of a record when the route home is itself allowed to change?

## How far can a question reach?

Here is a last experiment you can do with a pencil. Draw a ring of cells. In cell $i$ put a black point $B_i$ and a white point $W_i$. Join $B_i$ permanently to $W_i$ and $W_{i+1}$, with indices taken modulo the number $N$ of cells. Give each black point except $B_0$ one more thread. At first it runs to the white point in the same cell, beside a permanent thread. The white point $W_0$ has a vacant place.

Move a neighbouring mobile thread into the vacancy. The place it leaves is the new vacancy. Repeat in either direction. Each step asks only a neighbour to move. After a long sequence of steps, what could you find out about the whole drawing by following just two threads?

Count the black points reachable in two contacts from a black starting point, including the starting point itself. On a honeycomb you have three choices for the first contact. From each white neighbour there are two ways forward and one way back. The six forward destinations are distinct. Your count is seven.

Now suppose that somewhere on the ring, perhaps quite far away, a mobile thread still duplicates a permanent one. Your count cannot reach seven. Here is the short proof.

Label the offset of a thread from $B_i$ to $W_j$ by $j-i$. The permanent offsets are zero and one. In the vacancy motion the mobile offsets at any one time have the form $s$ or $s+1$ for a common integer $s$. During one sweep the vacancy advances each mobile endpoint once before advancing any of them twice. A reversal retraces the preceding move. This is the particular order inherited from the ring.

A duplicate forces one of $s,s+1$ to equal zero or one modulo $N$. All offsets, permanent and mobile, then lie in one of two short lists,

$$
\{-1,0,1\}\qquad\text{or}\qquad\{0,1,2\}.
$$

Crossing to white and back subtracts two entries from the same list. Only $-2,-1,0,1,2$ remain. You can reach at most five black points, including your own. Interchanging the colours gives the same bound.

A reader who counts seven has learnt that **nowhere on the ring does a mobile thread duplicate a permanent one**. The reader has sent no message to the far side. The allowed history of the threads made some pairs of local and distant arrangements impossible. On a graph whose edges could be chosen independently, the inference would fail.

## What the old contacts can hold

The counting argument also sharpens an energy bound. In a quantum version of the ring the vacancy hops at rate $\kappa$ and work on a contact has strength $h$. At half filling there are $N$ excitations on $2N$ sites. Consider two preparations at this same charge, with the same initial matching and the same Hamiltonian. A measurement of the occupation of any one site gives a fair bit in either preparation.

For the first, choose the occupied sites uniformly at that charge and fix any binary word in the old records. With $h/\kappa=N^{-24/25}$ and $\kappa T=N^{26/25}$, a typical point at time $T$ lies in a honeycomb neighbourhood of radius $R=o(N^{1/25})$ with probability tending to one. Work has time to accumulate, since $hT=N^{2/25}$ grows without bound.

For the second, put one excitation in each cell and prepare the within-cell correlations and the records specified in the paper. The paired threads can now carry an extensive amount of work energy that the fully separated contacts cannot accommodate. The spectral estimate bounds the probability of having no duplicates by $e^{-\alpha N}$ for some $\alpha>0$ and all sufficiently large $N$, uniformly in the observation time. By our pencil calculation the same bound applies to finding even one radius-two honeycomb anywhere.

Watch the first step closely. At time $1/(10\kappa)$, when $h\le\kappa$, the probability of the table one step backwards is at least $1/400$ for every input at the initial table. In that table $B_1$ has three different neighbours, $W_0,W_1,W_2$. The first branching is possible even in the second preparation. The difficulty begins when the branches try to continue.

The spectral bound concerns a measurement at any chosen time. It neither pins the vacancy to its starting point nor classifies every possible preparation. Even a pure equal-amplitude superposition of the first preparation’s occupation words, with arbitrary phases and a common fixed record word, permits growth in the unobserved experiment.

At the door, seeing one light left a question about the next room unanswered. Here a count made within two steps can settle a question about the farthest part of the ring. The difference lies in which histories the apparatus can have had.

Before asking how much a witness remembers, it is worth asking how much of the past the world has already ruled out.

## Evidence and further reading

The shared Lean module **Observer.ReturnLoss** proves the telescope, the orbit and span criteria, and the summed squared discrepancy. The last singular-value estimate is derived on the page. **Observer.DarkPort** checks the mode and weighted average inequalities under explicit block, gap and dephasing hypotheses, plus the two-energy algebra for an affine coupling. The spectral input is in *What One Bit Forces*, §§10–19. **Observer.Receiver** proves the projection loss, the block relations, stationarity, the matched receiver and finite iterates under the stated factorization hypotheses. Its **wrong_adjoint** theorem also checks the failed convention. Mixing, the asymptotic fidelity and the finite-survival estimate are derived here and remain outside the formal proof.

For the closing experiment see *Geometry, Phase, and Operational Time from Local Reversible Service*, §§3 and 6.4, and *While the Surface Forms*, pp. 5–10 and 21–23. The finite offset and counting argument is checked in **SelectedContacts.seven_excludes_duplicates**. The transport, short-time and energy bounds are written arguments. The closed ring, its initial order and the scaling of the work rate are supplied.

For the ring with one excitation, see *How the Question Changed*, Episode 14, and *The Price of a Perfect Return*, Theorem 1 and §§6–10. Start at table zero with a known odd parity and either the uniform black wave or the centred sine packet, each linked to the records. Check the alternating parity every $\pi/(6h)$. For any target confidence below one, first set the duration in units of $N/\kappa$, then choose a sufficiently small positive $h/\kappa$. Those choices suffice on all large even rings for every check to pass and every mobile claim to have a different recipient from its original one at the last check. Once the rates are fixed, the best joint success probability stays bounded away from one as the ring grows.

For a sine packet occupying the middle half of the ring, set $g$ to the limiting value of $\kappa T/N$, where $T$ is the last inspection time. At fixed positive rates the probability of passing every parity check tends to one exactly for $g\le 1/8$. This statement leaves out turnover. A separate experiment can test turnover and a chart of any fixed radius at the final occupied site. The growing charts above concern a different preparation and schedule. The fixed-rate argument is under review.
