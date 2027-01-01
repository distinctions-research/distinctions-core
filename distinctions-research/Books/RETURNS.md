# What can one working device tell us?

[Monograph](What_a_World_Must_Remember.pdf) · Chapters 14–15, pp. 83–97

[Journey](How_the_Question_Changed.pdf) · Episode 14, pp. 45–49

A packet goes round a loop a hundred times. On every lap it splits, takes two different routes and recombines without losing a trace of its weight. Would the routes agree on a different packet?

The answer depends on where the first one went. The same issue arises in two further experiments. A receiver may preserve only one mode, or a detector may stay silent only at certain energies. In each case we can ask how much of the device that observation determines.

## One packet can test an entire space

Split one state equally between isometries $U,V$. Return the sum through $K=(U+V)/2$ and let the difference escape through $L=(U-V)/2$. For input $\psi$ of norm one, conservation on each lap gives

$$
1-\|K^N\psi\|^2=\sum_{j<N}\|LK^j\psi\|^2 .
$$

If nothing escaped, every term on the right vanishes. At each lap $K^j\psi$ therefore sees the same action from $U$ and $V$, and its next step is exactly $U^{j+1}\psi$. Zero loss is equivalent to agreement on

$$
\operatorname{span}\{\psi,U\psi,\ldots,U^{N-1}\psi\}.
$$

A packet cycling through a basis tests the whole space. A packet that only picks up a phase under $U$ tests a single line, however many laps you let it run.

For small losses, [ReturnLoss.lean](../distinctions-lean/Distinctions/Observer/ReturnLoss.lean) bounds the sum of squared distances between the actual and ideal packets on the first $N$ entrances by $N(N-1)/2$ times the total loss. The file also proves the telescoping identity and both directions of the zero-loss criterion. The last singular-value estimate in Chapter 15 also needs a lower bound on orbit coverage. The physical splitter and the withdrawal of the escaped modes are premises.

## One surviving mode can fix the receiver

Give the emitter blocks $A_j$ and receiver blocks $B_j$ the same column normalization, $\sum A_j^\dagger A_j=\sum B_j^\dagger B_j=I$ on their respective spaces. With a nonzero amplitude matrix $X$ the consistent update is

$$
K(X)=\sum_j A_j X B_j.
$$

The rejected weight $\|X\|_F^2-\|K(X)\|_F^2$ equals $\sum_j\|A_j X-K(X) B_j^\dagger\|_F^2$. If $K(X)=zX$ with $|z|=1$, each squared norm must vanish. Hence $A_jX=zXB_j^\dagger$ for every $j$.

- The first marginal $XX^\dagger$ must be stationary for the free emitter. If the unique stationary state has rank $d$, then $X$ needs at least $d$ columns. This is a lower bound on the receiver dimension.
- For equal dimensions and $X=\sqrt{\rho}\,W$ with invertible root and unitary $W$, the receiver is determined up to the frame and a common phase. Its blocks satisfy $W B_j W^\dagger=z\sqrt{\rho}A_j^\dagger\rho^{-1/2}$.

**Why the correction matters.** Replacing $B_j$ by $B_j^\dagger$ in the update while keeping the same column normalization can double probability. Take $A_j=B_j=|0\rangle\langle j|$ in dimension two and $X=I/\sqrt2$. The incorrect expression gives $\sqrt2|0\rangle\langle0|$. The equivalent convention with a dagger in the update instead requires the row normalization $\sum B_jB_j^\dagger=I$.

[Receiver.lean](../distinctions-lean/Distinctions/Observer/Receiver.lean) checks the failed expression on the unnormalized identity, the projection identity, stationarity, the receiver formula and finite iterates. The last two use supplied factorization and inverse identities. The convergence of a mixing channel, asymptotic selection from an initial product state, entanglement fidelity and the finite-survival bound are mathematical arguments in Chapter 15. Preparing the state by keeping only successful runs carries a cost in discarded trials.

## A quiet port constrains the contact

Take one fixed Hamiltonian with ready block $G$, failed block $B$ and off-diagonal block $A$. If the failed port has zero probability throughout an open interval, the dynamics force $A$ to annihilate every occupied energy projection of the ready input. For a generic connected pairwise qubit network on at least seven sites, the spectral argument in [What One Bit Forces](Contact/README.md) makes a Hermitian pairwise contact sharing just one energy line affine in $G$. Write that contact as $aG+bI$. If it kills two lines of distinct energies $E_1,E_2$, then $aE_1+b=aE_2+b=0$. Both coefficients vanish.

[DarkPort.lean](../distinctions-lean/Distinctions/Observer/DarkPort.lean) checks the last affine implication. It also derives a quantitative lower bound for a weighted average from normalized modes, a positive ready gap, two block estimates and a dephasing identity. It assumes those spectral inputs. It does not formalize the generic graph theorem or derive the dephasing identity.

## Which claim uses which proof?

~~~mermaid
flowchart TD
  R["Exact seven-site certificates"] --> S["Spectral theorem"]
  G["Genericity and induction"] --> S
  S --> U["Affine contact"]
  P["Unread pulse and support overlap"] --> U
  S --> C["Common sector forces affine form"]
  A["Autonomous cursor"] --> B["Bit implies common sector"]
  B --> C
  S --> D["One dark line forces affine form"]
  D --> E["Two dark lines force zero"]
  F["Different occupied energies"] --> E
~~~

Of the steps shown here, Lean checks only the last deduction from an affine contact to zero. The cursor uses a separate almost-everywhere argument. The seven-site witness programs check ranks and finite coverage. Neither argument follows from a sample of successful simulations.

| To review | Read or run | Look for |
|---|---|---|
| Imperfect entrances | [Standard](Standard/README.md), §§18–18D | Why first outward passage and phase freedom matter |
| Finite clock correction | [Recoil](Recoil/README.md), §§34–40 | Why exact agreement can fail in flat space, and why a returning field can drain a controller |
| Autonomous timing | [Ready](Ready/README.md), §§32N–T | Which system the reader loses access to |
| Schedule uncertainty | [Contact](Contact/README.md), §§7–19 | Why the same generic generator covers a contact chosen afterward |
| Seven-site finite checks | [Tree witnesses](Contact/core/seven.py) and [rank certificates](Contact/quantum/oneshot.py) | Eleven trees, two directed equations and coverage of assignment sizes |
| Receiver convention | [Small tests](check_review.py) | Failed adjoint placement, a nonuniform stationary state and complex receiver phases |

From the repository root run the following with Python, NumPy, SciPy and SymPy. Node.js enables the additional offline lab checks.

~~~sh
python3 -B Books/check_review.py
python3 -B Books/Standard/reproduce.py
python3 -B Books/Recoil/reproduce.py
python3 -B Books/Ready/reproduce.py
python3 -B Books/Contact/reproduce.py
~~~

[Full formal verification](../Guide/Formalization.md) · [Chapter guide](README.md) · [Results across the project](../maps/IMPACT.md)
