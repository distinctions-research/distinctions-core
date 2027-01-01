# Which end could have supplied the memory?

Imagine a source delivering a sequence of signals to a machine. A reader who sees only the signals may have no way to tell whether the source recoiled. If we can also inspect the source at the two ends of the experiment, entire signal histories may become impossible.

[See what a carrier keeps](AngularRecord.md) · [Compare the service tests](SecondEncounter.md) · [Open questions](Frontier.md)

## Count the kicks that have to vanish

The source has integer momentum coordinates. Write $b_j$ for the second coordinate. An impulse $q_j$ of magnitude at most one enters the equation

$$
4b_j-b_{j-1}-b_{j+1}=-q_j,\qquad 0\le j<N.
$$

The first boundary value is $b_{-1}$, the negative of the initial first coordinate. The last is $b_N$. Bound their magnitudes by $K_i$ and $K_o$. With $r=2-\sqrt 3$, the [maximum principle](../distinctions-lean/Distinctions/Observer/EncounterRecoil.lean) gives

$$
|b_j|\le \tfrac12 + K_i r^{j+1} + K_o r^{N-j}.
$$

The right side solves the comparison equation exactly, since $4r=1+r^2$. A positive maximum of the excess would have to be in the interior. Four times that maximum would then be at most twice itself.

Choose a width $w$ at each end such that $Kr^w\le1/8$. Zero suffices when $K=0$. Away from the ends, the bound becomes $3/4$. An integer of that magnitude is zero. Apply the equation wherever three consecutive coordinates vanish. [Every kick in the central block vanishes.](../distinctions-lean/Distinctions/Observer/EncounterBand.lean)

For example, with both endpoint bounds equal to one, width two works. Out of ten kicks the middle six must vanish. A law allowing only $+1$ and $-1$ cannot connect those bands in ten steps. If both bounds are zero, every kick must vanish, even in a one-step experiment.

This is a restriction on each contributing history. An operator norm bound on the full coherent sum also needs a proof about the word amplitudes and the final contraction.

## Keep the apparatus in the entropy account

Let $U$ denote the source position and $Y$ the material, including the controller. Allow any initial joint distribution on finite sets. The source permutes its positions, and each position chooses a permutation of the material. There is no independence assumption.

Write $J=D(p_U\Vert\mathrm{uniform})+I(U;Y)$. The first term measures concentration of the position distribution. The second measures information shared with the material. Since these operations permute the rows and the entries within each row, $H(Y\mid U)$ is unchanged. The [exact balance](../distinctions-lean/Distinctions/Observer/EncounterEntropyBalance.lean) is

$$
H(Y_{\mathrm{out}})-H(Y_{\mathrm{in}})=J_{\mathrm{out}}-J_{\mathrm{in}}.
$$

Split the material into a reservoir $G$ and controller $B$. For a fixed Hamiltonian and a Gibbs reservoir marginal on entry, let $Q$ be the increase in mean reservoir energy. If a separate argument requires $J_{\mathrm{out}}\ge L$, then the [energy identity](../distinctions-lean/Distinctions/Observer/EncounterEntropyGibbs.lean) and [controller bound](../distinctions-lean/Distinctions/Observer/EncounterEntropyCapacity.lean) give, in natural logarithm units,

$$
\beta Q \ge L-J_{\mathrm{in}}-\ln |B|+H(B\mid G)_{\mathrm{in}}
 +D(p_{G,\mathrm{out}}\Vert p_{G,\mathrm{in}}).
$$

The outgoing floor $L$ does real work here. The inequality alone chooses no direction of time. A model has to show that a successful experiment has a high outgoing floor and can begin below it. It must also account separately for the drive.

## What can the reader use?

Two further tests put restrictions on the reader itself.

**A repeated operation.** A single contraction updates the memory using each new signal. Compare a finite set of runs stopped at possibly different times. Their memory overlaps form a Gram matrix $G$. Expanding the same operation at both ends of every overlap gives a boundary matrix $B$. Its entries multiply the aligned signal overlaps by the overlap left when the shorter run reaches its start. Each loss contributes a positive Gram matrix, so [the difference is positive](../distinctions-lean/Distinctions/Observer/EncounterDefect.lean) and $\operatorname{tr}(G^2)\le\operatorname{tr}(B^2)$. This argument depends on the operation being the same at every step.

**An unknown direction.** Suppose a signal can arrive with forward gain $F$, reverse gain $B$ or either of two lateral gains $L$. They obey $F+B+2L=1$. The detector must use one coefficient between $-1$ and $1$ for every ordered pair of incoming gains $x,y$, even when $x=y$. Its score is that coefficient times $wxy$, where $0\le w\le1$ and $w/27\le L$. If a gain is nonpositive, [the worst case allows only zero](../distinctions-lean/Distinctions/Observer/EncounterTurnDecoder.lean). With positive gains the weakest one determines performance.

Fix the forward loss $C=1-F$ between zero and one. The [optimal guaranteed score](../distinctions-lean/Distinctions/Observer/EncounterTurnEnvelope.lean) is $\min(1,9C)C^2/9$ through $C=3/4$, then $(1-C)^2$. The choice $B=L=C/3$ and $w=\min(1,9C)$ attains it among these scalar choices. Constructing a physical interaction with those gains is a separate problem.

A decoder that could read a hidden environmental label would face a different test. With weights proportional to $1,4,3,1$, the responses $0,s,-s,-s$ have zero mean and [second moment](../distinctions-lean/Distinctions/Observer/EncounterTurnSector.lean) $8s^2/9$. An experimenter can compute that second moment even when the machine has no access to the labels.
