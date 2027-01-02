# Can two deliveries pass every check and still disagree?

Distinctions · Verification guide · Lean XXVII · 31 December 2026  
Lean 4.19.0 with Std · 133 proof modules · 2,097 named proofs · 5,671 declarations replayed

Read [How many comparisons does it take to recover a shared record?](Lean_to_Common_World_XXVII.md) for the argument, examples and consequences for the other branches. The [previous packet](Slow.md) studies how long a record survives. This one asks whether the recipient can tell which record arrived.

## One comparison per connected component recovers the missing report

Two holders each supply two reports. A customer sees the first coordinate before and after successive quarter turns. Even a lifetime of these readings cannot detect a common shift of the two second coordinates. At even period $N$, exactly 16 of the 24 elementary comparisons detect every such shift. The other eight miss a shift by $N/2$.

With three readings at every site and a doubled reading from each legal link, the population can resolve every delivery **if and only if** each connected component has a working comparison. The proof constructs the missed delivery when a component lacks one. It assumes the contacts can actually be executed and their answers retained.

[Four readings](FourReadings.lean) · [16 working contacts](OneContact.lean) · [Component theorem](PopulationRead.lean) · [Link from the same turn](SharedTurn.lean)

## Fifteen ordered identity tests force $C(u,v)=T^{u\cdot v}$

The paper asks for 144 neutral contacts to leave every customer unchanged. Under reversal and legal triangle substitution, fifteen suffice. Every shorter list admits a counterexample with just one bit. Even a verifier that chooses the next test from the preceding answers and gets one working reference for free must make fifteen queries on the parity device. The theorem counts single-pair identity queries, assuming the structural laws.

[Steps](MistakeRoots.lean) · [Integer powers](EffectPower.lean) · [The fifteen tests](Fifteen.lean) · [Arbitrary histories](Comparison.lean) · [Counting](ProbeBudget.lean) · [Lower bound](ProbeSharp.lean) · [Adaptive tests with a working reference](ActiveProbe.lean)

## Three related problems

| Problem | Result and scope |
|---|---|
| [How do silent jobs restart?](Restart.md) | Three chosen revision offers suffice in the worst case. Reviving work forces broken neighbor edges. Lean proves the counting argument. Enumeration checks its local premises. |
| [Can a job change its destination when every seat is occupied?](Room.md) | Independent choices at one receipt time force one destination at saturation. The proof bounds departures from hexagonal faces in a cubic model and protects aligned rectangular periods. |
| [How fast can a geometric correction to the current decay?](Arrow.md) | On the three-letter tree the endpoint test requires $\rho\ge 1/2$. Equality forces $\alpha=2/3$. The general normalization and infinite-wave extension remain analytical. |

## Verification

Run the following in this directory with Python 3.11 or later. The Lean commands require Lean 4.19.0 on PATH. No Mathlib or third-party Python packages are needed.

| Command | What it checks |
|---|---|
| `python3 -B comparison_check.py` | Integer determinant, Boolean transcripts, six periods and 5,184 graph and reader assignments |
| `python3 -B restart_check.py` | 1,024 difference pairs, 48 possible steps and 12 revision offers |
| `python3 -B arrow_check.py` | Every matrix entry of 180 rational depth-eight sector problems |
| `python3 -B check.py --comparison` | 22 additions and seven prerequisite modules built from scratch with dependency audit and fresh kernel replay |
| `python3 -B check.py --slow` | Previous directional memory proofs and their prerequisites |
| `python3 -B check.py` | Entire proof suite and inherited finite checks |
| `sha256sum -c SHA256SUMS` | Contents of the extracted archive, excluding the manifest itself |

The [proof index](THEOREMS.tsv) includes helper theorems and lists their transitive dependencies. The [build log](VERIFIED.txt) counts compiler-generated theorem declarations separately from named proofs. The [finite checks](REPLAYS27.txt), [source inventory](SOURCES.tsv) and [hash manifest](SHA256SUMS) support independent verification.

Matthew Houston set the broad direction. ChatGPT Astra 6.3 led the mathematics, posed most technical questions and refined them as it tested candidate answers. It developed and integrated the formal extensions. Gemini Neon reviewed the work and helped coordinate the project. The packet includes an adaptation of the supplied Current.lean with its two diagnostic print commands removed. The source works retain their existing terms.
