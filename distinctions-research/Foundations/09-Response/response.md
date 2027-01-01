# The response table as an invariant

## 1. Start with what the system can answer

Fix a deterministic system with legal initial states x, actions, a scalar sensor g, and future action sequences w. Write F_w for sequential execution. Define H[x,w]=g(F_w(x)). Fix the allowed horizon, including whether it is exactly T, up to T, or unlimited. One may use histories instead of states. A pair of histories with identical rows can be merged if the test family contains all future words and the current observation. Then appending any common action also preserves equivalence.

Any invertible recoding P replaces the transition by P F P^−1 and the sensor by g P^−1. All table entries remain unchanged after the corresponding row permutation. An injective redundant encoding preserves the same table on its reachable codewords. For a deterministic initialized system, the labeled table over all reachable histories determines the minimal observable dynamics up to renaming. Recover its states by merging identical rows and its transition by appending actions to histories. The unlabeled singular spectrum alone is far from complete.

Choose initial-state and query distributions μ and ν. Carry those distributions through any recoding. Form the matrix

    M[x,w] = sqrt(μ[x]ν[w]) (H[x,w] − E_μ H[:,w]).

The sum of squared singular values beyond d equals the optimal mean squared prediction loss using a shared arbitrary real vector of dimension d and one affine linear readout per query. This follows by centering the columns, projecting onto the best d-dimensional subspace and using the singular value decomposition. Every feature must be available before w is specified. Simultaneously requiring the latent dynamics to be linear can increase the cost. An affine rollout followed by a linear sensor still obeys this lower bound because the composite prediction is affine. An unrestricted nonlinear decoder has no such restriction.

When the columns are distinct balanced orthogonal signs, singular values squared are the total probability masses of the different columns. Repeat columns count with their combined probability. At uniform weight over Q different responses the loss is max(0,1−d/Q). For ±1 targets a constant-zero predictor has MSE 1. This is a squared loss statement, not an accuracy statement.

## 2. One ring, three actions

Let R rotate an n-bit register so that old bit 1 is new bit 0. Index positions cyclically from 0. Let p be a one-bit accumulator and return the sign (−1)^p. Use n≥2.

    A(x,p) = (R x, p XOR x_0)
    B(x,p) = (R x, p XOR x_1)
    C(x,p) = A^−1(x,p) = (R^−1 x, p XOR x_(n−1))

A and B are conjugate by rotating the register without changing p. A and C are conjugate by a reflection i ↦ n−1−i, also preserving p. Each operation used alone has order 2n and gives 2n different response columns as the horizon varies. Reading the successive differences of the first n+1 sign observations under A recovers all n bits and p. Both controlled systems therefore require n+1 bits for exact deterministic memory, assuming all initial states are allowed.

For the control pair A,C, every word reduces to a signed power of A. At exact length t<n, the possible exponents −t,−t+2,…,t are distinct modulo 2n, so the rank is t+1.

For A,B, compare a word of length t with the all-A word. Substituting B for A at step i changes the final bit by x_i XOR x_(i+1). The first t such linear forms are independent over GF(2) for t≤n−1 because they are the edge differences of a path. Each of the 2^t choices therefore produces a different parity of the initial bits and p. Different parity signs are orthogonal under uniform states. Flip one differing input bit to cancel the inner product in pairs. Thus the real rank is exactly 2^t. At t=n−1 all masks of one weight parity occur. At n the opposite weight parity occurs, because the n edge differences span precisely the even-weight masks. Across all horizons rank is 2^n.

At n=10 and t=9 these ranks are 10 and 512. At d=16 the best squared errors under uniform states and uniform words are 0 and 31/32. A recurrent machine executing XOR needs 11 bits in either case. An n-bit payload plus one bit is also sufficient for an exact nonlinear predictor that executes the word. Over GF(2), the unsigned output bit for any word is itself a linear form in only n+1 bits. The scalar field and readout rule are material assumptions.

A degree-r polynomial readout on d real features has at most binom(d+r,r)−1 nonconstant monomials. Thus its error is at least the same spectral tail beyond that dimension. A composition with per-layer degree b and depth L has degree at most b^L. This gives one explicit conversion of a depth bound into an access bound. ReLU and attention need separate arguments.

## 3. Two variants

In fast.py take the finite field with 2^n elements and a primitive element a. Define A(x)=x², B(x)=a x² and C=A^−1. A and B are conjugate by multiplication by a. A and C have the same cycle lengths. Read the sign of the absolute binary trace Tr(a²x). Each of A, B and C alone generates n distinct responses for n≥3. For B, conjugate to A so that the trace coefficient becomes a instead of a². Both coefficients have Frobenius orbit length n. The control pair A,C has rank n over all horizons.

Every t-step word over A,B maps x to a^j x^(2^t), j ranging from 0 to 2^t−1. This follows by appending one action, which updates j to 2j or 2j+1. The nondegenerate trace pairing makes the distinct multipliers distinct nonzero linear functionals on the binary vector space. Consequently the sign responses have rank min(2^t,2^n−1) for t≤n. At n steps every nonempty subset parity occurs with one duplicate. The polynomial basis is found by searching for a binary shift whose nonzero orbit has full length.

In future.py take a phase p and n data bits x. Let L be a full-period shift. Action A toggles p and leaves x unchanged. B toggles p and updates x by L if p was 0, or by its inverse if p was 1. Both actions are fixed-point-free involutions. The sensor reads the low bit of x as a sign. The distinct future columns are indexed by j modulo 2^n−1 and read the low bit of L^j x when p=0 and L^(−j) x when p=1. Pre-composing by A or B sends j to −j or 1−j respectively. Each phase separately gives all nonzero parity functions. Rank is 2^n−1 but reaching all queries takes exponential horizon in this case. Under random fair actions at n=8, after 256 steps all 255 queries can occur while only 27 directions cover 90% of the response energy. After 65,536 steps that number is 230. Exact rank alone misses the workload.

## 4. Read cost for the complete parity workload

All parities occur in the ring if p is fixed to zero and both final horizons are available. Consider just the n raw data bits and all nonempty parity targets. Precompute any canonical binary encoding z(x) of d bits. For each mask S allow its own decoder that adaptively reads at most s stored bits, with unlimited computation on the values read. Use 1≤s≤n.

Each depth-s decision tree expands into a sum of leaf indicators, products of at most s literals. On the binary cube its multilinear degree is at most s. All centered answers therefore lie in a space of dimension at most

    D(d,s) = sum_{j=1}^s binom(d,j).

At uniform queries and raw states the average sign MSE is at least max(0,1−D/(2^n−1)). For exact answers D≥2^n−1, giving d≥(s/e)2^(n/s) by the binomial sum bound. Conversely divide the raw bits as evenly as possible into s blocks and store all nonempty parities within each block. One read per nonempty contribution and an XOR answer any query, using at most s(2^ceil(n/s)−1) bits. This is tight up to absolute constant factors. The storage bound covers arbitrary nonlinear encodings and adaptive access.

A sharp special case. With d=n one needs s=n. At d=n+1 binomial symmetry forces s≥floor((n+1)/2). Store the global parity as one extra bit. Read either S directly or the complement and that extra bit, proving equality. A raw bit flip changes two entries in this representation.

## 5. Updating a cache of distinctions

Use the same canonical encoding, stored as signs z_j(x). The update cost u_i is the expected number of stored bits that differ after flipping raw bit i under uniform x. It is a lower bound on bit writes to maintain that representation. It ignores address and compute work. It does not cover caches whose state depends on history beyond x.

Let g_A be the product of encoded bits indexed by A, and Δ_i g(x)=(g(x)−g(x XOR e_i))/2. Each exact parity decoder is a sign decision tree on the entire storage cube, including unused codes (extend any undefined leaves). Its Fourier coefficients in storage coordinates, restricted to degree ≤s, have squared norm 1. For parity χ_S containing i,

    1 = <χ_S, Δ_i χ_S> ≤ ( sum_{|A|≤s} <χ_S, Δ_i g_A>² )^(1/2).

Sum the squared inequality over S containing i and apply Bessel's inequality. A product changes only if a constituent changed. Summing that union bound gives

    2^(n−1) ≤ u_i sum_{j=0}^{s−1} binom(d−1,j).

For binary prediction with average error p_i conditioned on i belonging to S, multiply the left side by max(0,1−2p_i)², by correlations and Jensen. At compact storage d=O_s(2^(n/s)) this already forces exponential rewrite cost for fixed s.

### A storage-independent strengthening

For fixed s, even unlimited extra storage cannot reduce average u=(sum_i u_i)/n below Ω_s(2^(n/s)) in the canonical model. Here is the argument.

Call a bit heavy if its total influence over the raw cube is at least c n. There are at most u/c heavy bits. Fix δ>0 with binary entropy H₂(δ)<1/s and δ<1/2. Set τ=2^(−s) and c=δτ²/(4s). Expanding a sign tree into at most 2^s leaves gives storage-coordinate Fourier coefficient ℓ₁ norm at most 2^s (each leaf indicator has norm one). Consequently every exactly decoded parity has correlation at least τ in absolute value with a product of at most s stored bits.

Write this product as G times J, the heavy factors and light factors. A product of s heavy factors covers at most 1/τ² masks by Parseval. All other products contain at most s−1 heavy factors. Total influence of J is at most scn, so its Fourier mass above raw degree δn is at most sc/δ=τ²/4 by the Fourier formula for total influence. For |<G χ_S,J>|≥τ, Cauchy–Schwarz forces G to have Fourier mass at least τ²/4 within Hamming distance δn of S. Sum such ball masses over S. Each fixed G covers at most (4/τ²)2^(H₂(δ)n) masks.

With h the number of heavy bits, this gives

    2^n−1 ≤ τ^−2 binom(h,s) + 4τ^−2 2^(H₂(δ)n) sum_{j=0}^{s−1} binom(h,j).

The second term is o(2^n) if h=O_s(2^(n/s)). Thus h, and hence u, must be Ω_s(2^(n/s)). The block construction matches this exponent, changing 2^(block size−1) stored bits per raw flip. The same order holds for a fixed positive average correlation α for sign decoders. At least α/(2−α) of the masks have correlation ≥α/2, so run the argument on those masks with τ=α/2^(s+1). Constants can be weak for growing s. No implication for arbitrary neural activations, unrestricted precision cells, or general dynamic cell-probe models is asserted.
