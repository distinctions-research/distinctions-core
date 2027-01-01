# Same clean predictions, different responses to damage

A controlled MLP study on the offline scikit-learn digits dataset, with a follow-up intervention. The first study suggested optimizing a hidden-coordinate rotation. The follow-up used new splits and random initializations on the **same** dataset. Both are exploratory.

## Experiment

Images are 8×8 grayscale digits, inputs divided by 16. Each split uses 100 images per digit for training, 30 per digit for calibration and the remaining 497 for testing. The model is an ordinary 64-input, 64-hidden-unit ReLU MLP with a ten-logit linear output, trained by Adam for 600 minibatches of 96 with replacement at learning rate 0.004 on cross-entropy. There is no dropout during this initial fit. Each comparison within a split reuses the same trained model.

Let $H$ be the hidden responses **after** the ReLU and $W$ the output matrix. Insert an orthogonal matrix $Q$ before the output. Replace $H$ by $HQ$ and $W$ by $Q^\top W$. The identities

$$HQ Q^\top W=HW,\qquad HQ Q^\top H^\top=HH^\top$$

hold for every possible input. The output bias stays fixed. All pairwise hidden inner products, distances, singular values and clean logits therefore agree. The code checks the numerical residuals at tolerance $10^{-9}$.

**Where the intervention acts matters.** The mask is independent in the *new* coordinates. Each is erased with probability 1/2, otherwise multiplied by two. The same sampled mask is applied to all examples within a trial. This simulates losing channels after the mixing layer. A native-coordinate deletion transported faithfully through $Q$ becomes $Q^\top M Q$, usually dense. Such transported interventions would leave predictions identical across the systems. A failure before the new mixing layer is also outside the claimed benefit. The additional dense mixing has a cost. The two linear maps could cancel at clean inference, but their separation is essential when damage occurs between them.

## 1. Exploratory study

Sixteen splits and fits, each tested with 256 paired masks. The principal axes are uncentered eigenvectors of $H_{\rm train}^\top H_{\rm train}$. The mixed axes apply a normalized Walsh–Hadamard transform after that rotation. The random axes use QR of a Gaussian matrix.

| Basis | Clean | Masked | Predicted output noise | Observed output noise |
|---|---:|---:|---:|---:|
| Original | 96.77% | 77.59% | 17.829 | 17.700 |
| Random | 96.77% | 76.95% | 18.193 | 17.955 |
| Principal axes | 96.77% | 60.70% | 51.639 | 51.639 |
| Principal axes then mixing | 96.77% | 78.07% | 16.666 | 16.543 |

Output noise is mean squared displacement of a logit around its clean value, averaged over samples and classes. The exact expectation for hidden row $h$ and $C$ outputs is

$$J(h,W)=\frac1C\sum_j h_j^2\|W_{j,:}\|^2.$$

The centered mask entries have unit variance and zero cross-covariances. The formula requires only two second moments when the output matrix is fixed, and is fourth degree jointly in the response and readout. It is not automatically a four-object statistic on the images alone. The fresh-head training experiment below makes the four-feature-factor link explicit. The formula predicts noise, not classification accuracy.

Choosing the basis of minimum calibration noise improved mean masked accuracy only to 78.43% from 77.59%. It selected the best accuracy among four candidates in 9 of 16 runs. A loss proxy can miss which class wins.

## 2. Follow-up intervention

New seeds 16–31. Each fit uses 512 new paired masks. This time optimize $Q$ continuously, beginning from the mixed basis. Given matrices $C_0=H_{\rm cal}^\top H_{\rm cal}$ and $R_0=WW^\top$, minimize

$$J(Q)\propto\sum_j (Q^\top C_0Q)_{jj}(Q^\top R_0Q)_{jj}.$$

`extensions.py` uses 100 steps of skew-gradient descent with QR retraction and backtracking. The **output fit** uses the trained $W$. The **first-step fit** instead substitutes the first linear update direction from training labels as described below. Neither uses test labels, test responses or calibration labels to choose the rotation. We did not refit the underlying MLP. All four bases have the same clean accuracy, 96.92%.

| Basis | Accuracy with masked hidden coordinates | Predicted noise | Observed noise |
|---|---:|---:|---:|
| Original | 77.56% | 18.076 | 18.092 |
| Fixed mixing | 78.03% | 17.407 | 17.295 |
| Output fit | **92.39%** | **6.427** | **6.444** |
| First-step fit | 88.29% | 11.778 | 11.683 |

The output fit beat the original on all 16 splits. The mean paired improvement was 14.83 percentage points, with paired sample SD 1.23 points and range 12.36–17.62. It beat fixed mixing by 14.36 points on average. Splits reuse data, so this is a descriptive summary. It cannot be treated as 16 independent population replications.

## 3. Training dynamics

Discard the trained output layer and freeze hidden responses. Train a fresh zero-initialized, bias-free linear readout by full-batch squared loss on centered one-hot targets. At each step the row updates of the readout are independently masked with probability 1/2, with survivors doubled. No test-time activation masks are applied here. There are 256 masked training paths per fit in the follow-up and 128 in the exploratory run. Sharing the same random masks across bases pairs the comparisons.

Write $G=H^\top H/n$, $g=H^\top Y/n$, where $H$ now contains training features in the chosen coordinates. Let $\eta=1/\lambda_{\max}(G)$. The input to the first-step rotation optimization in the original coordinates is $R_0=gg^\top$. Its initial expected noise depends on $\sum_j h_j^2\|\sum_i H_{ij}Y_{i,:}\|^2$, a contraction of four occurrences of a feature coordinate. Our real-valued features are an extension of the binary setting in [Learning.md](Learning.md).

With independent diagonal mask $M_t$ the weight update is $W_{t+1}=W_t+\eta M_t(g-GW_t)$. Define the mean $\mu_t$, $S_t=\mathbb E[(W_t-\mu_t)(W_t-\mu_t)^\top]$, $P=I-\eta G$ and $r_t=g-G\mu_t$. Write $\operatorname{Diag}$ for retaining only the diagonal. Then

$$
\mu_{t+1}=\mu_t+\eta r_t,\qquad
S_{t+1}=P S_tP^\top+\eta^2\operatorname{Diag}(G S_tG^\top+r_t r_t^\top).
$$

To verify it, subtract the mean update and expand. The cross term with $M_t-I$ is zero by conditional expectation. Multiplication by this centered mask on both sides and averaging discards everything off the diagonal. The expected displacement per test logit is $\operatorname{tr}(H_{\rm test}^\top H_{\rm test}S_t)/(n_{\rm test}C)$. This formula uses test features to evaluate a forecast, but those features are absent from the choice of basis. The simulator measures squared displacement from the exact mean trajectory.

| Basis | Accuracy at step 1 | Step 4 | Step 16 | Step 16 variance predicted | Step 16 variance measured |
|---|---:|---:|---:|---:|---:|
| Original | 72.67% | 89.73% | 92.86% | 0.00007134 | 0.00007165 |
| Fixed mixing | 77.98% | 89.99% | 92.87% | 0.00005952 | 0.00006002 |
| Output fit | 82.68% | 90.24% | 92.86% | 0.00005728 | 0.00005777 |
| First-step fit | **86.78%** | **90.37%** | 92.87% | **0.00005684** | **0.00005734** |
| Plain, unmasked updates | 90.81% | 90.82% | 93.01% | 0 | 0 |

The exact recurrence identified the empirically lowest-variance basis in 16/16 splits at steps 1 and 4, and 14/16 at step 16. By the last step, the first-step fit had lower variance than the original on every split and only a 0.005 percentage point mean accuracy difference. **Lower variance did not translate into a durable accuracy improvement here.** Plain gradient descent gives the identical prediction trajectory across all bases. Masked training in this setup does not outperform that control on aggregate.

## 4. Which rotations leave the model identical?

Suppose the columns of $H$ are independent and $H'=HQ$ as above. Requiring all fourth-order feature sums to agree,

$$\sum_j h_j^{\otimes4}=\sum_j(h'_j)^{\otimes4},$$

where now $h_j$ denotes column $j$, reduces the allowed rotations to signed permutations. Apply a left inverse of $H$ in each slot and inspect the all-$i$ entry. It gives $\sum_j Q_{ij}^4=1$. The row already has $\sum_j Q_{ij}^2=1$, forcing a single nonzero entry. The converse is immediate. This condition is exactly what equality of all variances of random diagonal sign perturbations $a^\top H(M-I)H^\top b$ tests, by polarization. It uses unrestricted probes and a full-column-rank feature table. A single supervised readout is a weaker observer.

The equivalence class therefore shrinks when the observer gains access to coordinate interventions. That is the conceptual link to the definition of an object.

## Limits and prior work

Only one small dataset and one nonlinear architecture were used. The transformed representation is linear after the nonlinearity. Noise is independent per coordinate with a known rate. Other corruption patterns, changing hidden features, generalization gains, and savings after charging for the dense rotation remain open. Sign choices for eigensystems and QR can affect the mixed baselines across numerical environments. Saved results include versions and per-split values.

Rotation-dependent regularization and equalization in dropout have established precedents, including Mianjy, Arora and Vidal and Arora et al.. The purpose of the experiment is to isolate which model identities survive a new observer. It does not establish priority for a training algorithm.
