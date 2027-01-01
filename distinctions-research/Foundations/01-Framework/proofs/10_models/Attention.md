> Review edition. The parameters, training outputs and run-specific verifiers named in this original note belong to the source experiment. They are omitted here. Treat numerical premises as reported measurements and check the deductions conditional on them.

# What can be inferred from the learned weights?

The claims below concern real arithmetic with the supplied trained parameters. The function certificate in check.py converts the stored binary64 values to exact fractions and checks sufficient inequalities. The analytic consequences below are hand proofs. They have not been formalized in a theorem prover.

## A distinction about distinctions

Given a control state q and an addressable payload x, let D(q,x) be the downstream decision. Say two control states are interchangeable when they give the same decision for every admissible x. A state determines which pairs of payloads the receiver can distinguish. In general the identity of the decision also matters, since merely swapping output labels leaves a partition unchanged.

For this experiment, if weight r_j on desk j exceeds 1/2, then D(q,x) = x_j for every bit string x. A 1 on that desk is sufficient and the other 15 together cannot override a 0 there. Conversely, a decoder that must recover x_j on all binary inputs with threshold strictly greater than 1/2 needs r_j > 1/2. Test the string with just bit j on.

Under the one-to-one task, both groups of models therefore give exactly 16 classes of control states. Every desk occurs, and two different desks can be separated by a payload that is 1 on one desk and 0 on the other. A sufficient fixed-length description of the class takes exactly 4 bits. This prices the relevant equivalence class of the intermediate state, not the physical 16-vector. With fair independent payload bits the desk index alone carries zero mutual information about the answer, although it determines which payload distinction matters.

For each known desk, there are just two classes of payloads under that decision. Before the desk is known, a lossless one-way payload summary capable of answering every desk query needs 16 bits. Any two differing payloads have some index as a witness. This comparison assumes the payload encoder has the index when computing the one-bit summary in the first case. It excludes the cost of transmitting the index, retaining raw bits or addressing memory.

The restriction to permutations matters. With the queried row fixed, direct and exclusion methods are interchangeable on permutations. A single reassignment of a different row separates them on the enlarged domain. The higher-level observer can also be changed by inserting an extra read. The models that agree on two reads no longer agree in general.

## Direct lookup is stable under arbitrary repetitions

Write z = qW, where q is any probability vector. In all direct certificates

    W[i,i] − W[i,j] ≥ 8.6                         for j ≠ i
    max_j W[i,j] − min_j W[i,j] ≤ 11.3           for every i.

Suppose q puts at least 0.8 of its mass on the intended address t. For any rival k, z_t − z_k is at least 0.8 × 8.6 − 0.2 × 11.3 = 4.62. The resulting softmax puts at least 1/(1 + 15 exp(−4.62)) > 0.8 on t. Pooling the values of any deterministic desk assignment, including many-to-one assignments, sends at least that mass to the intended next address. Since the initial query is one-hot, induction proves stability under any finite sequence of compatible 16-address tables and correctness of a final binary lookup. Inputs and table formats are supplied afresh at each stage. This result is about the repeated rule's mathematical action, not arithmetic drift in an arbitrary floating-point implementation.

## Exclusion is exact on permutations and follows a vacated desk after the edit

In all 15 main exclusion certificates the following bounds hold in every row i.

    59 ≤ W[i,j] − W[i,i] ≤ 62                     for j ≠ i
    max_{j≠i} W[i,j] − min_{j≠i} W[i,j] ≤ 0.2

The first read assigns weight less than exp(−59) to i and at least 1/(1 + 14 exp(0.2) + exp(−59)) > 0.055 to each other employee. Let h be the target desk under a permutation. After the first read, q_h is less than exp(−59) and q_k is at least 0.055 for every other desk k.

Now redirect one different employee to the target's desk. Define h instead as that employee's vacated desk. Its weight becomes zero. Every remaining desk has weight at least 0.055, including the target desk that now gets mass from the redirected employee. These are the same sufficient inequalities in both cases.

For z = qW and any rival k, expand z_h − z_k by rows. Row k contributes at least 59 q_k, row h contributes at least −62 q_h, and all others together contribute at least −0.2. Thus

    z_h − z_k ≥ 59 q_k − 62 q_h − 0.2 > 3.04.

The second read therefore places more than 1/(1 + 15 exp(−3.04)) > 0.58 on desk h. It always returns the target bit on permutations and the vacated desk bit on the targeted edit. Under independently fair bits, true and vacated bits are independent, giving exactly 50% population accuracy after the edit. It is exactly wrong whenever those two bits differ.

## Why a third lookup exposes the difference

Insert a second one-to-one directory before reading the bits. The correct address t after pooling retains mass greater than 0.58. Each competitor has mass below 0.42. For any k distinct from t, the preceding inequality with roles reversed gives

    z_k − z_t ≥ 59 q_t − 62 q_k − 0.2 > 7.9.

The correct address gets the least weight. This proves that the third read cannot be exact on every input. The reported 50.52% three-read accuracy is an empirical result. Some payloads, including constant payloads, necessarily produce a correct answer even with misplaced attention.

## What equivalence means in a generic attention head

For fixed keys k_i and an unrestricted scalar value at each location, two queries give the same weighted output for every possible choice of the values if and only if their attention weight vectors agree. Test a value vector with a single nonzero coordinate for necessity. For dot-product softmax, equality of those weights is equivalent to

    (q − q') · (k_i − k_1) = 0     for every i.

This follows by taking log probability ratios against position 1. A constant score shift cannot change a softmax. Thus relative key differences determine which query differences are observable. Restricting payloads, observing just a thresholded decision, or adding downstream readouts can change the equivalence relation. No conclusion about causal importance in a full network follows from an isolated attention heatmap.
