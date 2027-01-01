# The original paper series

Three people each hold two private bits, one for each of the others. A sender sees all six bits and can leave a public message. By morning each person will remember just one bit of their own. If each keeps a preselected input, the message must be at least five bits long. If each remembers whether their two bits matched, four public bits suffice.

[Paper 12f](12-Identification/Three_Readers_One_Bit.pdf) gives the protocol on its first page. This four-page example makes a good starting point. It also shows why the series spends so much time specifying what a reader can see, compute and keep.

## Ways into the series

- **Abstraction and learning.** In [01](01-Manuscript/README.md) two histories can have identical summaries but respond differently to the next command. [02](02-Addendum/README.md) revisits the learning experiments. [03](03-Intervals/README.md) gives a two-switch example you can check by hand.
- **Shared computation.** Compare the two machines in [05](05-Local/README.md). Their outputs agree in pairs after relabelling the inputs for each inspection, yet computing all outputs together takes one public bit on one machine and 101 on the other. [06](06-Thresholds/README.md) finds the smallest inspection that settles whether one bit suffices in the parity model.
- **Limits and exact prices.** The task in [08](08-LastBit/README.md) needs one extra bit at every finite length. Drop that bit and even very long messages fail on at least a quarter of the inputs. For the sparse version of this problem, read [09](09-Entropy/README.md) §12.1 alongside [10](10-Interactions/README.md) §§5–6.
- **Experiment design.** [11](11-Capacity/README.md) asks how much can be inferred from small or imprecise measurements. [12](12-Identification/README.md) explains when you can save thousands of measurements by choosing the next one after seeing the previous result.

## Papers and proofs

The series includes 23 papers and a guide to the last eight. Open a number to find the argument, the steps checked in Lean and the accompanying calculation. Titles open the PDFs. Letters group papers released together. The [foundations map](../maps/FOUNDATIONS.md) follows individual questions across the series.

| Guide | Paper | Subject | Pages | Text |
|---|---|---|---:|---|
| [01](01-Manuscript/README.md) | [What can a distinction do?](01-Manuscript/Distinctions_Manuscript_v4.pdf) | Abstraction | 60 | [Text](01-Manuscript/Distinctions_Manuscript_v4.md) |
| [02](02-Addendum/README.md) | [When does search pay off?](02-Addendum/Distinctions_v4_Addendum.pdf) | Abstraction | 6 | [Text](02-Addendum/Distinctions_v4_Addendum.md) |
| [03](03-Intervals/README.md) | [Minimal change and independence](03-Intervals/Distinctions_Boolean_Intervals.pdf) | Abstraction | 19 | [Text](03-Intervals/Distinctions_Boolean_Intervals.md) |
| [04](04-Sharing/README.md) | [Who needs to see which inputs?](04-Sharing/Distinctions_Shared_Computation.pdf) | Broadcast | 18 | [Text](04-Sharing/Distinctions_Shared_Computation.md) |
| [05](05-Local/README.md) | [Local evidence and global computation](05-Local/Distinctions_Local_to_Global.pdf) | Broadcast | 46 | [Text](05-Local/Distinctions_Local_to_Global.md) |
| [06](06-Thresholds/README.md) | [How many outputs reveal a computation?](06-Thresholds/Distinctions_Observation_Thresholds.pdf) | Broadcast | 55 | [Text](06-Thresholds/Distinctions_Observation_Thresholds.md) |
| [07](07-Blocks/README.md) | [Computing together, observing separately](07-Blocks/Distinctions_Computation_in_Blocks.pdf) | Broadcast | 51 | [Text](07-Blocks/Distinctions_Computation_in_Blocks.md) |
| [08](08-LastBit/README.md) | [The last bit of a shared computation](08-LastBit/Distinctions_The_Last_Bit.pdf) | Broadcast | 55 | [Text](08-LastBit/Distinctions_The_Last_Bit.md) |
| [09](09-Entropy/README.md) | [Composition and the entropy cone](09-Entropy/Distinctions_Composition_and_Entropy.pdf) | Entropy | 23 | [Text](09-Entropy/Distinctions_Composition_and_Entropy.md) |
| [10](10-Interactions/README.md) | [What interactions reveal](10-Interactions/Distinctions_What_Interactions_Reveal.pdf) | Identification | 49 | [Text](10-Interactions/Distinctions_What_Interactions_Reveal.md) |
| [11a](11-Capacity/README.md) | [The price of precision](11-Capacity/The_Price_of_Precision.pdf) | Identification | 10 | [Text](11-Capacity/The_Price_of_Precision.md) |
| [11b](11-Capacity/README.md) | [How many exchanges reveal a network?](11-Capacity/How_Many_Exchanges.pdf) | Networks | 15 | [Text](11-Capacity/How_Many_Exchanges.md) |
| [11c](11-Capacity/README.md) | [When does remembering a bit help?](11-Capacity/Memory_and_Deadlines.pdf) | Memory | 10 | [Text](11-Capacity/Memory_and_Deadlines.md) |
| [11d](11-Capacity/README.md) | [Small networks and the entropy cone](11-Capacity/Small_Networks_and_Entropy.pdf) | Entropy | 15 | [Text](11-Capacity/Small_Networks_and_Entropy.md) |
| [11e](11-Capacity/README.md) | [The success probability of a sparse broadcast](11-Capacity/Sparse_Stability.pdf) | Reliability | 12 | [Text](11-Capacity/Sparse_Stability.md) |
| [12a](12-Identification/README.md) | [Finding a distinguishing experiment](12-Identification/Finding_a_Distinguishing_Experiment.pdf) | Identification | 8 | [Text](12-Identification/Finding_a_Distinguishing_Experiment.md) |
| [12b](12-Identification/README.md) | [How many experiments are enough?](12-Identification/How_Many_Experiments.pdf) | Identification | 17 | [Text](12-Identification/How_Many_Experiments.md) |
| [12c](12-Identification/README.md) | [Identifying collective exchange costs](12-Identification/Collective_Computation.pdf) | Networks | 14 | [Text](12-Identification/Collective_Computation.md) |
| [12d](12-Identification/README.md) | [Six readers need groups of nine](12-Identification/Six_Reader_Networks.pdf) | Networks | 9 | [Text](12-Identification/Six_Reader_Networks.md) |
| [12e](12-Identification/README.md) | [When deadlines defeat cycle packing](12-Identification/Irreversible_Decisions.pdf) | Memory | 12 | [Text](12-Identification/Irreversible_Decisions.md) |
| [12f](12-Identification/README.md) | [What should three readers remember?](12-Identification/Three_Readers_One_Bit.pdf) | Memory | 4 | [Text](12-Identification/Three_Readers_One_Bit.md) |
| [12g](12-Identification/README.md) | [A flat boundary in the entropy cone](12-Identification/The_Entropy_Boundary.pdf) | Entropy | 7 | [Text](12-Identification/The_Entropy_Boundary.md) |
| [12h](12-Identification/README.md) | [A five-eighths bound for two repetitions](12-Identification/Sparse_Error_Thresholds.pdf) | Reliability | 10 | [Text](12-Identification/Sparse_Error_Thresholds.md) |
| [12i](12-Identification/README.md) | [What does an experiment identify?](12-Identification/Research_Connections.pdf) | Guide | 5 | [Text](12-Identification/Research_Connections.md) |

[Paper connections](../Guide/Dependencies.csv) · [Section finder](../Guide/Sections.csv) · [Overview](../README.md)
