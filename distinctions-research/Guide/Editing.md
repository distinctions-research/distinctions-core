# How we edit a mathematical argument

A sentence about a result has to survive a change of audience. Someone who reads only the first paragraph should be able to tell a friend what the experiment does. Someone who reads only the theorem should recognize that experiment.

## Pick a reader before writing

| Reader | What they came to do | What earns the next paragraph |
|---|---|---|
| Curious visitor | Try an idea | An action they can take and an outcome they can predict before seeing the answer |
| Student | Reconstruct an argument | A worked example, then the general rule and one case where it breaks |
| Mathematician | Inspect a proof | Quantifiers, the hard step and a precise way to locate it |
| Physicist from another field | Decide whether a model applies | An apparatus, the permitted controls, observables and units, and what changes on adding an assumption |
| Experimentalist or programmer | Repeat a comparison | Inputs, costs, baseline, command, expected output and tolerance |
| Proof maintainer | Find what a change affects | Qualified symbol, surrounding variables, package and the two directions of dependency |

Choose one primary reader for each page. Give the others a short route to the account they need. A plain-language opening can share a page with a difficult proof. Keep the transition visible in the heading.

## A small edit with a large consequence

An early summary said that identifying two tables cost 64 and 65 probes. That suggests learning the entries of an unknown table. In this experiment the auditor already has a copy.

> Someone may have shuffled the profiles among 37 sites. How many parity questions will certify that every profile is still in place? Two tables agree in rank at every degree. One takes 64 questions and the other takes 65.

The [audit](../Books/What_a_World_Must_Remember.md#an-audit-with-one-passing-path) gives the permitted questions. The [formal result](../distinctions-lean/Distinctions/Fifty/Expected.lean#L146) also prices quadratic questions. A difference of one is enough to disprove any exact pricing rule based only on those ranks. That last sentence explains why the reader should care.

## Revise in four passes

1. **Reconstruct the claim.** Write down two situations the observer has to distinguish. Record what the observer knows before the experiment. Identify the cost, error convention, dimension and quantifiers. Compare every number with its source. When a proof is conditional, put the decisive condition where a skimming reader will see it.
2. **Give the page a shape.** Write the example without referring to the general theory. Ask where a reader would first need a definition. Move it there. Replace the paragraph explaining the organization with a heading that names the problem. Stop when the reader has a conclusion and a reason to believe it.
3. **Read across pages.** Read the openings of five neighboring pages aloud. Remove repeated introductions. Replace a vague noun with the thing being measured. Give the actor a verb. If a sentence would work just as well in an unrelated paper, cut it. Keep a repeated term when changing it would suggest a second mathematical object.
4. **Try to break the reading.** Give the page to someone who has not seen the source. Ask them to predict the result after relaxing one assumption. Have a second reader follow the citation and check the strongest sentence against the actual statement. Resolve the discrepancies, then repeat the checks on the exported copy.

For the lamp, the phrase “the light is on” changes the problem. Under that promise two messages suffice. To force three, the display must also work in a dark room. Check the reader’s starting information as closely as the algebra.

## House rules

- State a result's consequence with a comparison or a counterexample. Omit adjectives about its importance and unsupported priority claims.
- Keep one name per object within an argument. Explain a symbol in words at its first consequential use. Give dimensional quantities units. Say when a number counts states, bits, attempts or seconds.
- Use an equation when the reader will need it again. Explain which term changes in the next step. Read the surrounding sentence with the equation spoken aloud.
- Name a theorem, written argument, numerical experiment or conjecture accurately. A proof of necessity can leave existence open. A later correction belongs beside the link to the earlier paper.
- Use informative link text. Give figures a question to answer, label the scales and supply a text alternative with the actual conclusion. A film needs controls, a transcript and a static explanation. Let the reader choose when motion starts.
- Preserve the text of historical papers. Put a correction or reading note in the accompanying guide. If a book changes, check its figures, page references, print copy and screen edition together.

## Checks before review

Run `python3 -B tools/editing.py --report`. It checks the guides and entry pages for copied passages, filler, drafting marks, missing image descriptions and unusually long paragraphs. The report points to sentences worth reading aloud. A short sentence can still be wrong. The publication checks and examples are in [Verification](Verification.md).

The practice behind these rules draws on Paul Halmos, *How to Write Mathematics*, especially his advice on rewriting and the reader’s knowledge, the American Physical Society’s guidance for *Physics* Viewpoints across fields, and the W3C Web Accessibility Initiative’s *Images Tutorial* on complex images. The [lamp proof](Lamp.md) and the [disk argument](Memory.md) show how the same mathematical standard can support different amounts of notation.
