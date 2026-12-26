# Green 97 · Technical contribution record

**G2.0 · 26 December 2026** · [Manuscript](Green97_G2.pdf) · [Review guide](Green97_G2_review.pdf) · [Finite checks](checks/README.md)

The proof proposed here grew out of the wider *n-queens* project. The ordinary-board argument existed before the separate Green 97 discussion. The contribution of a branch depends on what passed into the next version. The table entries below distinguish asking a question, deriving a formula, programming a test and assessing its result.

**Evidence.** The reconstruction uses extracted text of dated Word drafts, R source, the earlier mathematical notes, code and versioned packages, explicit project instructions, and summaries of earlier conversations. Dates identify surviving records. Some Word equations were missing in extraction. Earlier conversations were recoverable in part through summaries, without a complete verbatim transcript. The private drafts and conversations are identified by locator where relevant. Only public or distributed materials are linked. The chronology supports project attribution and cannot settle first discovery. ChatGPT compiled this record.

## Early work

| Record | Documented human work | What carried forward |
| --- | --- | --- |
| 4 October 2017, G. Arellano, `n-queens3.docx`, discussion of Petković and the forbidden region | Allowed independent square draws with replacement. Multiple queens could land on one square. Coincidence made a trial fail. | This decision separates the sample space from the event of interest. Each legal set of $k$ queens has $k!$ successful orders. The weighted construction appeared later. |
| 12 November 2017, `n-queens4.docx`, paragraph beginning “La probabilidad que nos interesa” | Asked for the distribution of threatened cells over the 1,288 already legal pairs on an 8 × 8 board. | The relevant population matters. A question about legal prefixes differs from one about prefixes of a uniform full solution. |
| 20 February 2019, `n-queens5.docx`, February note | Recorded that threatened regions overlap even after a successful placement. | Adding separate attacked areas can double-count squares. |
| 26 April 2020, `queens.R` lines 165–168, `qqq.R` lines 7–39, 67–86 and 117, `q2.R` lines 135–159 | Sampled with replacement, included the occupied square, tested equality of $i,j,i-j,i+j$, tabulated the three pairwise conflicts of a triple, flagged their dependence, weighted concentric frames and counted unions of attack regions. The innermost additional frame has weight zero for even side lengths. | The four collision conditions are the labels of [§9.1](paper/examples.tex). The frame statistic was insufficient for the completion problem. |

The choice of sampling model was explicit. The frame calculation and coincidence convention have precedents in [Landau (1896), p. 368](https://oeis.org/A047659/a047659.pdf?b%27%27=#page=2) and [Chaiken, Hanusa and Zaslavsky (2015), §3, equation (3.1)](https://arxiv.org/pdf/1402.4880#page=5), respectively. This establishes prior use, independently of whether those works influenced the early drafts. The 2017 draft itself mentions Petković.

### What the original question and the code each measured

In `qqq.R` lines 195–203 the term for two existing queens averages over every pair of independent draws. The 21 December 2026 AI-assisted analysis, *k_reinas_desde_la_base*, pp. 1–3, distinguished that calculation from the conditional average requested in 2017. A further comparison with the full-solution law was recorded on 25 December.

| Population on 8 × 8 | Exact diagnostic | Meaning |
| --- | --- | --- |
| 4,096 ordered pairs of independent draws | 103,904 free-square incidences | Mean free area before imposing pair legality |
| 2,576 legal ordered pairs | 61,920 incidences, giving 10,320 legal unordered triples after division by six | Mean free area conditional on a successful pair |
| First two queens of a uniform full solution in random order | 236 of the 1,288 legal unordered pairs never occur | Probability depends on the number of completions |

For example, the pairs {(1,1),(2,3)} and {(1,1),(2,5)} each leave (9,10,5,1) free squares by frame, from outside in. They admit zero and one completion respectively. Coordinates in this illustration start at one. ChatGPT wrote and ran [this retrospective Python check](evidence/conditioning.py) for the public edition using the [recorded example and counts](evidence/conditioning.txt). It enumerates a small board for illustration only. The historical R scripts were inspected separately.

## Connected coefficients

The *q-queens* collaboration is related through the attack constraints and the counting problem. Its asymptotic parameter matters. A coefficient identity at fixed piece count $q$ need not control a relative error as $q=n$ grows.

- **Bill Parker.** [The top eight coefficients of the q-queens counting quasipolynomial, for every q, v1.0.3](https://doi.org/10.5281/zenodo.25073358) develops a reduction to connected contributions, provides $C_1$ through $C_8$ and obtains the coefficients through $\gamma_7$. Section 6 identifies the leading term of $C_9$ needed next. The [software record](https://github.com/Mind37/q-queens-coefficients/tree/7c585e29687776c4cd91ab73c224f81be3308dd4) credits assistance from Anthropic Claude.
- **Gabriel Arellano and ChatGPT.** Arellano pursued and communicated the extension and requested a test of transfer beyond a single coefficient. Under his direction ChatGPT developed the incidence-tree calculation, the extension to one cycle, programs and checks in [*Counting nonattacking queens with trees and cycles*](https://github.com/gabrielareto/q-queens-c9). The [initial tree note](https://github.com/gabrielareto/q-queens-c9/blob/b369ee0f7a48db8175cef5b60909f800bd9aeef5/Queens_C9_check.pdf) targets $[n^{10}]C_9(n)=315730076277/10$. The [later derivation](https://github.com/gabrielareto/q-queens-c9/blob/main/docs/connected-coefficients.md) concerns fixed component sizes. It combines new terms with Parker’s lower-order data.
- **Scope.** The coefficient work uses equality blocks for the same four projections. Its tree and cycle expansions and its numerical tables are not inputs to the G2 argument. The loop determinant in [§10](paper/loops.tex) compares two finite predictors. No identification with a one-cycle coefficient from the related project is assumed. The records examined establish no review of G2 by Parker or Claude. No endorsement is implied.

## Inherited work

The following chain predates the Green 97 spin-off. Decisions in the first two entries rely partly on retrieved summaries of *n-queens problem*. The mathematical products were inspected directly.

| Stage | Intervention, execution and change of direction |
| --- | --- |
| 21–22 December 2026 | Arellano asked to revisit the experiment with replacement and prioritise the full ordinary board without hidden enumeration. He proposed continuous points with eight rays and a distance threshold. In *cruces_y_reinas*, pp. 1 and 5, ChatGPT examined the obstruction to using distance alone. *proyecciones_reinas*, pp. 2–5, retained the four projections and developed an exposure argument with vacancy markers. |
| 22–23 December | *last_square*, pp. 5–8, and *doble_ataque*, pp. 4 and 9, developed exposure, weights and an exchange identity. Arellano asked whether uniformity and row exchanges could determine a double-attack probability. *intercambio_filas*, pp. 1–3, found that local exchanges leave masses of connected classes free. Arellano then prioritised the cumulative error and the difference between ordinary and periodic boards. |
| 23 December | In *uniformidad_global_r1* and *resto_global_r1*, ChatGPT developed a determinant and repeated-square correction and a proposed summable mean deletion error under a comparison of two laws. *revision_green97*, pp. 1–2 and 11, records AI critiques concerning small children, null conditioning and a predecessor’s determinant factor. The uniform estimates require sufficiently large states. |
| v0.1, dated 24 December | The original review bundle already included `main/green97.tex` §§1–7, the result register, checks, the dense and rectangular notes, and the two revised Spanish notes. Section 1 used random markers in a weighted experiment. Section 6 used markers of actual vacancies in a full solution. Sections 3–7 already proposed deletion, the permanent comparison, the auxiliary and uniform laws, entropy and thinning for queens. |
| v0.4, 26 December, p. 20 | Arellano requested a Lean investigation of transfer and the local remainder, followed by balance estimates. ChatGPT prepared the formal work. The v0.4 record reports checks of abstract transfer and selected geometric and conditional steps. This edition includes no Lean certification of the general theorem. |

## Generalisation

**Which problem to pursue.** Arellano asked for comparison with existing proposals before expanding the formal work. He set the goal of a rigorous, relatively simple, transferable justification of a prediction already anticipated heuristically. The [online determinant heuristic](https://pieceofdiy.com/queens/7-solution-structure/) and the [multifold colouring model of Glock, Munhá Correia and Sudakov, §2](https://people.math.ethz.ch/~sudakovb/queens-completion-problem.pdf#page=5) are precedents. The comparison also considered [RiverMint78](https://github.com/RiverMint78/open-math-agents/blob/506726439af4994097f97742e562c1927fdc97e4/proofs/Green97.green_97.lean) and [asieke](https://github.com/asieke/open-math-agents/blob/8b1b3b885b5b6defd86c8a54d34b126ccf53c1b9/proofs/Green97.green_97.lean). Neither file is used as a proof dependency. No priority determination follows.

**G1.** ChatGPT extended the calculation from two diagonal labels to fixed $d$ extra labels per cell. It proposed the factor $\exp[-d(d+1)S_2/4]$, the cancellation in the weighted mean and [removal of private labels](paper/private.tex). It developed the [two-owner estimate](paper/uniform.tex) because crossed cells can share an extra label in the general model. For ordinary queens the two other corners would attack each other. G1’s p. 17 records this stage. The terminal comparison depends on [Divoux and Wang, Proposition 3.1](https://arxiv.org/pdf/2610.23755v1#page=8).

**G2.** Arellano specified (9)–(12), entropy and surviving configurations as targets for adversarial review. ChatGPT and parallel AI runs examined the argument, added the [exact trace split](paper/deletion.tex), [finite remainder bound and examples](paper/sharp.tex), [one-sided support condition in (15)](paper/entropy.tex) and [scope counterexamples](paper/boundary.tex). The labels in (9)–(12) refer to G1/G2. Earlier requests about Proposition 3 and equations (5)–(6) refer to the queens-only draft. A separate AI replay reproduced all twelve recorded program outputs byte for byte in the documented environment. Reproduction checks implementation consistency. It cannot certify the proof.

## Standalone contribution and authorship statement

Gabriel Arellano formulated his early queens calculation using independent draws with replacement, counting coincidences as failures. He asked how much space remains after a legal pair, implemented the four collision tests, measured attack overlaps and examined joint conflicts. His frame calculation included an unconditional average where the intended population was conditional. In the wider project he asked whether row exchanges could resolve a double-attack probability and then selected the cumulative full-board error for investigation. He requested comparison with earlier work, a transferable argument and adversarial examination of deletion, entropy and survival.

ChatGPT identified the conditioning mismatch and developed the weighted construction, determinant correction, deletion argument and comparison of two prefix laws already present in the ordinary-queens draft v0.1. In G1 it extended the calculation to fixed label multiplicity per cell, derived the proposed cancellation and private-label reduction and addressed conflicts with two owners. Following AI critiques, G2 made the determinant remainder and the cost of conditioning on rare subfamilies explicit. ChatGPT prepared the manuscript, programs, computational tests and this reconstruction.

Bill Parker’s connected-coefficient reduction and data supported a related tree and cycle calculation. His software record credits Claude. The coefficient results do not verify the full-board asymptotic. The present argument uses prior work on rainbow matchings, a determinant heuristic as a comparison and a uniform permanent estimate as an external theorem. The record includes summaries as well as direct evidence. It leaves individual priority and publication authorship open. Arellano is the project contact. ChatGPT is disclosed as an AI system. Independent human verification and a complete Lean proof of this theorem remain outstanding.
