# A doubling test for Cloitre's strong queens conjecture

**C2** · [Hexagon 2612.11386v1](https://hexagonmath.org/2612.11386v1) · Published 29 December 2026 · Proof proposal with partial Lean verification

Gabriel Arellano is the listed contributor and project contact. The text is primarily AI-generated. At submission, no part had been checked and understood by a human.

[Read the 12-page note](Cloitre_C2.pdf) · [TeX](main.tex) · [Submitted source ZIP](Cloitre_C2_Hexagon.zip) · [Lean guide](anc/README.md) · [Attribution](#technical-contribution-record) · [Publication and licence](#source-and-licence)

Cloitre's strong conjecture for [OEIS A000170](https://oeis.org/A000170) would force a ratio at board sizes $n$ and $2n$ to tend to one. The proposed disproof gives

$$
\limsup_{n\to\infty} \binom{2n}{n}\frac{Q_n^2}{Q_{2n}} \ge \sqrt{2}\,e^{-3/10} > 1.
$$

Here $Q_n$ counts ordinary nonattacking placements, with distinct rotations and reflections counted separately. Pages 1–4 reduce the contradiction to a one-sided count. Pages 5–10 present the argument for that count. Pages 11–12 document the dependencies and contributions.

**Verification boundary.** [The conditional Lean theorem](anc/Cloitre.lean) treats the count and certain estimates as inputs. [The statement map](anc/formalization.yaml) lists each verified result. **Subsequent formal proof.** [PR 407593](https://github.com/lefttosolve2/open-math-agents/pull/407593) was merged on 30 December 2026. [OMA.disproof](https://github.com/lefttosolve2/open-math-agents/blob/20028a06d74a1aae2a1affd534ae93f51b28ac26/proofs/oeis-a000170.lean#L16563-L16579) refutes the strong conjecture for all positive constants. [Left to Solve](https://lefttosolve.com/p/oeis-a000170) still listed statement review as pending on 1 January 2027. The [dyadic supplement](../cloitre-dyadic/source/anc/README.md) derives the quantitative obstruction separately. The [additional G2 implication](../audit/Transferencia.lean) needs the scalar hypotheses. The archived signature covers the earlier selected statements only.

**Relation to [G2.2](https://hexagonmath.org/2612.11312v1).** C2 specializes the balanced predictor and deletion method. A lower bound from a single probability distribution suffices. The analysis of exceptional solutions under a second law drops out. [The general proposal](../g2.2/) is separate.

## Mathematical checks

For the ordinary count Q(n), the conjecture forces D(n) = binom(2n,n) Q(n)²/Q(2n) to tend to 1. The proposed lower bound on its limsup is √2 exp(−3/10) ≈ 1.047675175. This leaves both the existence of a constant prefactor and its value open. There is no estimate of the exponential base in C2.

| Issue | What changed or was checked | Limits of the check |
|---|---|---|
| Constant gap | Separate truncated odd test vectors for the individual rows and columns give the additional 2/5 in the trace bound on p. 3. | Lean proves the final scalar inequality for both parities. The matrix projection and the symmetry of the optimizer are in the text. |
| Counting upper bound | A marker for each unoccupied diagonal and a random order bound the logarithmic error by o(n). | All 83,956 nonempty pending sets, counted with their solutions, were checked at n = 4, 5. The proof for general n is on p. 4. |
| Bias in deletion | Equation (4) has exactly centred leading term. Pages 7–8 distinguish disjoint cells, one shared label and the deleted cell. Total absolute error bounds have no multiplier for the number of labels. | Lean checks the contraction and scalar bounds under explicit hypotheses. Analytic estimates connecting them to rebalanced children are on paper. |
| Stopping and completion | Uniform inverse bounds, stopped log weights, surviving common columns and a union bound isolate terminal boards. Counting good prefixes alone suffices. | Pages 5–6 and 9–10 are essential. The formal development assumes the count bound. G2.2's full proposed asymptotic is unused. |
| External input | The centred terminal matrix has maximum entry O(1/m) in absolute value and spectral norm at most 1−c for fixed c > 0. | The uniform estimate in [A. Divoux and S. Wang, The maximum number of Hamiltonian cycles in tournaments, arXiv:2610.23755v1 (2026), Remark 2.1 and Proposition 3.1](https://arxiv.org/html/2610.23755v1#S3) is used as stated. Its proof has not been independently certified here. |

## Reproduce the checks

Run from the cloitre-c2 directory of a fresh repository checkout. Read scripts before execution. On a system with GNU coreutils, Bash, Python 3, Lean 4.37.1 and the named replay tools available, use

```sh
sha256sum -c SHA256SUMS
(cd anc && bash audit.sh)
(cd tests && bash run.sh)
```

- [Build record](build.txt) covers the exact [source archive](Cloitre_C2_Hexagon.zip). Extract that ZIP separately. Run `pdflatex -no-shell-escape -halt-on-error main.tex` three times from its root. The locally reproduced PDF matched the [repository PDF](Cloitre_C2.pdf) byte for byte with the recorded time settings. Different TeX versions or build timestamps can change PDF bytes.
- [Lean record](anc/verification.log) covers 26 selected roots and their dependencies. Six direct checkers accepted the exported terms. The two sandboxed Lake invocations failed during sandbox setup. The direct runs succeeded without that isolation. See [the build guide](anc/README.md) for executable names and scope. No exact-target comparison was run. The local build and replay took about 30 s with the tools already installed.
- [Test record](tests.log) used Python 3.12.16, NumPy 2.3.5 and SymPy 1.14.0, about 24 s locally. Exact tests include n = 4 through 9 by enumeration, n = 1 through 20 for the lift, n = 4 through 12 for the projections, and 112 choices on five rational arrays. Forty leading terms were individually nonzero. Weighted means vanished on all five arrays. Dropping the square-mass correction broke each cancellation. Both exact minor checks detected omission of the shift correction.
- The 4,758 floating-point choices on 16 states include the 3,878 choices in the eight ordinary states. Their totals must not be added. Synthetic tests include extra isolated labels. Finite tests can find errors and do not establish uniformity or asymptotic estimates. Timing excludes research and environment setup. Total model usage and financial cost were unavailable.

## Technical contribution record

| Participant or source | Intervention and consequence | Evidence and limits |
|---|---|---|
| Benoit Cloitre and prior work | The equivalent with unit prefactor defines the target. Zhang and Ma gave earlier numerical evidence of a nonunit prefactor. | [Cloitre, OEIS A000170, Formula, 10 Nov 2002](https://github.com/oeis/oeisdata/blob/539e9c691cf8155b3c1aee211f57bd15f6acab75/seq/A000/A000170.seq#L71), [C. Zhang and J. Ma, Counting solutions for the N-queens and Latin square problems by efficient Monte Carlo simulations, 2008, p. 5](https://arxiv.org/pdf/0808.4003#page=5). Neither source certifies C2. |
| Gabriel Arellano | Earlier modelling choices included independent square draws with replacement, treating coincidence as failure and testing for attacks on four label families. The present proof retains the ordinary attack geometry. Here he separated Cloitre from G2.2, excluded estimation of the exponential base, requested simplification, then requested mathematical closure, Lean checks and venue assessment. | [Project contribution record](https://github.com/gabrielareto/green97/blob/18cc95acd269873ef9c8845834b258024a594aeb/CONTRIBUTIONS.md) and directions given for this project. Earlier history is partly retrospective. The two sampling arguments in C2 have different laws. No derivation or verification of C2's inequalities by Arellano is documented. |
| Earlier ChatGPT work and project drafts | G2.2 developed the determinant and deletion approximation. A 26 December project calculation tested doubling. C1 adapted the comparison to a one-sided argument, developed the translation and lift, and replaced a more involved upper estimate with an ordering argument. | [G2.2, Hexagon 2612.11312v1](https://hexagonmath.org/2612.11312v1), a project calculation and the earlier C1 draft. The last two records are internal. The earlier fixed-number-of-queens exchange with Bill Parker gives no evidence of a check of this disproof. |
| Open Math Agents contributors | Dugongue supplied the formal statement, zxcipo753 the first reduction, and Zihanbubu with Codex a related dyadic argument before the internal numerical diagnostic. | [PR 11951](https://github.com/lefttosolve2/open-math-agents/pull/11951), [PR 285314](https://github.com/lefttosolve2/open-math-agents/pull/285314), [PR 355059](https://github.com/lefttosolve2/open-math-agents/pull/355059). C2 claims no priority for doubling. |
| ChatGPT and Codex in C2 | Developed the truncated coordinate tests and the local centring formula, checked stopping and completion, wrote the note, implemented Lean proofs, ran the tests and packaged the files. | [Source](main.tex), [formal statement map](anc/formalization.yaml), [tests](tests/). Separate AI runs shared materials. Exact individual model provenance was not available for every earlier step. |

**Standalone contribution statement.** Gabriel Arellano selected the strong equivalent, excluded slope estimation and specified the verification and disclosure objectives. ChatGPT and Codex developed the mathematical argument from the earlier deletion work, including the comparison of board sizes, the determinant gain, the centred deletion estimate and the one-sided count. AI systems generated the text, code and tests. The note identifies prior numerical and dyadic work and the external permanent theorem. Lean verification covers the stated selection of results. No human verification of the full argument is recorded. Project contact, authorship eligibility, priority and responsibility for correctness are distinct. See p. 12 for the full manuscript disclosure.

## Source and licence

**Citation.** Gabriel Arellano (contributor), *A doubling test for Cloitre's strong queens conjecture*. [Hexagon 2612.11386v1](https://hexagonmath.org/2612.11386v1), 29 December 2026.

[Hexagon](https://hexagonmath.org/about) publishes the ancillary files without checking the proofs. The [Lean guide](anc/README.md) describes the local checks. The ZIP returned by Hexagon matched [the archive in the original C2 commit](https://github.com/gabrielareto/green97/blob/cf6d4f463c61ad797d553b8d3b67826ce7291ddd/cloitre-c2/Cloitre_C2_Hexagon.zip) byte for byte. The archive SHA-256 is `0e35f531d207787187953dd2efd0de99f65c61810afc90582e543fb7b6db9f87`.

The [submitted archive](Cloitre_C2_Hexagon.zip) contains the manuscript source, eleven Lean files, the three Lake and toolchain files, a formalization map and a verification log. The reading guide, shell scripts, list of proof roots, numerical and exact tests and their logs are provided in this GitHub directory. See [SHA256SUMS](SHA256SUMS) for the file checksums.

The C2 deposit and this GitHub directory are licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/). Please credit Gabriel Arellano as project contact, cite *A doubling test for Cloitre's strong queens conjecture*, include the source and licence links, and indicate any changes. Retain the AI and prior-work disclosures when describing the provenance. [Sums.lean](anc/Sums.lean) adapts the G2.2 [finite sums](../g2.2/formal/G2/Base.lean), and [audit.sh](anc/audit.sh) adapts the export checks in [verify.py](../g2.2/formal/verify.py). G2.2 is available as [Hexagon 2612.11312v1](https://hexagonmath.org/2612.11312v1).
