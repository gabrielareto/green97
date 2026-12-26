# Green 97 · A deletion argument for counting permutations with extra exclusions

**Public research draft G2.0 · 26 December 2026**  
**Proposed proof, open for scrutiny.** ChatGPT developed much of the mathematics. Independent human verification and a complete Lean proof are outstanding. Gabriel Arellano is the project contact.

[Manuscript · 23 pages](Green97_G2.pdf) · [Review questions · 1 page](Green97_G2_review.pdf) · [Contribution record](CONTRIBUTIONS.md) · [Reproduce the checks](checks/README.md)

## The question

How many permutations of an ordinary square board avoid all diagonal conflicts? [Problem 97 in Ben Green’s *100 Open Problems*](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=45) asks for an asymptotic. The draft studies this question through a more general counting problem for rainbow perfect matchings. A permutation must use each additional label at most once.

The key question for review is whether deleting one chosen cell exposes a cancellation in the average error of a determinant formula. For a state with $m$ rows left, the proposed normalising defect is $O(m^{-2})$. That error can be summed. The argument still needs to show that almost all the actual solutions pass through the states where the estimate applies.

Equation (2) proposes a relative asymptotic for full boards with fixed d, linear intersections and a doubly stochastic witness whose entries are uniformly comparable to 1/n and whose extra-label loads stay uniformly below one. Ordinary queens satisfy these hypotheses by the witness in §9.1. The conclusion concerns all solutions counted separately, including symmetric copies. There is no finite-size rounding guarantee.

## How to review

Choose one question in the [guide](Green97_G2_review.pdf). A partial reading is useful. Please [open an issue](https://github.com/gabrielareto/green97/issues) with the version, equation, hypotheses you used and the first gap, counterexample or relevant reference. Issues are public. An optional [response form](response.txt) is available.

## Where each part is used

| Step | Evidence to examine | What depends on it |
| --- | --- | --- |
| Initial balance and regularity | §§1–3, pp. 1–4 | A uniform spectral gap and inverse estimates on the states used in the proof. |
| One deletion | §4, pp. 4–6, §12, pp. 18–19 | Equations (7), (8) and (12) combine to give (6). A per-step normalising error of order 1/m² can be summed down to the cutoff. |
| Terminal count | §5, pp. 6–7 | Removal of private labels leads to a permanent. Proposition 6 imports [Divoux and Wang, arXiv:2610.23755v1, Proposition 3.1](https://arxiv.org/pdf/2610.23755v1#page=8). Its proof is not reproduced here. |
| Auxiliary process | §6, pp. 7–9 | Equation (13) is an identity with an asymptotic error for unnormalised mass. A lower bound comes before sampling a uniform solution. |
| Uniform solution | §§7–8, pp. 9–13 | Lemmas 7 and 8 control vacancy tests. The last state requires a separate count of surviving conflicts. Lemma 9 handles two owners. The geometry in §8.1 rules that case out for ordinary queens. |
| Scope and interpretation | §§9–11, pp. 13–17, §13, pp. 20–21 | Applications, a finite comparison with the loop heuristic, an evaluation rule and failures outside the hypotheses. |

## Contributions and authorship

| Participant and stage | Intervention and consequence | Evidence |
| --- | --- | --- |
| Gabriel Arellano, 2017–2020 | Allowed coincidences in independent draws with replacement and counted them as failures. Asked about space remaining conditional on a legal pair. Implemented the four collision tests, joint failures and overlaps. One frame average still included attacking pairs. | [Drafts and code, with locators](CONTRIBUTIONS.md#early-work) |
| Arellano and ChatGPT, wider queens project | Arellano asked whether row exchanges could settle a double-attack probability and prioritised the ordinary full board when that route stalled. ChatGPT diagnosed the conditioning error and developed the weights, markers, determinant correction and two-law argument. The queens-specific proof proposal already existed in v0.1. | [What G2 inherited](CONTRIBUTIONS.md#inherited-work) and [8 × 8 check](evidence/conditioning.py) |
| Bill Parker, Arellano and AI systems, related coefficient work | [Parker’s work](https://doi.org/10.5281/zenodo.25073358) supplies a connected-component reduction and data through $C_8$. Parker discloses Claude assistance on software. Arellano pursued the extension and communicated it. ChatGPT developed the tree and cycle calculations in the [companion project](https://github.com/gabrielareto/q-queens-c9). Those coefficient checks do not verify G2. | [Boundary between projects](CONTRIBUTIONS.md#connected-coefficients) |
| Arellano and ChatGPT, G1 to G2 | Arellano requested a transferable justification of a heuristic prediction and attacks on (9)–(12), entropy and survival. ChatGPT developed the fixed-$d$ cancellation, private-label reduction and two-owner estimate. AI critiques led to the explicit determinant remainder and refined history argument. ChatGPT prepared the text, code and tests. | [Revisions and limits](CONTRIBUTIONS.md#generalisation) and [manuscript, p. 22](Green97_G2.pdf#page=22) |

These attributions describe work in the project. Records include earlier summaries and cannot settle first discovery. Arellano is the contact and ChatGPT is disclosed as an AI system. Publication authorship remains open. No human reviewer is credited with certifying this proof.

## How to cite this version

> *A deletion argument for counting permutations with extra exclusions*. Green 97 project, public research draft G2.0, 26 December 2026. Project contact Gabriel Arellano. Mathematical development with ChatGPT. https://github.com/gabrielareto/green97

Please include the commit identifier of the copy you used. This edition preserves the mathematics and equation numbering of G2. It updates provenance, public review instructions and references, and adds a stand-alone check of the early conditioning question.

## Changes from G1

G2 keeps the proposed formula, hypotheses and numbering (1)–(21). It incorporates the AI adversarial review into the argument. G1 is unnecessary for reading this version.

- The exact trace split (10) retains the surviving cells. Equation (22) bounds the remainder in (11). Equations (23)–(24) give an explicit family attaining the orders of the first estimate in (6), of (11) and of (12).
- The history-count derivation of (15) specifies the direction of absolute continuity. The conditioning cost is explicit throughout, with a tail bound in Lemma 8.
- Section 8 distinguishes thinning a fixed solution from averaging over uniform solutions. Equation (18) retains the logarithmic improvement. The final estimate keeps the uniform terminal error.
- Section 9 adds precedents and a finite Fourier expression for the determinant in the two row-group examples. Section 13 tests vanishing slack, unbounded d and duplicate labels.
- Section 14 records the limits of the checks and separates the human and AI roles. No verdict from a prior AI review is required to assess the draft.

## Reproduce the checks or build the PDFs

From the repository root on Linux, verify the manifest and replay the checks. The final command is a separate historical illustration.

~~~sh
sha256sum -c SHA256SUMS
python3 checks/run.py --quick
python3 checks/run.py
python3 evidence/conditioning.py
~~~

See **checks/README.md** for versions, tolerances, resource needs and the scope of each of the 12 programs. The recorded finite tests combine exact arithmetic, counts and numerical diagnostics. A pass cannot validate asymptotic uniformity, certify the external result or establish novelty.

The **paper** directory contains all LaTeX sources. The top-level PDFs are the supplied reading copies. To build separate copies inside **paper**, use pdfLaTeX with Latin Modern, AMS packages, mathtools, microtype, booktabs, geometry, fancyhdr, xcolor and hyperref.

~~~sh
cd paper
for doc in Green97_G2 Green97_G2_review
do
  for pass in 1 2 3
  do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode "$doc.tex" || exit 1
  done
done
~~~

PDF metadata may differ between builds. The manifest covers every distributed file except the manifest itself. It identifies the version under review and makes no claim to a public timestamp.
