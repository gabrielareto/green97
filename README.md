# Green 97 · Counting permutations with extra exclusions

**[C2 · A doubling test for Cloitre's strong queens conjecture](cloitre-c2/)**
Hexagon submission `2612.11386` · [Read the note](cloitre-c2/Cloitre_C2.pdf) · [Lean proofs and scope](cloitre-c2/anc/README.md) · [Tests and technical contributions](cloitre-c2/README.md#technical-contribution-record)

C2 proposes a disproof of the unit-prefactor equivalent for [OEIS A000170](https://oeis.org/A000170) without estimating the exponential rate. It needs a one-sided counting bound. The Lean proofs are partial and no part of C2 has been checked and understood by a human at submission. The [CC BY 4.0 licence](cloitre-c2/README.md#source-and-licence) applies to the C2 directory.

## General counting proposal

**G2.2 · 29 December 2026 · Research draft with a proposed proof.**
The mathematical argument is substantially AI-generated. A complete Lean proof and independent human verification remain open. Gabriel Arellano is the project contact.

[Read the 32-page note](g2.2/Green97_G2_2.pdf) · [Browse the source](g2.2/main.tex) · [Audit and reproduce](g2.2/README.md) · [Technical contributions](g2.2/README.md#provenance-and-technical-contribution-record)

## What is the claim?

[Ben Green’s Problem 97](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=45) asks how many ordinary $n$-queens placements there are asymptotically. The proposed answer is a function of the board whose ratio to the count should tend to one. It requires no known queen counts. [Page 30](g2.2/Green97_G2_2.pdf#page=30) gives the formula and a map from the general argument to this case.

The method compares a prediction before and after deleting a cell. On regular residual boards the proposed relative error after averaging one deletion is $O(m^{-2})$ with $m$ rows left. Summing this error only works if the exceptional paths carry little mass under **both** the weighted process and a uniformly ordered solution. The proof uses a determinant and a terminal estimate for a permanent. A coarser estimate of the logarithm has fewer dependencies.

| Purpose | Current materials |
|---|---|
| Hexagon | [One source ZIP with ancillary Lean files](g2.2/Green97_G2_2_Hexagon.zip) · [metadata, disclosures and decisions](g2.2/README.md#hexagon-handoff) · [build record](g2.2/logs/tex.txt) |
| Check the argument | [Entropy and permanent audits](g2.2/README.md#targeted-audit) · [what depends on what](g2.2/README.md#what-survives-each-dependency) · [replay results](g2.2/logs/replay.txt) |
| Lean | [Source project ZIP](g2.2/Green97_G2_2_Lean.zip) · [precise coverage](g2.2/README.md#lean-coverage) · [typed premises](g2.2/logs/lean437/statements.txt) · [proof checks](g2.2/logs/lean437/run.txt) |
| Left to Solve | [Ordinary-board target, prior work and open steps](g2.2/README.md#ordinary-queens-and-left-to-solve) · [upstream review](https://github.com/lefttosolve2/open-math-agents/issues/381709). No competing submission. |
| Sequence data | [Exact checks for sizes 0–9](g2.2/checks/ordinary.txt) · [input credits and limits](g2.2/README.md#sequence-evidence). No new term is claimed. |

Run `python3 -B g2.2/replay.py --quick` from this directory. The [full procedure](g2.2/README.md#reproduction) separates computational reproduction from formal checking. The [pinned code](https://github.com/gabrielareto/green97/tree/877ca73498198ac30a303079517bd434b87ef5d8/g2.2) is identified by the digest of [CORE.sha256](g2.2/CORE.sha256) on p. 31. See the [complete G2.2 manifest](g2.2/SHA256SUMS).

## What changed and who contributed?

| Participant | Contribution and evidence |
|---|---|
| Gabriel Arellano | In the [2017–2020 work](CONTRIBUTIONS.md#early-work), chose independent draws with replacement, counted coincident squares as failures, asked for available area conditional on a legal pair and tested four line projections and unions by frame. He later raised row exchanges, cumulative error and the ordinary versus periodic distinction. He selected the determinant remainder, entropy, survival and permanent arguments for targeted checks, then asked which hypotheses Green 97 needs. |
| ChatGPT and Codex | Developed the vacancy balance, fixed-degree correction, local cancellation and two-law strategy. AI critiques led to the one-way support condition and explicit remainder. AI work in G2.2 separated the logarithmic estimate, tested singular-gap failures and wrote the exposition, tests and Lean proofs. The latest additions [exclude crossed conflicts](g2.2/formal/G2/Ordinary.lean) and [derive the conditional error bound](g2.2/formal/G2/Envelope.lean). |
| External and neighboring work | The [permanent estimate of Divoux and Wang, Proposition 3.1](https://arxiv.org/pdf/2610.23755#page=8) is an external input. [Earlier heuristics and other proposals](g2.2/README.md#closest-work-and-limits-of-comparison) inform the comparison. [Bill Parker’s connected-coefficient work](https://doi.org/10.5281/zenodo.25073358) supported a separate calculation in the wider queens project. |

Arellano’s modelling and test choices do not establish authorship of the determinant formula. The AI runs shared project information. Neither their agreement nor the verified conditional theorems establish the full asymptotic. The evidence leaves priority, publication authorship and responsibility for the whole argument unresolved. See the [standalone disclosure](g2.2/README.md#standalone-technical-contribution-and-authorship-statement).

## Versions

- [C2](cloitre-c2/) is the separate proof proposal for Cloitre’s strong conjecture.
- [G2.2](g2.2/) holds the current manuscript, programs, formal work and evidence. [Hexagon 2612.11312v1](https://hexagonmath.org/2612.11312v1) is the G2.2 record. The linked G2.2 handoff describes its pre-deposit state.
- [G2.0 at 18cc95a](https://github.com/gabrielareto/green97/tree/18cc95acd269873ef9c8845834b258024a594aeb) preserves the 26 December version. The original top-level PDFs, `paper/`, `checks/`, `evidence/` and `CONTRIBUTIONS.md` remain at their historical paths to keep links working. Use the materials under `g2.2/` for the current claims.
