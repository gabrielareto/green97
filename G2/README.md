# Conditional concentration for sparse lists and transfer estimates for permutations

Bounded-occurrence square-free lists of binary observations satisfy finite single-list and simultaneous deviation bounds under conditional entropy and exposure hypotheses. Additional statements give an integer feasible weighting of the ordinary board, a conditional matrix contraction and two scalar relative-error transfers.

## Compared statements

- `G2.Limit.transfer` — p. 30. Vanishing h and eventual TransferAt give relative error by combining W = Q·u with good masses, positive F and a close surrogate S.
- `G2.Envelope.transfer` — p. 30. The explicit two-sided sandwich with common vanishing t implies the same conclusion. Both limits use an epsilon bound without division.
- `Targets.oneList` — Lemma 8. An admissible list and nonnegative t with 2·constant8·h ≤ t² give a two-sided exponential tail for the normalized raw sum.
- `Targets.manyLists` — Lemma 8. For inverse y threshold, n = y^(q+4), h = t⁴, and the stated polynomial and scale conditions, the union probability times n^b is at most one.
- `Targets.feasibility` — §9.1. From n = 4 onward a four-band matrix with entries 15 to 17 has row and column sums 16n and each realized diagonal has weight at most 31n/2.
- `Targets.spectral` — Proposition 6. Unit sums and a block quadratic lower bound δ < 1 imply a squared contraction factor (1−δ)² after centering. The index list carries multiplicities.

## Scope

The entropy budget must hold after every positive-mass restriction, with a history law for relevant positive marginals. The finite tail constant is the explicit constant8. Logarithms and exponentials are abstract functions with laws. The transfers presuppose eventual data with vanishing errors. No construction of these sequences for the queen count, general deletion asymptotic, permanent estimate or solution of Green 97 is asserted.

## Sources and changes

[Mathematical source](https://hexagonmath.org/2612.11312v1) · [Pinned Lean source](https://github.com/gabrielareto/green97/tree/f2a672c273af9f92ee4fccec337c8ef918bd2d69/g2.2/formal)

Copied the definitions needed by the two list estimates, the matrix bound and the board witness into the Challenge. Grouped the proof sections and dropped the unused chain, budget, ordinary and test files.

This is an isolated source port of a selected development. It contains the proof code directly. Each comparison hole is confined to Challenge.lean. The solution uses no conjecture import. For reproduction on a clean trusted checkout use `lake build` and then `lake comparator --paranoid --json` on a supported Linux host with bubblewrap. The allowed axioms are propext, Quot.sound and Classical.choice. No novelty or independent human verification is claimed.

## Credit and rights

Gabriel Arellano — Prior modeling and selection of transfer and entropy targets. OpenAI systems developed the mathematical arguments, Lean code and checks under human research direction. This adaptation was prepared by Codex. Individual historical model builds and total cost are unknown. Source relationships and prior credits are in `formalization.yaml`.

**CC-BY-4.0**. See LICENSE at the root of this snapshot. Earlier source licenses and credits are preserved.

Human role: project authorship, research direction and maintenance. The proof and its alignment checks were developed using AI. No personal human verification or understanding of the proofs is claimed.
