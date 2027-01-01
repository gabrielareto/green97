# A conditional doubling criterion and finite estimates for ordinary queens

A positive eventual gap, sublinear upper control and an arbitrarily small eventual cost of doubling obstruct a logarithmic equivalent. The proof also gives finite slack, projection, deletion, trace and centering identities or estimates, a diagonal predicate equivalence, and a conditional exclusion for positive bases.

## Compared statements

- `Dyadic.obstruction` — C2, p. 1. Doubling obstruction from upper, lower and cost conditions.
- `Dyadic.noFit` — C2, p. 1. Vanishing error around a doubling-additive sequence is impossible under the same bounds.
- `Dyadic.pairedSlacks` — C2, p. 2. Finite identity for nonzero slacks and boundary values 1. No board indexing.
- `Geometry.sixDSum` — C2, p. 3. Power sum on the truncated range.
- `Geometry.massCost` — C2, p. 3. Moment bound for both parities with a positive number of pairs.
- `Geometry.projection` — C2, p. 3. Scalar lower bound 2/5 for the paired sum. The projection from the matrix is on paper.
- `Deletion.pairUnique` — C2, p. 2, 8. Two different coordinate families on integer cells determine the cell.
- `Deletion.hit_iff` — C2, p. 8. The finite contact encoding agrees with equality on each family.
- `Deletion.six` — C2, p. 8. Six surviving ordered distinct pairs on a single hit.
- `Deletion.proxyError` — C2, p. 8. Exact comparison of the proxy and the linearized increment via contact classification.
- `Deletion.massRemoved` — C2, p. 7. Deleted mass from the four loads subtracting three copies of the pivot.
- `Deletion.pairMass` — C2, p. 8. Mass of destructions leaving an ordered pair alive, an additional C1 check.
- `Deletion.squareAt` — C2, p. 8. Lost squared weights for a fixed choice, with the pivot correction.
- `Deletion.squareAverage` — C2, p. 8. Weighted second moment of loss alone for any nonrepeating list of cells.
- `Bridge.splitObstruction` — C2, p. 11. Quantitative incompatibility of the two prior local tests given dyadic hypotheses.
- `Bridge.excludesEquivalent` — C2, p. 1. Ratio exclusion for general count and denominator sequences under the dyadic hypotheses and elementary log laws.
- `C2.absoluteTest` — C2, p. 11. Equivalence with the natural absolute value of integer differences, for any map on Fin n.
- `C2.contraction` — C2, p. 8. Double-sum identity for the proxy trace under symmetry and the diagonal identity.
- `C2.proxySubtract` — C2, p. 8. Per-cell subtraction given the explicit expressions for a single contact.
- `C2.proxyBounds` — C2, p. 8. Three finite error sums under the size, mass and survivor hypotheses.
- `C2.quadraticTrace` — C2, p. 8. Trace correction in degree two given an entry majorant, row bound and total mass.
- `C2.response` — C2, p. 6. Weighted response from the axis equations and incidence sum two.
- `C2.meanZero` — C2, p. 7. Exact centering from unit response sums.
- `C2.combine` — C2, p. 7. Pointwise cancellation from equations 5 to 7, with three error terms.
- `C2.localDrift` — C2, p. 7. Conditional bound on twice the mean, scaled by the total mass m, under the displayed expansions, uniform radii and axis equations.
- `C2.composite` — C2, p. 1, 3, 4. Conditional exclusion of any positive base using the finite scalar projection and dyadic lemma. Assumes the count and matrix estimates and elementary log laws.

## Scope

The sequences Q, fac, T and f are field-valued parameters. The application requires eventual positivity, logarithm and power laws, continuity at one, 2 ≤ 3ℓ, and the gain, count, cost and upper estimates. Neither Q nor fac is tied to a combinatorial count here. The determinant projection, counting argument and real specialization remain external. The later unconditional result has separate provenance.

## Sources and changes

[Mathematical source](https://hexagonmath.org/2612.11386v1) · [Pinned Lean source](https://github.com/gabrielareto/green97/tree/f2a672c273af9f92ee4fccec337c8ef918bd2d69/cloitre-c2/anc)

Reconstructed the comparison questions from the source audit. Grouped ten source modules in the same order as the definitions to preserve Lean-generated matchers.

This is an isolated source port of a selected development. It contains the proof code directly. Each comparison hole is confined to Challenge.lean. The solution uses no conjecture import. For reproduction on a clean trusted checkout use `lake build` and then `lake comparator --paranoid --json` on a supported Linux host with bubblewrap. The allowed axioms are propext, Quot.sound and Classical.choice. No novelty or independent human verification is claimed.

## Credit and rights

Gabriel Arellano — Choice of slope-free test and audit goals. OpenAI systems developed the mathematical arguments, Lean code and checks under human research direction. This adaptation was prepared by Codex. Individual historical model builds and total cost are unknown. Source relationships and prior credits are in `formalization.yaml`.

**CC-BY-4.0**. See LICENSE at the root of this snapshot. Earlier source licenses and credits are preserved.

Human role: project authorship, research direction and maintenance. The proof and its alignment checks were developed using AI. No personal human verification or understanding of the proofs is claimed.
