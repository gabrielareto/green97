# The strong asymptotic equivalent for ordinary n-queens is false

Let a(n) count permutations of Fin n with distinct integer diagonal classes on the ordinary board. The submitted target negates the existence of a constant c > 0 for which a(n) divided by n! / c^n tends to one.

## Compared statements

- `OMA.disproof` — Negation of the strong equivalent in the integrated proof. The final statement directly expands the former type_of% reference to the catalogue statement.
- `Reviewed.negative` — The same disproof for injective signed diagonals and an explicit epsilon limit.
- `Reviewed.quantitative` — For every t below sqrt(2) exp(-3/10), the doubling ratio exceeds t at arbitrarily large powers of two.
- `Reviewed.bound` — Any positive limit K of the normalized count for fixed c > 0 satisfies K ≥ sqrt(2) exp(-3/10).

## Scope

The count includes every orientation, without quotient by symmetry. Fin 0 contributes the empty permutation. The quantifier binds a single positive real independent of n. The limit is over all natural numbers, so a subsequence obstruction suffices. The doubling ratio is binom(2n,n) a(n)^2 / a(2n). The lower bound for K assumes that the normalized count has a positive limit. Neither existence of such a limit nor exclusion of the weaker exponential rate follows. The two disproof statements share a proof.

## Sources and changes

The conditional 2612.11386v1 is a predecessor. The [dyadic extension](https://github.com/gabrielareto/green97/tree/f45883c113a1abecbba64a5703fd7b1fc2a1a380/cloitre-dyadic) accompanies the submitted revision 2612.11386v2. This snapshot adds Extension.lean and its separate Challenge statements.

[Mathematical source](https://hexagonmath.org/2612.11386v1) · [Pinned Lean source](https://github.com/lefttosolve2/open-math-agents/blob/20028a06d74a1aae2a1affd534ae93f51b28ac26/proofs/oeis-a000170.lean)

Split the 16,579-line proof into Counting and Solution. Repeated the count definition, removed the conjecture hole and expanded the negation. Changed Lean 4.33.1 to 4.37.1 and used explicit Mathlib imports. The port qualifies matrix operations, unfolds the swap in the inclusion identity, updates ordered product inequalities and simplifies the size parameter before ring normalization. Lean and Lake both built the local sources. The Lake replay used local copies of pinned dependencies. No registry check is claimed.

This is an isolated source port of a selected development. It contains the proof code directly. Each comparison hole is confined to Challenge.lean. The solution uses no conjecture import. For reproduction on a clean trusted checkout use `lake build` and then `lake comparator --paranoid --json` on a supported Linux host with bubblewrap. The allowed axioms are propext, Quot.sound and Classical.choice. No novelty or independent human verification is claimed.

## Credit and rights

Gabriel Arellano — Choice of the slope-free test, balance and uniform deletion estimates. OpenAI systems developed the mathematical arguments, Lean code and checks under human research direction. This adaptation was prepared by Codex. Individual historical model builds and total cost are unknown. Source relationships and prior credits are in `formalization.yaml`.

**Apache-2.0**. See LICENSE at the root of this snapshot. Earlier source licenses and credits are preserved.

Human role: project authorship, research direction and maintenance. The proof and its alignment checks were developed using AI. No personal human verification or understanding of the proofs is claimed.
