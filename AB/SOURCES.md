# Provenance and proof map

Paths in this directory are modules in the current snapshot. The upstream proof and reduction sources are Apache-2.0. See the repository LICENSE and NOTICE. Changes include selecting the relevant sections, editing imports and namespaces, exposing definitions, removing unused targets, and adapting the Lean proofs to Mathlib v4.37.1. Original line ranges below are inclusive and precede the module split.

| Local modules | Mathematical role and source |
|---|---|
| Foundation, Base | [R3.H2 by @gabrielareto](https://github.com/lefttosolve2/open-math-agents/blob/6aed36b010afe9c13f908f95a46260a37350fc21/proofs/Green97.green_97.variants.simkin.R3.H2.lean), lines 88–13417. Full-board fits, deletion, determinant estimate. Split before PartPlan. The count was credited to @Dugongue with Claude Code. |
| Profile | Same R3.H2, lines 13419–13750 and 13774–13808. Comparison against a fixed finite profile. |
| Lift | [A000170 by @gabrielareto](https://github.com/lefttosolve2/open-math-agents/blob/65b75daeed14ce2424f0cb5ac9b087a19aa6dd02/proofs/oeis-a000170.lean), lines 7544–7919, 7924–7946, 13901–13930, 13932–13936 and 14229–14587. Omit the repeated reduced objective. |
| Lower, Endpoints | New composition. Control the amplified deficit along doublings from each starting order. Use an order-four witness and the infimum over all profiles. Retain the lower gain before passing to the count. |
| Entropy | The [Formal Conjectures Authors, Green problem 97](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/97.lean) supplied the injectivity convention. The comparison of counts is from H2. Adapted [R3.H1 by @bigdegenenergy](https://github.com/lefttosolve2/open-math-agents/blob/6aed36b010afe9c13f908f95a46260a37350fc21/proofs/Green97.green_97.variants.simkin.R3.H1.lean) to the local cost set. |
| SimkinBound | roots_of_cost adapted from [R3 by @bigdegenenergy](https://github.com/lefttosolve2/open-math-agents/blob/6aed36b010afe9c13f908f95a46260a37350fc21/reductions/Green97.green_97.variants.simkin.R3.lean). Identify the unique rate here using the finite infimum and transfer the lower estimate. |
| Price, Approx | Reflection follows PartFitSymmetry. Prove the exact cost and minimality of the fitted board. Amplify the rescaled excess to improve the quadratic error estimate. |
| Adaptive, Dynamic, Clock, Front, DataT, WeightT, MassT, Encode, Cancel, SumStage, FinishT, CountT, Corollary | Extend the H1 sequential code to history-dependent prices. Independent finite clocks, monotone comparison, cancellation between orientations and summation of the harmonic loss give the upper estimate. Combine with the full-sequence lower bound. |
| Challenge, Solution | A readable reference and a separate proof with the same definitions. Rate uniqueness, the quadratic error and the three count formulations are compared together. |

The earlier [A000170 snapshot](https://github.com/gabrielareto/green97/tree/f184acb85421e8db7a46a22ee437de60dd50412b/LTS) informed the compatibility fixes for matrix entries, transpose and ordered products. This snapshot adds an explicit import for continuity of x log x, updates the finite sum continuity lemma and exposes the diagonal mass identity used in the fitted data. The build may issue deprecation and style warnings. No upstream review is implied for these adaptations.

## Verification boundary

The research program is directed by Gabriel Arellano. OpenAI systems developed the mathematical argument, implemented the new proofs, ported the modules and checked the formal targets. Related work includes the [deletion argument](https://hexagonmath.org/2612.11312v1) and [doubling criterion](https://hexagonmath.org/2612.11386v1). Their conditional statements do not stand in for the unconditional conclusions here. The proofs use the ordinary count throughout.

An independent AI reader inspected the standalone declarations without access to the solution. The study also compared row-permutation and direct subset counts on orders 0 through 6. The checks distinguish reflection symmetry of an optimizing profile from identifying solutions under symmetry. A perturbation of the quantifier order would require a single exponent independent of n, which is not the claimed result. We do not claim independent human mathematical verification, a solution of the relative-asymptotic problem or exhaustive priority review.
