# C2 · Selected Lean proofs

Supplement to [*A doubling test for Cloitre's strong queens conjecture*, Hexagon 2612.11386v1](https://hexagonmath.org/2612.11386v1), published 29 December 2026. See the [companion guide](../README.md) for reproduction, attribution and [licence](../README.md#source-and-licence).

Read the definitions and hypotheses of [C2.composite](Cloitre.lean), [C2.localDrift](Centered.lean) and [the scope map](formalization.yaml) first. These are conditional statements. C2 is not a formal proof about the actual number of placements.

## Build and verification

In this directory with Lean 4.37.1 and Std on PATH, run `lake build` then `lake env lean Audit.lean`. The latter prints definitions, types and axioms. The version and project contain no Mathlib dependency.

With Python 3 and the bundled checkers also on PATH, run `bash audit.sh` from a fresh checkout of this GitHub directory. Read local source before executing. The script runs the build and audit, exports the theorems named in [roots.txt](roots.txt), checks that every root appears in the export and that its global axiom set is exactly propext, Classical.choice and Quot.sound, then invokes six checkers. [verification.log](verification.log) records the clean test. The totals include dependencies and differ by checker. There are 26 selected roots. The remaining project declarations are compiled, without a claim that every one was separately exported.

The separate sandboxed Lake checks could not start here. The project command hit a read-only mount. The export command failed at sandbox network namespace setup. Direct replay of locally generated terms succeeded in Lean's default kernel, leanchecker-paranoid, lean4lean, Nanoda, con-leche and con-ron. This does not certify the translation of the mathematics. No statement comparator, authenticated third-party review or end-to-end target checker was run.

## What fits together

| Manuscript | File and scope |
|---|---|
| pp. 1–2 | [Dyadic.lean](Dyadic.lean) checks a sublinear upper error against a positive lower bound and a small duplication cost. The identity on lists has endpoints 1. Board optimisation and the lift are outside Lean. |
| p. 3 | [Geometry.lean](Geometry.lean) proves the 2/5 lower bound on the scalar sum for both parities. The matrix projection onto that sum is on paper. |
| pp. 6–8 | [Deletion.lean](Deletion.lean) treats contacts of distinct integer cells and the self-hit correction. [Contraction.lean](Contraction.lean) sums the linear trace from symmetric incidence and a diagonal identity. [Proxy.lean](Proxy.lean) bounds the three errors given mass, increment and Taylor bounds. [Trace.lean](Trace.lean) controls the two quadratic trace terms given entrywise majorants. |
| pp. 6–7 | [Centered.lean](Centered.lean) obtains unit response from the axis equations, exact mean zero and the drift bound given the three expansions with bounded residuals. The correspondence between separate finite lemmas and the analytic expansions is supplied in the manuscript. |
| pp. 1, 3–4, 11 | [Bridge.lean](Bridge.lean) treats the positive-base equivalent and two prior local tests. [Cloitre.lean](Cloitre.lean) checks the predicate on Fin n and combines the scalar gain and contradiction. The parameters Q, fac, T, f are field-valued sequences. T and f stand for the two factorial-normalised logarithms, not raw counts. The argument uses a conservative eventual log gap of 1/60. Real logarithm facts, positivity, projection, counting and duplication estimates are supplied as assumptions. |

No source file imports a conjecture with an unfinished proof. The proof for the actual queen count still requires the analytic estimates, probability bounds and external permanent theorem stated in the manuscript.

## Contributions

Arellano selected the slope-free target and requested the verification. ChatGPT and Codex designed and implemented the formal proofs. [Sums.lean](Sums.lean) adapts the finite sums of [G2.2](https://github.com/gabrielareto/green97/blob/550222b4e4631b6bd0cc32cd0b8ab5b5f0067569/g2.2/formal/G2/Base.lean). The finite difference tests are due to [Zihanbubu with Codex](https://github.com/lefttosolve2/open-math-agents/pull/355059). See pp. 11–12 of C2 for the technical attribution and the limits of verification.
