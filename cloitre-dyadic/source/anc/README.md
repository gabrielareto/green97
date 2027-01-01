# Formal companion to the dyadic obstruction

Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. This public supplement extends the conditional results in [Hexagon 2612.11386v1](https://hexagonmath.org/2612.11386v1). The [two Lean builds](https://github.com/gabrielareto/green97/actions/runs/53165186666) and [signed report](https://github.com/gabrielareto/green97/attestations/89826582) cover [revision f45883c](https://github.com/gabrielareto/green97/tree/f45883c113a1abecbba64a5703fd7b1fc2a1a380/cloitre-dyadic). This documentation update leaves the checked Lean files unchanged.

**Sources.** The files [Proof.lean](https://github.com/lefttosolve2/open-math-agents/blob/20028a06d74a1aae2a1affd534ae93f51b28ac26/proofs/oeis-a000170.lean) and [OMAStatements/S_oeis_a000170.lean](https://github.com/lefttosolve2/open-math-agents/blob/20028a06d74a1aae2a1affd534ae93f51b28ac26/statements/oeis-a000170.lean) are renamed copies at the merge revision. The statement by Dugongue with Claude Code uses one intentional placeholder. The negative proof uses only its type via type_of% and the definition of the count. Test the transitive axioms of the negative proof, never the truth of that placeholder. The upstream Apache-2.0 LICENSE and NOTICE apply to the upstream Lean files. The project's new files are proposed for release under the same license, subject to confirmation of rights. The prose is a separate work.

**Claims.** Referencia defines the count by injectivity of two signed projections and expresses convergence by explicit tolerances. Puente transports this count to the upstream subtype and proves the refutation. Dos covers orders congruent to two modulo six starting at eight. DyadicBound retains the dyadic witness and proves a bound for every limiting positive prefactor. Endpoints ascribes the three results to explicit final types. Inspect lists dependencies within the proof module and prints types and axioms. The finite code and conditional estimates in the 2026 Std companion do not enter these proofs.

**Reproduction.** In an empty checkout with the pinned toolchain and network access to public dependencies, use the commands below. The first dependency retrieval may take several gigabytes. The build is independent of Palomar. Run without repository credentials in a disposable workspace.

```sh
lake exe cache get
lake build DyadicBound
lake env lean Endpoints.lean
lake env lean Inspect.lean
lake env leanchecker --verbose Proof Dos Referencia Puente DyadicBound
```

The [reproduction script](https://github.com/gabrielareto/green97/blob/f45883c113a1abecbba64a5703fd7b1fc2a1a380/cloitre-dyadic/replay.py) also accepts a populated Lean search path and checks the negative control. A fresh manifest or different library invalidates the run. Only propext, Classical.choice and Quot.sound are allowed. The paper's proof guide uses named estimates from the development. The guide does not reconstruct the detailed matrix or entropy arguments.
