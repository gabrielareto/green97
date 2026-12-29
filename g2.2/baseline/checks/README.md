# Green 97 G2.0 · Reproducing the finite checks

From this directory, choose a command. Each run uses a temporary working directory and leaves the recorded outputs intact.

```sh
python3 run.py --quick
python3 run.py
python3 run.py --out ../fresh-results
```

The quick run covers `parity`, `twins`, `private_series` and `limits`. The other commands run all 12 programs. The last saves the new outputs in a directory that must not already exist. Each program has a matching `.txt` record except `wrap.cpp`, which produces `wrap.csv`. A full run compiles both C++ programs and feeds the new counts to `predict.py`. Either mode stops on a failed assertion or output mismatch.

The recorded run used Linux, Python 3.12.16, NumPy 2.3.5, SciPy 1.17.0, SymPy 1.14.0 and GNU g++ 14.2.0 with `-std=c++17 -O3 -Wall -Wextra`. Keep assertions enabled. The modular search uses GCC's `unsigned __int128` and population count. The runner needs no network and requests one BLAS thread. The full run includes dense matrices of order 3,672. On the test machine the quick run took about 7 seconds and the full run about 109 seconds.

## What the outputs check

Indices start at zero. Counts include all symmetries. Here $Q$ is the exact count, $F$ the predictor and $Z$ the sum of child predictors divided by $mF$.

| Program | Scope and arithmetic |
| --- | --- |
| `parity.py` | Exact subset counts for even orders 4–16. Direct permutation checks through 8. The incidence determinant and ratios use double precision. For every balanced sign vector of even length 4–12 (1,272 vectors including complements), the full determinant is also compared with the Fourier product at relative tolerance 1e-12. |
| `twins.cpp` | Exact counts for two colourings with equal loads at orders 4, 8, 12 and 16. The search joins complementary column sets and checks both colourings directly through 8. |
| `exact.py` | Symbolic cancellations and five rational checks of the loop derivative identity using characteristic polynomials. |
| `private_series.py` | Fixed positive $d$, all extras private. Checks Taylor coefficients in $1/m$ and five rational incidence matrices before and after a deletion. |
| `local.py` | Newton balances for 20 states and all 8,623 single deletions. Three children per state get a second starting point. The output defines both versions of $Z-1$. |
| `mixed.py` | Four deletion orbits on each of five boards with holes. Checks the minor identity by Cholesky factorisation and separately sums both contributions to $\mathrm{tr}(A^2)$. |
| `history.py` | Three boards, each with and without a forced first-row cell. Prefix sets give exact availability and marker probabilities. Logarithms in the entropy identity use double precision. |
| `entropy.py` | Five boards and all 215 nonempty solution subfamilies. The entropy identity holds by exact cancellation of coefficients of logarithms of primes. There are 190 families with a strict support inclusion at some stage. |
| `survivor.py` | Six boards, 521 solutions, 37,687 nonempty retained subsets and 425,252 conditional checks. Compares counts by direct deletion with binomial counts by owners. Also checks a growing-$d$ obstruction. |
| `wrap.cpp` | Exact modular counts on odd boards through 21. The final $r$ rows have private extras. Translation and reflection reduce the search. Direct enumeration checks the listed cases through 9. |
| `predict.py` | Rebuilds the modular incidence matrix independently. Reports the smallest eigenvalue of $M+gg^\top$, $F$ and $Q/F$. |
| `limits.py` | Rational determinants with duplicate colours, symbolic modular obstruction and 70-digit decimal calculation for $n=d^3$. This table reports $F/Q$. |

In `entropy.txt`, tuples give $(n,d,p,\mathrm{cut})$. Extra labels are $(r,(i+rj)\bmod p)$ for $1\le r\le d$, splitting size-$n$ classes at the indicated row. When $p=0$ every extra is private. Given the prefix set, each ordering has the same probability under either conditional law. The next-object law can have smaller support than the availability law.

In `mixed.py`, keep $t=(i-j)\bmod4$ equal to 0 or 1. Translations by $(2u,2u+4v)$ modulo $m$ preserve label incidences and act transitively for each pair $(i\bmod2,t)$. The columns after `balance` report maximum absolute residuals for the minor, trace, displacement and log determinant formulas, then the signed weighted determinant residual and normalizer defect, with the displayed scalings. This is a local test. The `mixed` rows in `local.txt` use a separate parity board with private labels.

## Reading a pass

The runner requires exact agreement of integer counts, fractions, symbolic output and the printed decimal table. Other floating-point fields use `math.isclose` with absolute tolerance $10^{-10}$ and relative tolerance $10^{-9}$, relaxed to $2\times10^{-5}$ for the rounded diagnostics in `local` and `mixed`. The solvers separately require balance residuals below $2\times10^{-14}$ in `local` and at most $10^{-13}$ in `mixed`. These checks cover finite instances. They do not prove a uniform error estimate or verify the external permanent theorem.


## Contributions and authorship

**What came from the earlier project.** Gabriel Arellano chose sampling with replacement and wrote the four attack tests in R. He computed unions of attacked squares and asked about the distribution conditional on a legal pair. His original scripts were exploratory. The [small-board illustration](../evidence/conditioning.py) is a new Python reconstruction by ChatGPT for G2.0. It distinguishes those early averages from the law of partial histories of full solutions. It runs separately from the twelve checks.

**What these programs test.** Arellano requested attempts to refute the deletion estimates, entropy calculation and survival bounds. ChatGPT implemented and ran the programs in this directory. The G1 tests cover scalar identities, prefix histories, local deletions and pairs of colourings. The adversarial work added checks of the private-label series, holed boards, support inclusion, owner counts and counterexamples outside the hypotheses. For G2 the AI runs assembled the replay script, compared output and added a check of the Fourier determinant over balanced row splits. A separate AI run reproduced the twelve output files byte for byte in the recorded environment.

**Limits and related work.** The coefficient calculations based on Bill Parker’s data and the earlier conditional Lean results belong to other parts of the project. Neither provides verification of this suite or of the asymptotic. The suite does not call either of them. The [technical record](https://github.com/gabrielareto/green97/blob/18cc95acd269873ef9c8845834b258024a594aeb/CONTRIBUTIONS.md) distinguishes checked artifacts from recalled decisions, and the [paper](https://github.com/gabrielareto/green97/blob/18cc95acd269873ef9c8845834b258024a594aeb/Green97_G2.pdf#page=22) states the dependency on an external permanent estimate. Arellano is the project contact. ChatGPT is the AI system used. Publication authorship is open and independent human review remains outstanding.
