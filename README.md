# A logarithmic remainder and a finite approximation for ordinary n-queens

[Reference statements](AB/Challenge.lean) · [Proof endpoints](AB/Solution.lean) · [Compared declarations](AB/comparator.json) · [Sources](AB/SOURCES.md) · [Metadata](AB/formalization.yaml)

This branch of Green 97 is a self-contained verification snapshot for two results with a shared rate. Let $Q_n$ count all nonattacking permutations on the ordinary board. Distinct symmetric images are counted separately. Let $\alpha$ be determined by $Q_n^{1/n}/n\to e^{-\alpha}$. Existence and uniqueness are proved.

**B.** For all sufficiently large $n$,

$$\frac12\log n\le\log Q_n-n(\log n-\alpha)\le K\log n,\qquad K=312+2e^{532}+e^{456}.$$

This sharpens the remainder $o(n)$ in the logarithmic form of [Simkin's Theorem 1.1](https://arxiv.org/pdf/2107.13460v3). It excludes superpolynomial corrections and bounded corrections. The exponent in the polynomial factor may depend on $n$. An asymptotic equivalent for $Q_n$ is still open here.

**A.** Take a positive doubly stochastic matrix invariant under reversal of the columns, with each diagonal load strictly below one. Set $s_k=1-\sum_{i+j=k}p_{ij}$ for zero-based indices. The minimum $A_n$ of

$$3+\frac{1}{n}\left(\sum_{ij}p_{ij}\log(np_{ij})+2\sum_{k=0}^{2n-1}s_k\log s_k\right)$$

is attained for every $n\ge1224$ and satisfies $0\le A_n-\alpha\le 2e^{760}/(3n^2)$. Reflection accounts for both diagonal directions. The last label is empty. The analytic constants are large. This is a rate-of-convergence result with no high-precision numerical claim.

## What to verify

All names below have prefix `SimkinAB.`. The public specification uses the absolute-distance count. `Green97.counts` proves equivalence to the two injectivity conditions. Neither a real value for the rate nor an asymptotic estimate is assumed in the joint result.

| Declaration | Scope | Proof dependencies |
|---|---|---|
| `rate_unique` | Exactly one real rate for the full sequence | `Border.simkin_rate` and `Border.rate_unique` |
| `approximation` | A, with a matrix witness and global comparison on the strict domain | `Border.Approx.witness` and `Border.Approx.improved` |
| `polynomial` | B, eventually an exponent between one half and K at each size | `Timed.main` |
| `bounds` | For any rate and each ε > 0, the factor multiplying $(ne^{-\alpha})^n$ is eventually at least $\sqrt{4\pi n}\exp(-3/10-\varepsilon)$ and at most $n^K$ | `Timed.improved` |
| `logarithmic` | For any rate, eventual positivity and the two signed logarithmic inequalities | `Timed.two_sided` |

The root limit makes the last two statements nonvacuous. The threshold 1224 applies to A. The lower bound in B permits a threshold depending on ε. The comparison does not certify a fixed power, a limiting prefactor, a numerical approximation to the rate or an effective threshold for B.

## Reproduction

Use elan on Linux and the committed manifest. The comparison requires the sandbox and supporting tools of the pinned Lean release.

```sh
cd AB
lake exe cache get
lake build
lake comparator --config comparator.json
```

See [the workflow](.github/workflows/palomar.yml) for the full hosted mechanical preflight and the separate job that signs a passing report. A run only covers the commit it names. Check the report for the five targets, approved axioms, kernel outcomes and warnings. The five intentional specification holes are confined to `Challenge.lean`. The solution does not import it. GitHub provenance attests to the execution. It does not imply registration, human proof review, acceptance of the papers or priority.

## Contributions, AI use and verification

Gabriel Arellano directed the research, chose an explicit improvement of the ordinary-board asymptotic as the goal, separated rate approximation from the size of the remainder, and called for formalization and independent checks. OpenAI systems developed the new arguments, implemented them and ran the audits. The proof draws on previously contributed code for Green 97 and A000170. The [module map](AB/SOURCES.md) distinguishes those sources, adaptations and this development. Separate AI readers reconstructed the count, inequalities and domains from the declarations. There is no claim of human mathematical verification. The local development used Lean 4.33.1 before porting to 4.37.1. The repository snapshot is licensed under Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
