# Superquadratic Membership Query Lower Bounds for Convex Body Volume Estimation

[![Lean 4 — 4/4 Checks + --fresh (nanoda_bin)](https://img.shields.io/badge/Lean%204-4%2F4%20Checks%20%2B%20--fresh%20%28nanoda__bin%29-2ea44f.svg)](lean/)

**Qian Peng** · [0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485) · Corresponding author · [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)  
**Peiwei Wu** · [0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)

Preprint dated December 23, 2026 · Package version 1.2.0 · [Concept DOI 10.5281/zenodo.25539609](https://doi.org/10.5281/zenodo.25539609)

[Read the manuscript](main.pdf) · [LaTeX source](main.tex) · [Lean 4 companion](lean/) · [Verification summary](lean/VERIFICATION_SUMMARY.md) · [4K replay report](lean/4k_replay_report.txt) · [Numerical checks](verify.py) · [Citation](CITATION.cff) · [Preprint metadata](.zenodo.json) · [License](LICENSE)

## Main results

1. **Superquadratic membership-query lower bound for volume estimation (Theorem 1).**  
   Fix any $L > 0$. For all sufficiently large dimensions $D \ge D_0(L)$ and every relative error parameter $D^{-L} \le \varepsilon \le 1/2$, any randomized algorithm that estimates $\operatorname{vol}_D(K)$ to relative error $\varepsilon$ with probability at least $2/3$ requires worst-case expected membership-query complexity at least
   $$
   \Omega\!\left(\frac{D^{5/2}}{\varepsilon \log^2(D/\varepsilon)}\right),
   $$
   with an absolute implicit constant independent of $L$. The hard instances are polynomial-facet polytopes sandwiched between $(4\sqrt{D-1})^{-1}B_2^D$ and $2 B_2^D$; rescaling the inner ball to $B_2^D$ gives outer radius $8\sqrt{D-1} = O(\sqrt{D})$ and hence already well-rounded instances ($\mathbb{E}\|X\|_2^2 = O(D)$). For fixed $\varepsilon$, this rules out $\widetilde{O}(D^2)$ general volume estimation and matches the quantum upper bound $\widetilde{O}(D^{5/2})$ of Zhang; at $\varepsilon \asymp D^{-1/2}$, the bound reaches $\widetilde{\Omega}(D^3)$.

2. **Cubic lower bounds for centering and uncentered second moments (Theorem 2).**  
   Using a single Gaussian polar block, exact shifted-ellipsoid mixture moments, and the same algebraic Gaussian regression identity, we give a self-contained proof of the $\Omega(n^3/\log^2 n)$ membership-query lower bound for isotropic rounding with centering (Liu, Peng, Stepin, and Tang) and extend it to multiplicative approximation $\frac{1}{2} S_K \preceq \widehat{S} \preceq 2 S_K$ of the uncentered second-moment matrix $S_K = \mathbb{E}[XX^\top]$.

3. **Cubic path-overlap obstruction for annealed hit-and-run on the cube (Theorem 3 & Corollary 1).**  
   For single-trajectory Gaussian annealed importance sampling on $[-1,1]^n$ using exact heat-bath hit-and-run with cold precision $\kappa \ge 8$ and an arbitrary deterministic (not necessarily monotone) schedule $\beta_1,\ldots,\beta_T \ge 0$, the path overlap $\alpha = \mathbb{E}_P[\min(1, dQ/dP)]$ satisfies
   $$
   \alpha \le n^{-A} + (T+2)\exp\!\left(-\frac{c_A\, n^2}{\ell(n + T\ell^6/n)}\right) \qquad (\ell = \log n,\; 1 \le T \le n^3).
   $$
   In particular, achieving constant probability of a half-expectation importance weight requires $\Omega(n^3/\log^8 n)$ steps, and for $T \le n^{3-\delta}$ the overlap decays faster than every inverse polynomial in $n$, defeating even polynomially many arbitrarily coupled trajectories.

## Partial Lean 4 formalization (`SuperquadVolLB`)

`SuperquadVolLB` verifies 22 precisely stated propositions in Lean 4.35.0. The companion covers selected parts of the paper. The two query bounds are conditional recovery theorems for finite randomized membership trees. The Gaussian oracle lower bounds and finite query truncation are proved internally. The geometric concentration, uniform-body moment estimates and conversion from the original algorithms are outside the formal proof. The AIS results include a deterministic drift estimate under explicit error bounds, sign moments, a finite two-marginal KL identity, the measurable antisymmetric inequality, a scalar implication for overlap and general probability inequalities for weights. The AIS path and asymptotic arguments remain in the paper. The executable rational routines and the numerical experiments have distinct scopes.

See [`lean/VERIFICATION_SUMMARY.md`](lean/VERIFICATION_SUMMARY.md) for the complete target-by-target scope boundary between what is proved internally in Lean 4 (`S01`–`S22`) and the analytic bridges proved in `main.tex`.

### Verification metrics & replay record

- **Toolchain & source**: Lean `4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) + pinned Mathlib (`56a005855ea17e0b0958f73ec801ae140b0a1679`), `13` `.lean` modules, `10,384` lines, `0 sorry`, `0 admit`, `0` custom axioms, `0 native_decide`, `0 partial`, `0 opaque`, `0` linter suppressions.
- **Exported targets (`45` total in `SuperquadVolLB.MainTheorem`)**: `22` closed propositions in `SuperquadVolLB.SpecGate` (behind a pure-specification import firewall checked both syntactically and by elaboration), `22` definitional `rfl` proposition readbacks matching `SpecGate.lean` after indentation normalization, and the ordered conjunction `verified_bundle`. All `45` targets depend strictly on `{propext, Classical.choice, Quot.sound}`.
- **Computable rational (`ℚ`) routines**: All `14` registered routines in `SuperquadVolLB.SpecDefs` pass `env.contains`, `Lean.isNoncomputable == false`, and `8` exact-line `#eval` assertions, together with universal soundness and a rational-to-real membership bridge in `SuperquadVolLB.ExecutableProofs`.
- **Four verification checks + fresh replay** (spanning two implementation lineages — the Lean 4 kernel family and the independent Rust typechecker `nanoda_bin`):

| Check | Command / Tool | Result |
| --- | --- | --- |
| K1 | `lake --wfail build SuperquadVolLB` | Exit 0 (`0` errors, `0` warnings, `3,281` jobs) |
| K2 | `leanchecker --from-export` | `Lean default kernel accepts the solution` |
| K3 | `leanchecker-paranoid --from-export` | `Lean default kernel accepts the solution` |
| Fresh | `lake env leanchecker --fresh SuperquadVolLB.MainTheorem` | Exit 0 |
| K4 | Independent Rust `nanoda_bin` (stock binary, `unpermitted_axiom_hard_error: true`) | `Checked 55504 declarations with no errors` (`53,427` exported top-level records before inductive expansion) |

### Integrity checksums (SHA-256)

| Artifact | SHA-256 |
| --- | --- |
| Locked Lean 4 source (`16` ordered files, `source_sha256`) | `8f1bc6b9bfd4596173cd00aac1803b95abf4fb218ae76fa9a4d7ae9c613f8506` |
| Audit harness (`lean/check_lean.py`) | `1a903ed3ba66fa50db4d7b4c229b13d3d74709d6b622dbfc55b1a30257d0323d` |
| Raw `leanexport` NDJSON (`400,568,291` B, `7,459,733` lines) | `020d6b9e23485be5fa3786c873b025da8ae30f74fb83ae1f1e1d1370f222bda0` |
| `SuperquadVolLB_4K_verified.tar.gz` (`144 KiB`, GitHub Release & Zenodo) | `43f770c3377eeafd7573567694240427f2a41eb5691ef7ed2605fd9b45d2152d` |
| `superquad_vol_lb_export.ndjson.gz` (`63 MiB`, GitHub Release only) | `6dd8dc6ac07339891fe6468b338f2b9d395e274064de416993cdf6f5df05f563` |

To run the local static hygiene and readback check (or the full replay on a Linux host with Lean 4.35.0, `leanexport`, `leanchecker`, and `nanoda_bin`):

```sh
cd lean && python3 check_lean.py --static-only
cd lean && python3 check_lean.py --fresh --threads 8
```

## Reproduce the numerical verification suite

From the directory containing these files, run

```sh
python3 -I -B -W error verify.py
```

The script requires only Python 3.9+ and the Python standard library (`math`, `random`), reads no external files, and uses no network services. It performs selected numerical checks (falsification tests on chosen instances supplementing the analytic proofs, with no logical role in the Lean 4 companion), completes in under one second, and ends with `ALL SELECTED NUMERICAL CHECKS PASSED (8/8 suites).` and exit status `0`.

| Suite | Manuscript reference | What the script checks |
| --- | --- | --- |
| 1 | §§2–4 | Exponential decay margin $\log(202/180) < \frac{1}{2}\log(4/3)$, scalar margins for 255-run amplification and capping, 320 PSD trace-clipping trials $\operatorname{tr}(AB) \ge n - \operatorname{tr}(I-A)_+ - \operatorname{tr}(I-B)_+$, and 150 four-corner identity checks. |
| 2 | Lemma 2.3, Eq. (8) | Two-block polytope volume identity $\operatorname{vol}_{n+1}(K) = \frac{2}{n+1}\operatorname{vol}_n(B_h)$ across 18 random polytopes in $n=1,2$ via vertex-breakpoint integration (observed max rel err $< 10^{-14}$). |
| 3 | Lemmas 3.1–3.2 | Spherical ellipsoid integral across every integer dimension $n = 1,\ldots,200$ (1,000 $(n,\|w\|)$ pairs, 120-pt Gauss–Legendre quadrature, observed max log err $< 10^{-12}$) and the positive mixed-derivative 2D integral identity (observed max rel err $< 10^{-14}$). |
| 4 | Lemmas 4.1–4.3 | Adaptive 2-query decision tree via 72-point Gauss–Hermite numerical quadrature (129 active leaves, observed Gaussian regression residual $< 10^{-14}$, cross-term cancellation $< 10^{-15}$, energy/deficit/trace bounds) plus 2D adaptive Monte Carlo ($60{,}000$ samples). |
| 5 | Lemma 5.1, Eq. (28) | Shifted-ellipsoid mean and covariance formulas via 120-pt Gauss–Legendre quadrature across $n \in \{2,3,5,10,50\}$ (observed max err $< 10^{-15}$) and numerical constant checks for Tasks 1 and 2. |
| 6 | Lemmas 6.1, 6.3, 6.4, Eqs. (29), (37) | Degree-4..6 sum-of-squares positivity, clipped-mean monotonicity $\bar{v}'(c) \le 0$, orthogonal Rademacher sign test (41 sampled thresholds), and full-chord sixth-moment drift on $[-1,1]^n$ ($n=200, 600$, 21 sampled positions per chord). |
| 7 | Lemma 6.6(1), Eq. (40) | Two-marginal KL chain-rule identity and convexity/finiteness chain across 600 dense and 150 sparse/diagonal finite distributions (observed max identity err $< 10^{-14}$). |
| 8 | Lemma 6.6(2), Eq. (41) | One-sided bounded antisymmetric Hellinger–KL inequality (finite KL, including $f=0$ cells) across 1,650 discrete trials ($m=3,6,12$) and 40 discretized $[-1,1]^n$ heat-bath chords. |

## Build the manuscript

```sh
tectonic -X compile main.tex
```

The bibliography is embedded directly in `main.tex`, requiring no external `.bib` file or auxiliary script.
