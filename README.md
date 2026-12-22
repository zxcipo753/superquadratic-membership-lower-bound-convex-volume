# Superquadratic Membership Query Lower Bounds for Convex Body Volume Estimation

**Qian Peng** · [0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485) · Corresponding author · [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)  
**Peiwei Wu** · [0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)

Preprint dated December 23, 2026 · Package version 1.1.0

[Read the manuscript](main.pdf) · [LaTeX source](main.tex) · [Verification script](verify.py) · [Citation](CITATION.cff) · [Preprint metadata](.zenodo.json) · [License](LICENSE)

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

## Reproduce the verification suite

From the directory containing these files, run

```sh
python3 -I -B -W error verify.py
```

The script requires only Python 3.9+ and the Python standard library (`math`, `random`), reads no external files, and uses no network services. It performs selected numerical checks (falsification tests supplementing the asymptotic proofs, not a formal certification), completes in under one second, and ends with `ALL SELECTED NUMERICAL CHECKS PASSED (8/8 suites).` and exit status `0`.

| Suite | Manuscript reference | What the script checks |
| --- | --- | --- |
| 1 | §§2–4 | Exponential decay margin $\log(202/180) < \frac{1}{2}\log(4/3)$, 255-run median amplification and Markov capping bounds, 320 PSD trace-clipping trials $\operatorname{tr}(AB) \ge n - \operatorname{tr}(I-A)_+ - \operatorname{tr}(I-B)_+$, and 150 four-corner identity checks. |
| 2 | Lemma 2.3, Eq. (8) | Two-block polytope volume identity $\operatorname{vol}_{n+1}(K) = \frac{2}{n+1}\operatorname{vol}_n(B_h)$ across 18 random polytopes in $n=1,2$ via vertex-breakpoint integration (max rel err $< 10^{-14}$). |
| 3 | Lemmas 3.1–3.2 | Spherical ellipsoid integral across every integer dimension $n = 1,\ldots,200$ (1,000 $(n,\|w\|)$ pairs, 120-pt Gauss–Legendre quadrature, max log err $< 10^{-12}$) and the positive mixed-derivative 2D integral identity (max rel err $< 10^{-14}$). |
| 4 | Lemmas 4.1–4.3 | Adaptive 2-query decision tree via 72-point Gauss–Hermite numerical quadrature (129 active leaves, algebraic Gaussian regression residual $< 10^{-14}$, cross-term cancellation $< 10^{-15}$, energy/deficit/trace bounds) plus 2D adaptive Monte Carlo ($60{,}000$ samples). |
| 5 | Lemma 5.1, Eq. (28) | Shifted-ellipsoid mean and covariance formulas via 120-pt Gauss–Legendre quadrature across $n \in \{2,3,5,10,50\}$ (max err $< 10^{-15}$) and numerical constant checks for Tasks 1 and 2. |
| 6 | Lemmas 6.1, 6.3, 6.4, Eqs. (29), (37) | Degree-4..6 sum-of-squares positivity, clipped-mean monotonicity $\bar{v}'(c) \le 0$, orthogonal Rademacher sign test (41 sampled thresholds), and full-chord sixth-moment drift on $[-1,1]^n$ ($n=200, 600$, 21 sampled positions per chord). |
| 7 | Lemma 6.6(1), Eq. (40) | Two-marginal KL chain-rule identity and convexity/finiteness chain across 600 dense and 150 sparse/diagonal finite distributions (max identity err $< 10^{-14}$). |
| 8 | Lemma 6.6(2), Eq. (41) | One-sided bounded antisymmetric Hellinger–KL inequality (finite KL, including $f=0$ cells) across 1,650 discrete trials ($m=3,6,12$) and 40 discretized $[-1,1]^n$ heat-bath chords. |

## Build the manuscript

```sh
tectonic -X compile main.tex
```

The bibliography is embedded directly in `main.tex`, requiring no external `.bib` file or auxiliary script.
