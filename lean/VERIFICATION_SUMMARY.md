# Verification Summary — `SuperquadVolLB` (Lean 4.35.0)

Scoped Lean 4 formalization companion to *Superquadratic Membership Query Lower Bounds for Convex Body Volume Estimation* (`v1.1.0`, DOI `10.5281/zenodo.25541002`).

## 1. Toolchain, Pinning & Replay Record

- **Lean toolchain**: `leanprover/lean4:v4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, `autoImplicit = false`, `relaxedAutoImplicit = false`)
- **Mathlib pin**: `56a005855ea17e0b0958f73ec801ae140b0a1679` (locked in `lakefile.toml` and `lake-manifest.json`)
- **Source footprint**: 13 `.lean` modules, 10,384 lines, `0 sorry`, `0 admit`, `0` custom `axiom`, `0 native_decide`, `0 partial`, `0 opaque`, `0` linter suppressions
- **Source SHA-256** (16 locked files: `lakefile.toml`, `lean-toolchain`, `SuperquadVolLB.lean`, `lake-manifest.json`, and 12 submodules):
  `8f1bc6b9bfd4596173cd00aac1803b95abf4fb218ae76fa9a4d7ae9c613f8506`
- **Harness SHA-256 (`check_lean.py`)**:
  `1a903ed3ba66fa50db4d7b4c229b13d3d74709d6b622dbfc55b1a30257d0323d`
- **Exported targets**: 45 closed targets in `SuperquadVolLB.MainTheorem`:
  - 22 closed propositions from `SuperquadVolLB.SpecGate` (`S01`–`S22`)
  - 22 native `rfl` proposition readbacks (`*_rfl`, definitionally equal by `rfl` and textually identical to `SpecGate.lean` after indentation/whitespace normalization)
  - 1 master right-associated conjunction `SuperquadVolLB.MainTheorem.verified_bundle`
- **Axioms**: Every one of the 45 exported targets depends strictly on the three standard axioms `[propext, Classical.choice, Quot.sound]`.
- **Pure SpecGate Import Firewall**: `SuperquadVolLB.Defs`, `SuperquadVolLB.SpecDefs`, and `SuperquadVolLB.SpecGate` import ONLY Mathlib and each other — verified both syntactically (including indented/visibility-qualified imports) and via Lean's elaborated transitive module header (`FIREWALL_ELAB_OK`).
- **Canonical Gate Integrity**: All 22 theorem-to-SpecGate mappings and the ordered conjunction of `verified_bundle` are hard-coded in `check_lean.py` (`CANONICAL_GATES`): the 22 individual gates are checked syntactically and via Lean's `Meta.isDefEq` (`COMPUTABILITY_AND_GATES_OK`), and `verified_bundle` is checked in exact source order and by a typed Lean `example` (`exit 0` required).
- **Executable Rational (`ℚ`) Routines**: All 14 registered routines in `SuperquadVolLB.SpecDefs` are verified present (`env.contains`), computable (`Lean.isNoncomputable == false`), and pass 8 exact-line `#eval` smoke assertions covering arithmetic, tree depth, multi-violation row ordering, boundary equality, empty families, and early-termination padding, together with universal soundness and a rational-to-real membership bridge in `SuperquadVolLB.ExecutableProofs`.

### Four Verification Checks + Fresh Replay (`mode = "full-4k-replay"`, `build_ran = true`)

| Check | Command / Tool | Result |
|---|---|---|
| K1 | `lake --wfail build SuperquadVolLB` | Exit 0 (`0` errors, `0` warnings) |
| K2 | `leanchecker --from-export` | `Lean default kernel accepts the solution` |
| K3 | `leanchecker-paranoid --from-export` | `Lean default kernel accepts the solution` |
| Extra | `lake env leanchecker --fresh SuperquadVolLB.MainTheorem` | Exit 0 |
| K4 | Independent Rust `nanoda_bin` (stock binary, `unpermitted_axiom_hard_error: true`) | `Checked 55504 declarations with no errors` |

- **Shared `leanexport` NDJSON stream**: 400,568,291 bytes, 7,459,733 lines, **53,427** exported top-level records (expanding to **55,504** individual declarations in `nanoda_bin` once inductive types, constructors, and recursors are counted separately).
- **Raw NDJSON SHA-256**: `020d6b9e23485be5fa3786c873b025da8ae30f74fb83ae1f1e1d1370f222bda0`
- **Gzipped archive (`superquad_vol_lb_export.ndjson.gz`) SHA-256**: `6dd8dc6ac07339891fe6468b338f2b9d395e274064de416993cdf6f5df05f563`

*(Note: K1, K2, K3, and `--fresh` share the Lean 4 kernel lineage; K4 `nanoda_bin` is an independent Rust typechecker replaying the exact same exported stream.)*

## 2. Exact Audited Scope vs. Analytic Manuscript Boundaries

The 45 export targets comprise 22 proofs, 22 definitional readbacks, and one conjunction. The readbacks certify agreement with the Lean propositions in `SuperquadVolLB/SpecGate.lean`; correspondence to the manuscript is explicitly delimited below.

### Proved Internally in Lean 4 (`S01`–`S22`)

1. **Oracle Model & Leaf Structure (`S01`–`S02`)**: Strategy-first adaptive membership tree congruence, first-violating-row equivalence, deterministic membership-to-row compilation and depth capping (`oracleCongruenceAndCompileStmt`), and product-leaf measurability/factorization and shifted row rectangle probability (`lemCondIndepProductLeafStmt`).
2. **Gaussian & Geometric Foundations (`S03`–`S06`)**: Gaussian tails, quadratic MGF, norm tail, independent inner-product 4th moment (`lemGaussBasicStmt`); deterministic two-block and single-block geometric sandwiching inclusions and norm-event union bound (`lemPromiseGeomStmt`); exact two-block extra-coordinate Lebesgue volume identity (`lemExtraCoordVolumeStmt`); shifted-ellipsoid positive definiteness, determinant `1 - ‖w‖²`, completed-square identity, and exact Lebesgue volume (`lemEllipsoidGeometryAndVolumeStmt`).
3. **Section 3 Analytical & Inversion Components (`S07`–`S09`)**: One-variable derivative and monotonicity of `ellipsoidWeight`, general monotone tilting for antitone weights, and abstract weighted-ratio lower bound (`lemAngularDerivAndTiltingStmt`); four Lemma 3.2 ingredients — mixed-derivative double integral, binomial perturbation, log margin, and Gaussian cone tail (`lemVarianceCoreToolsStmt`); log-linearization and deterministic monotone inversion stability (`propInverseReductionStmt`).
4. **Gaussian Information-Theoretic Core (`S10`–`S13`)**: Non-commuting PSD eigenvalue clipping (`psdEigenvalueClippingStmt`), Gaussian leaf-norm inequality, finite entropy bound, and deterministic one- and two-block leaf energy bounds (`lemEnergyBoundStmt`), Cameron–Martin Gaussian regression identities, spectral deficit bound, and expected trace-product lower bound `n/2` for `λ > 0`, `N ≥ 1`, `q ≤ n / (32 λ² log(N+1))` (`lemRegressionAndTraceBoundStmt`), and Gaussian-law four-corner `1/6144` impossibility for deterministic `q`-query row-oracle algorithms and depth-`q` finite-seed randomized membership trees under `n ≥ 2`, `N ≥ 1`, `λ > 0`, `q ≤ n / (32 λ² log(N+1))` (`lemFourCornerImpossibilityStmt`).
5. **Conditional Volume-Recovery Lower Bound (`S14`, `thmVolumeAmplificationAndQueryLBStmt`)**: Scalar amplification margin `(4/(3√2))^255 < 1/65536`, finite Markov query-capping reduction, and the `Ω(D^{5/2} / (ε log²(D/ε)))` lower bound for finite-seed total membership trees **assuming** a measurable event `Evol` of mass `≥ 1 - 1/12288` on which expected cost is `≤ 255 Q` and transformed squared-norm recovery failure is `≤ 1/65536`.
6. **Section 5 Covariance Algebra, Task Reductions & Conditional Cubic Recovery (`S15`–`S17`)**: PSD and spectral upper bound for the candidate matrix `ellipsoidCov z xi` plus Section 5 scalar margins (`lemThm2EllipsoidAndConstantsStmt`); deterministic Task 1 centering reduction, Task 2 Rayleigh reduction, and PSD+mean-error spike transfer under explicit unit-vector, scale, and parameter hypotheses (`thmRoundingTaskReductionsStmt`); Gaussian-law deterministic single-block squared recovery bound `E[(w·G)²] ≤ 2 + 2 λ² q log(N+1)` for `SingleRowOracleAlg` with norm `≤ 1` at **every leaf**, and the `Ω(n³ / log² n)` lower bound for `n ≥ 400` and finite-seed total membership trees **assuming** a measurable event `Ernd` of mass `≥ 19/20` with `‖G‖ ≥ 0.9 √n`, expected cost `≤ Q`, all-seed norm `≤ 1`, and unsigned direction failure `≤ 1/3` (`thmRoundingCubicLBStmt`).
7. **Section 6 Drift, Rademacher/KL Tools & Scalar Overlap / Weight Bounds (`S18`–`S21`)**: Sixth-moment SOS identity, `orthFifthVec` properties, `0 ≤ F6 ≤ 512 n`, pointwise chord drift under four explicit per-displacement error tolerances, and unclipped positive energy-drop bound (`lemF6FullChordDriftStmt`); single-sum Rademacher 2nd/4th-moment + Paley–Zygmund (`1/12`) and single-variable monotone covariance (`lemRademacherAndClippedMonotoneStmt`); elementary Hellinger–KL bound, finite positive-reference two-marginal KL decomposition, and general measurable-space one-sided antisymmetric Hellinger–KL bound using Mathlib's `InformationTheory.klDiv` (`lemKLToolsStmt`); in `thmAISAndCorollaryStmt`, clause (1) assumes `α ≤ n^{-A} + α_F` and the combined scalar energy/entropy radical inequality (algebraically equivalent under positivity to the exponential bound on `α_F`) and derives the combined bound on `α`, while clauses (2)–(4) independently prove three general probability lemmas mirroring Corollary 1(1)–(3).
8. **Computable Rational Routines & Real Bridge (`S22`, `computableOracleAndCertsSoundStmt`)**: Universal soundness of exact rational two-block acceptance, row-oracle compilation, four-corner check, sixth-moment SOS check, rational-to-real `twoBlockPolytopeVec` bridge, and 8 core rational certificates.

### Explicit Analytic Boundaries (Proved in `main.tex`, Outside the Current Lean Formalization)

This companion is a **partial formalization** and does **not** yet prove Theorems 1, 2, 3, or the asymptotic rates of Corollary 1 end-to-end in the full model of the manuscript. Specifically, the following components remain analytic in `main.tex`:

- **General randomized policies**: Continuous private randomness and unbounded stopping times (the Lean formalization uses finite-seed probability distributions and total finite-depth decision trees).
- **Theorem 1 end-to-end reduction**: Covering-net construction of the high-probability promised-polytope event, polar spherical-integral differentiation for `log F`, bivariate Gaussian relative variance of clipped maxima (`Var(I_ξ)/F²`), independent 255-run median amplification from a 2/3-correct relative-volume estimator, and constructing `Evol` uniformly for every `L > 0` and large `D ≥ D_0(L)`.
- **Theorem 2 end-to-end reduction**: Identifying `ellipsoidCov` with the uniform-body covariance of a scaled shifted ellipsoid, polar tensor concentration for orders 0, 1, 2 of the random polytope, measurable top-eigenvector policy extraction, and constructing `Ernd` from Task 1 or Task 2 algorithms.
- **Theorem 3 & Corollary 1 end-to-end pathwise/asymptotic proof**: Two-sum Rademacher anti-concentration (Lemma 6.1), random-direction concentration on the sphere, heat-bath chord-bias sign freezing (Lemma 6.3), stopped-drop martingale/exponential tail bounds (Prop. 6.5), continuous path-measure construction and disintegration/KL chain rule for annealed hit-and-run trajectories, and the asymptotic step-count / superpolynomial decay rates of Corollary 1.
