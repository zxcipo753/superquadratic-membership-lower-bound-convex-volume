module

public import SuperquadVolLB.Defs
public import SuperquadVolLB.SpecDefs
public import SuperquadVolLB.SpecGate
public import SuperquadVolLB.OracleModel
public import SuperquadVolLB.GaussianAndGeometry
public import SuperquadVolLB.PSDAndEnergy
public import SuperquadVolLB.RegressionAndFourCorner

@[expose] public section

/-!
# SuperquadVolLB.RoundingCubicLB

Section 5 components of `M2_21 v1.1.0`:
- **Lemma 5.1 covariance algebra & constants (`lemThm2EllipsoidAndConstantsStmt`)**: Positive
  semidefiniteness and spectral norm upper bound `z² / ((n + 2)(z² - ‖ξ‖²)²)` of the
  proposed matrix `ellipsoidCov z xi`, plus Section 5 numerical margins (identifying
  `ellipsoidCov` with the uniform-body covariance and random-polytope tensor concentration
  remain analytic in `main.tex`).
- **Task 1 & Task 2 deterministic reductions (`thmRoundingTaskReductionsStmt`)**:
  - Task 1 (isotropic rounding with centering): for `σ₀ > 0`, unit `v`, `3.5 ≤ c ≤ 5.2`,
    `0 ≤ δ ≤ 1/20`, invertible `A`, `(1/2) I ⪯ A Σ_K Aᵀ`, `Σ_K ⪯ 3 σ₀² I`,
    `‖A(μ - z)‖ ≤ 1/2`, `‖μ + c σ₀ v‖ ≤ δ σ₀` ⇒ `w = -z / ‖z‖` satisfies `w ⬝ᵥ v ≥ 1/5`.
  - Task 2 (uncentered second-moment approximation): for `σ₀ > 0`, unit `v, w`,
    `0 ≤ δ ≤ 1/20`, `(1/2) S ⪯ Ŝ ⪯ 2 S`, `S ⪯ σ₀² (1.3 I + 27 v vᵀ)`,
    `vᵀ S v ≥ (3.5 - δ)² σ₀²`, `vᵀ Ŝ v ≤ wᵀ Ŝ w` ⇒ `|w ⬝ᵥ v| ≥ 1/5`.
  - Spike transfer from mean error and PSD lower bound: for `σ₀ > 0`, unit `v`, `3.5 ≤ c`,
    `δ ≤ 1/20`, `μ μᵀ ⪯ S`, and `‖μ + c σ₀ v‖ ≤ δ σ₀` ⇒ `vᵀ S v ≥ (3.5 - δ)² σ₀²`.
- **Single-block recovery & conditional cubic bound (`thmRoundingCubicLBStmt`)**:
  - Deterministic single-block squared recovery bound: for any `q`-query `SingleRowOracleAlg`
    whose output satisfies `‖w(ℓ)‖ ≤ 1` at **every leaf `ℓ`**,
    `E[(w(T) ⬝ᵥ G)²] ≤ 2 + 2 λ² q log(N + 1)` via the exact algebraic Gaussian regression
    identity (`singleBlock_stein_identities`, `singleBlock_rowSum_cond_proj`) and single-block
    energy bound (`lem_energy_single_block`).
  - Conditional cubic direction-recovery bound for finite-seed total membership trees given
    `Ernd`: `thm2UniversalConst * (n³ / (log n)²) ≤ Q` for `n ≥ 400`, assuming a measurable
    event `Ernd` of mass `≥ 19/20` on which `‖G‖ ≥ 0.9 √n`, expected cost `≤ Q`, all-seed
    output norm `≤ 1`, and unsigned direction failure `≤ 1/3` (uniform-body moment
    concentration and measurable policy conversion from Task 1/2 remain analytic in `main.tex`).
-/

namespace SuperquadVolLB

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory SuperquadVolLB.SpecDefs SuperquadVolLB.SpecGate

/-! ### Part A: Lemma 5.1 Shifted-Ellipsoid Covariance & Section 5 Numerical Margins -/

lemma loewnerLE_quad {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : LoewnerLE A B) (x : Fin n → ℝ) :
    dotProduct x (A.mulVec x) ≤ dotProduct x (B.mulVec x) := by
  have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 x
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h0
  linarith

/-- Master Lemma 5.1 ellipsoid covariance bound and Section 5 constants
(`lemThm2EllipsoidAndConstantsStmt`). -/
theorem lem_thm2_ellipsoid_and_constants : lemThm2EllipsoidAndConstantsStmt := by
  refine ⟨?_, ?_⟩
  · intro n z xi hlt
    have hd_pos : 0 < z ^ 2 - sqNorm xi := by linarith
    have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hc_pos : 0 < (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * (z ^ 2 - sqNorm xi)) := by positivity
    have hquad : ∀ v : Fin n → ℝ,
        dotProduct v ((ellipsoidCov z xi).mulVec v) =
          (1 / (((n + 2 : ℕ) : ℝ) * (z ^ 2 - sqNorm xi))) *
            (sqNorm v + (1 / (z ^ 2 - sqNorm xi)) * (dotProduct xi v) ^ 2) := by
      intro v
      unfold ellipsoidCov
      simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        dotProduct_smul, dotProduct_add, smul_eq_mul]
      have hvv : dotProduct v v = sqNorm v := Finset.sum_congr rfl fun _ _ => by ring
      have hout : dotProduct v ((outerProd xi xi).mulVec v) = (dotProduct xi v) ^ 2 := by
        simp only [outerProd, Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hvv, hout]
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext i j
        simp only [Matrix.conjTranspose_apply, star_trivial, ellipsoidCov, Matrix.smul_apply,
          Matrix.add_apply, Matrix.one_apply, outerProd, smul_eq_mul, eq_comm, mul_comm]
      · simp only [star_trivial, hquad]
        have hv : 0 ≤ sqNorm v := sqNorm_nonneg v
        positivity
    · intro v
      rw [hquad v]
      have hcs : (dotProduct xi v) ^ 2 ≤ sqNorm xi * sqNorm v := by
        unfold dotProduct sqNorm
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ xi v
      have hstep : sqNorm v + (1 / (z ^ 2 - sqNorm xi)) * (dotProduct xi v) ^ 2 ≤
          (z ^ 2 / (z ^ 2 - sqNorm xi)) * sqNorm v := by
        have h1 : (1 / (z ^ 2 - sqNorm xi)) * (dotProduct xi v) ^ 2 ≤
            (1 / (z ^ 2 - sqNorm xi)) * (sqNorm xi * sqNorm v) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
        have hrew : sqNorm v + (1 / (z ^ 2 - sqNorm xi)) * (sqNorm xi * sqNorm v) =
            (z ^ 2 / (z ^ 2 - sqNorm xi)) * sqNorm v := by
          field_simp [ne_of_gt hd_pos]; ring
        linarith
      calc (1 / (((n + 2 : ℕ) : ℝ) * (z ^ 2 - sqNorm xi))) *
            (sqNorm v + (1 / (z ^ 2 - sqNorm xi)) * (dotProduct xi v) ^ 2)
          ≤ (1 / (((n + 2 : ℕ) : ℝ) * (z ^ 2 - sqNorm xi))) *
              ((z ^ 2 / (z ^ 2 - sqNorm xi)) * sqNorm v) :=
            mul_le_mul_of_nonneg_left hstep (le_of_lt hc_pos)
        _ = (z ^ 2 / (((n + 2 : ℕ) : ℝ) * (z ^ 2 - sqNorm xi) ^ 2)) * sqNorm v := by
            field_simp [ne_of_gt hd_pos, ne_of_gt hn2_pos]
  · refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
    have hsq : Real.sqrt (3 / 2 : ℝ) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt (3 / 2 : ℝ) := Real.sqrt_nonneg _
    have hlt : Real.sqrt (3 / 2 : ℝ) < 5 / 4 := by nlinarith
    have hden : 0 < (35 / 10 : ℝ) + Real.sqrt (3 / 2 : ℝ) := by linarith
    rw [lt_div_iff₀ hden]
    linarith

/-! ### Part B: Deterministic Task 1 & Task 2 Reductions to Unit-Vector Recovery -/

/-- Master Task 1 & Task 2 reductions (`thmRoundingTaskReductionsStmt`). -/
theorem thm_rounding_task_reductions : thmRoundingTaskReductionsStmt := by
  refine ⟨?_, ?_, ?_⟩
  · -- Task 1: Isotropic rounding with centering ⇒ `w = -z / ‖z‖` has `w ⬝ᵥ v ≥ 1/5`
    intro n A SigmaK μ z v σ₀ c δ hσ₀ hv hc1 hc2 hδ0 hδ1 hAunit hLo1 hLo2 hAz hμv
    have hv_sq : sqNorm v = 1 := by rw [← eucNorm_sq, hv]; norm_num
    -- Step 1: Duality bound `sqNorm (μ - z) ≤ 6 σ₀² sqNorm (A *ᵥ (μ - z))`
    have hquad_dual : ∀ p : Fin n → ℝ,
        sqNorm p ≤ 6 * σ₀ ^ 2 * sqNorm (Aᵀ.mulVec p) := by
      intro p
      have h1 := loewnerLE_quad hLo1 p
      have h2 := loewnerLE_quad hLo2 (Aᵀ.mulVec p)
      have hL1 : dotProduct p (((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec p) =
          (1 / 2 : ℝ) * sqNorm p := by
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      have hR1 : dotProduct p ((A * SigmaK * Aᵀ).mulVec p) =
          dotProduct (Aᵀ.mulVec p) (SigmaK.mulVec (Aᵀ.mulVec p)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
      have hR2 : dotProduct (Aᵀ.mulVec p) (((3 * σ₀ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec (Aᵀ.mulVec p)) =
          3 * σ₀ ^ 2 * sqNorm (Aᵀ.mulVec p) := by
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hL1, hR1] at h1
      rw [hR2] at h2
      linarith
    have hinv_sq : sqNorm (μ - z) ≤ 6 * σ₀ ^ 2 * sqNorm (A.mulVec (μ - z)) := by
      let u := μ - z
      let p := (A⁻¹)ᵀ.mulVec u
      have hATp : Aᵀ.mulVec p = u := by
        dsimp only [p]
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hAunit,
          Matrix.transpose_one, Matrix.one_mulVec]
      have hp_le : sqNorm p ≤ 6 * σ₀ ^ 2 * sqNorm u := by
        have h := hquad_dual p
        rwa [hATp] at h
      have hdot_eq : sqNorm u = dotProduct p (A.mulVec u) := by
        have h1 : dotProduct (Aᵀ.mulVec p) u = dotProduct p (A.mulVec u) := by
          rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
        rw [hATp] at h1
        have huu : dotProduct u u = sqNorm u := Finset.sum_congr rfl fun _ _ => by ring
        rw [← huu, h1]
      have hcs : (sqNorm u) ^ 2 ≤ sqNorm p * sqNorm (A.mulVec u) := by
        rw [hdot_eq]
        unfold dotProduct sqNorm
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p (A.mulVec u)
      by_cases hu0 : sqNorm u = 0
      · rw [hu0]; exact mul_nonneg (by positivity) (sqNorm_nonneg _)
      · have hupos : 0 < sqNorm u := lt_of_le_of_ne (sqNorm_nonneg u) (Ne.symm hu0)
        have hmul : (sqNorm u) ^ 2 ≤ (6 * σ₀ ^ 2 * sqNorm u) * sqNorm (A.mulVec u) :=
          le_trans hcs (mul_le_mul_of_nonneg_right hp_le (sqNorm_nonneg _))
        nlinarith
    have hAz_sq : sqNorm (A.mulVec (μ - z)) ≤ 1 / 4 := by
      rw [← eucNorm_sq]
      nlinarith [eucNorm_nonneg (A.mulVec (μ - z))]
    have hμz_sq : sqNorm (μ - z) ≤ (3 / 2 : ℝ) * σ₀ ^ 2 := by nlinarith
    have hμz_norm : eucNorm (μ - z) ≤ Real.sqrt (3 / 2 : ℝ) * σ₀ := by
      unfold eucNorm
      calc Real.sqrt (sqNorm (μ - z))
          ≤ Real.sqrt ((3 / 2 : ℝ) * σ₀ ^ 2) := Real.sqrt_le_sqrt hμz_sq
        _ = Real.sqrt (3 / 2 : ℝ) * Real.sqrt (σ₀ ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt (3 / 2 : ℝ) * σ₀ := by rw [Real.sqrt_sq (le_of_lt hσ₀)]
    -- Step 2: Decompose `-z = (c * σ₀) • v + e` with `e = (μ - z) - (μ + (c * σ₀) • v)`
    let e : Fin n → ℝ := (μ - z) - (μ + (c * σ₀) • v)
    have hnegz : -z = (c * σ₀) • v + e := by
      funext i; simp only [e, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have he_norm : eucNorm e ≤ (Real.sqrt (3 / 2 : ℝ) + δ) * σ₀ := by
      have htri := eucNorm_sub_le (μ - z) (μ + (c * σ₀) • v)
      linarith
    have hsq32_lt : Real.sqrt (3 / 2 : ℝ) < 5 / 4 := by
      have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have hnn := Real.sqrt_nonneg (3 / 2 : ℝ)
      nlinarith
    have hdot_ev : |dotProduct e v| ≤ (Real.sqrt (3 / 2 : ℝ) + δ) * σ₀ := by
      calc |dotProduct e v| ≤ eucNorm e * eucNorm v := dotProduct_le_eucNorm_mul e v
        _ = eucNorm e := by rw [hv, mul_one]
        _ ≤ (Real.sqrt (3 / 2 : ℝ) + δ) * σ₀ := he_norm
    have hdot_negz : (c - (Real.sqrt (3 / 2 : ℝ) + δ)) * σ₀ ≤ dotProduct (-z) v := by
      rw [hnegz, add_dotProduct, smul_dotProduct, smul_eq_mul]
      have hvv : dotProduct v v = 1 := by
        have : dotProduct v v = sqNorm v := Finset.sum_congr rfl fun _ _ => by ring
        rw [this, hv_sq]
      rw [hvv, mul_one]
      linarith [(abs_le.mp hdot_ev).1]
    have hnorm_negz : eucNorm (-z) = eucNorm z := by
      unfold eucNorm sqNorm; congr 1; exact Finset.sum_congr rfl fun i _ => by simp
    have hz_lb : (c - (Real.sqrt (3 / 2 : ℝ) + δ)) * σ₀ ≤ eucNorm z := by
      have h1 : dotProduct (-z) v ≤ eucNorm (-z) * eucNorm v :=
        le_trans (le_abs_self _) (dotProduct_le_eucNorm_mul (-z) v)
      rw [hnorm_negz, hv, mul_one] at h1
      linarith
    have hz_pos : 0 < eucNorm z := by
      have hpos : 0 < (c - (Real.sqrt (3 / 2 : ℝ) + δ)) * σ₀ := by nlinarith
      linarith
    have hz_ub : eucNorm z ≤ (c + (Real.sqrt (3 / 2 : ℝ) + δ)) * σ₀ := by
      rw [← hnorm_negz, hnegz]
      have htri := eucNorm_add_le ((c * σ₀) • v) e
      rw [eucNorm_smul, abs_of_pos (by positivity : 0 < c * σ₀), hv, mul_one] at htri
      linarith
    refine ⟨hz_pos, ?_, ?_⟩
    · rw [eucNorm_smul, abs_neg, abs_of_pos (inv_pos.mpr hz_pos), inv_mul_cancel₀ (ne_of_gt hz_pos)]
    · have hw_eq : (-(eucNorm z)⁻¹) • z = (eucNorm z)⁻¹ • (-z) := by
        funext i; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
      rw [hw_eq, smul_dotProduct, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hz_pos]
      have hratio : (1 / 5 : ℝ) * ((c + (Real.sqrt (3 / 2 : ℝ) + δ)) * σ₀) ≤
          (c - (Real.sqrt (3 / 2 : ℝ) + δ)) * σ₀ := by nlinarith
      linarith
  · -- Task 2: Uncentered second-moment approximation ⇒ `|w ⬝ᵥ v| ≥ 1/5`
    intro n S Shat v w σ₀ δ hσ₀ hv hw hδ0 hδ1 hLo1 hLo2 hLo3 hvS htop
    have hw_sq : sqNorm w = 1 := by rw [← eucNorm_sq, hw]; norm_num
    have h1 := loewnerLE_quad hLo1 v
    have h2 := loewnerLE_quad hLo2 w
    have h3 := loewnerLE_quad hLo3 w
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2
    have h3_rhs : dotProduct w ((σ₀ ^ 2 • ((13 / 10 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (27 : ℝ) • outerProd v v)).mulVec w) =
        σ₀ ^ 2 * ((13 / 10 : ℝ) + 27 * (dotProduct w v) ^ 2) := by
      simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        dotProduct_smul, dotProduct_add, smul_eq_mul]
      have hww : dotProduct w w = 1 := by
        have : dotProduct w w = sqNorm w := Finset.sum_congr rfl fun _ _ => by ring
        rw [this, hw_sq]
      have hout : dotProduct w ((outerProd v v).mulVec w) = (dotProduct w v) ^ 2 := by
        simp only [outerProd, Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hww, hout, mul_one]
    rw [h3_rhs] at h3
    have hchain : (1 / 4 : ℝ) * (((35 / 10 : ℝ) - δ) ^ 2 * σ₀ ^ 2) ≤
        σ₀ ^ 2 * ((13 / 10 : ℝ) + 27 * (dotProduct w v) ^ 2) := by linarith
    have hσ2 : 0 < σ₀ ^ 2 := sq_pos_of_pos hσ₀
    have hcancel : (1 / 4 : ℝ) * ((35 / 10 : ℝ) - δ) ^ 2 ≤
        (13 / 10 : ℝ) + 27 * (dotProduct w v) ^ 2 := by nlinarith
    have hsq_ge : (1 / 25 : ℝ) ≤ (dotProduct w v) ^ 2 := by nlinarith
    have habs_sq : (1 / 5 : ℝ) ^ 2 ≤ |dotProduct w v| ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (dotProduct w v)]
  · -- Spike transfer: `outerProd μ μ ⪯ S` and `‖μ + c σ₀ v‖ ≤ δ σ₀` ⇒ `vᵀ S v ≥ (3.5 - δ)² σ₀²`
    intro n S μ v σ₀ c δ hσ₀ hv hc hδ hμv hS
    have hdot := dotProduct_le_eucNorm_mul v (μ + (c * σ₀) • v)
    have hvv : dotProduct v v = 1 := by
      calc dotProduct v v = sqNorm v := Finset.sum_congr rfl fun _ _ => by ring
        _ = 1 := by rw [← eucNorm_sq, hv]; norm_num
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hvv, mul_one, hv, one_mul] at hdot
    have h2 := loewnerLE_quad hS v
    have h3 : dotProduct v ((outerProd μ μ).mulVec v) = (dotProduct v μ) ^ 2 := by
      simp only [outerProd, Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h3] at h2
    have hu : ((35 / 10 : ℝ) - δ) * σ₀ ≤ -dotProduct v μ := by
      nlinarith [le_abs_self (dotProduct v μ + c * σ₀)]
    have hl : 0 ≤ ((35 / 10 : ℝ) - δ) * σ₀ := mul_nonneg (by linarith) hσ₀.le
    nlinarith [pow_le_pow_left₀ hl hu 2]

/-! ### Part C: Single-Block Squared Recovery & Conditional Cubic Direction-Recovery Bound -/

/-- Clip any vector in `ℝ^n` to the closed Euclidean unit ball without changing vectors
already in the unit ball. -/
noncomputable def clipUnit {n : ℕ} (w : Fin n → ℝ) : Fin n → ℝ :=
  if eucNorm w ≤ 1 then w else 0

lemma eucNorm_clipUnit_le {n : ℕ} (w : Fin n → ℝ) : eucNorm (clipUnit w) ≤ 1 := by
  unfold clipUnit
  split_ifs with h
  · exact h
  · rw [eucNorm_zero]; norm_num

lemma clipUnit_eq_self {n : ℕ} {w : Fin n → ℝ} (hw : eucNorm w ≤ 1) : clipUnit w = w := by
  unfold clipUnit; simp [hw]

lemma capMembershipAlg_out_eucNorm_le {n : ℕ} (alg : MembershipAlg n (Fin n → ℝ))
    (K : Set (Fin n → ℝ)) (q : ℕ)
    (hnorm : eucNorm (alg.run K).1 ≤ 1) :
    eucNorm ((capMembershipAlg 0 q alg).run K).1 ≤ 1 := by
  induction q generalizing alg with
  | zero =>
    cases alg with
    | done out => exact hnorm
    | query x next =>
      simp only [capMembershipAlg, MembershipAlg.run, eucNorm_zero]; norm_num
  | succ q ih =>
    cases alg with
    | done out => exact hnorm
    | query x next =>
      simp only [capMembershipAlg, MembershipAlg.run] at hnorm ⊢
      exact ih (next _) hnorm

lemma padSingleRowOracle_outOfLeaf {n N : ℕ} {α : Type} (out : α) :
    ∀ (q : ℕ) (ℓ : SingleBlockLeaf N q),
      (padSingleRowOracle (n := n) (N := N) out q).outOfLeaf ℓ = out
  | 0, _ => rfl
  | q + 1, ℓ => padSingleRowOracle_outOfLeaf out q (Fin.tail ℓ)

lemma compileSingleMembershipToRow_mapOut_leaf_range {n N : ℕ} {α β : Type} (f : α → β) :
    ∀ (q : ℕ) (alg : MembershipAlg n α) (hq : (alg.mapOut f).depth ≤ q)
      (ℓ : SingleBlockLeaf N q),
      ∃ a : α, (compileSingleMembershipToRow (N := N) q (alg.mapOut f) hq).outOfLeaf ℓ = f a
  | q, .done a, _, ℓ => ⟨a, by
      simp only [MembershipAlg.mapOut, compileSingleMembershipToRow]
      exact padSingleRowOracle_outOfLeaf (f a) q ℓ⟩
  | 0, .query _ _, hq, _ => absurd hq (by simp [MembershipAlg.mapOut, MembershipAlg.depth])
  | q + 1, .query x next, hq, ℓ => by
    simp only [MembershipAlg.mapOut, compileSingleMembershipToRow, SingleRowOracleAlg.outOfLeaf]
    exact compileSingleMembershipToRow_mapOut_leaf_range f q
      (next (decide ((ℓ 0).val = 0))) (by
        simp only [MembershipAlg.mapOut, MembershipAlg.depth] at hq
        cases decide ((ℓ 0).val = 0) <;> omega) (Fin.tail ℓ)

/-- Helper: `sqNorm (blockCondRowSumMean lam reg bs.1)` is integrable on `E = blockLeafEvent lam reg`. -/
lemma singleBlock_condRowSumMean_sq_integrableOn {n N : ℕ} (lam : ℝ)
    (reg : Fin N → Set (Fin n → ℝ)) (hreg : ∀ i, MeasurableSet (reg i)) :
    IntegrableOn (fun bs : BlockState n N => sqNorm (blockCondRowSumMean lam reg bs.1))
      (blockLeafEvent lam reg) (singleBlockMeasure n N) := by
  let E := blockLeafEvent lam reg
  have hEm : MeasurableSet E := blockLeafEvent_measurable lam reg hreg
  have hf_m : Measurable (fun G : Fin n → ℝ => sqNorm (blockCondRowSumMean lam reg G)) := by
    unfold sqNorm
    exact Finset.measurable_sum _ fun k _ => (blockCondRowSumMean_measurable lam reg hreg k).pow_const 2
  have hnn : 0 ≤ᵐ[(singleBlockMeasure n N).restrict E]
      fun bs : BlockState n N => sqNorm (blockCondRowSumMean lam reg bs.1) :=
    Filter.Eventually.of_forall fun _ => sqNorm_nonneg _
  refine ⟨(hf_m.comp measurable_fst).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn]
  have h2 := singleBlock_leaf_energy_integrable lam reg hreg
  have hlint : ∫⁻ bs in E, ENNReal.ofReal (sqNorm (blockCondRowSumMean lam reg bs.1)) ∂(singleBlockMeasure n N) =
      ∫⁻ G, ENNReal.ofReal ((rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i)).toReal *
        sqNorm (blockCondRowSumMean lam reg G)) ∂(stdVecMeasure n) := by
    rw [← lintegral_indicator hEm]
    unfold singleBlockMeasure
    have hind_m : Measurable (Set.indicator E (fun bs : BlockState n N =>
        ENNReal.ofReal (sqNorm (blockCondRowSumMean lam reg bs.1)))) :=
      (hf_m.comp measurable_fst).ennreal_ofReal.indicator hEm
    rw [lintegral_prod _ hind_m.aemeasurable]
    refine lintegral_congr fun G => ?_
    have hslice : Prod.mk G ⁻¹' E = Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i := by
      ext Z; simp [E, blockLeafEvent, shiftedRows, Set.mem_pi]
    have hind : (fun Z => Set.indicator E (fun bs : BlockState n N =>
        ENNReal.ofReal (sqNorm (blockCondRowSumMean lam reg bs.1))) (G, Z)) =
        Set.indicator (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i)
          (fun _ => ENNReal.ofReal (sqNorm (blockCondRowSumMean lam reg G))) := by
      funext Z; rw [← hslice]; by_cases h : (G, Z) ∈ E <;> simp [Set.indicator, h]
    have hmPi : MeasurableSet (Set.univ.pi fun i : Fin N => (fun z : Fin n → ℝ => z + lam • G) ⁻¹' reg i) :=
      MeasurableSet.univ_pi fun i => (measurable_id.add_const (lam • G)) (hreg i)
    rw [hind, lintegral_indicator hmPi, lintegral_const, Measure.restrict_apply_univ,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]
  rw [hlint]
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ =>
    mul_nonneg ENNReal.toReal_nonneg (sqNorm_nonneg _))).mp h2.2

/-- Single-block squared recovery bound and conditional cubic direction-recovery bound for
finite-seed total membership trees given `Ernd` (`thmRoundingCubicLBStmt`). -/
theorem thm_rounding_cubic_lb : thmRoundingCubicLBStmt := by
  have hpart1 : ∀ {n N q : ℕ} (lam : ℝ) (alg : SingleRowOracleAlg n N (Fin n → ℝ) q),
      (∀ ℓ : SingleBlockLeaf N q, eucNorm (alg.outOfLeaf ℓ) ≤ 1) →
      ∫ bs, (dotProduct (alg.evalOut (shiftedRows lam bs)) bs.1) ^ 2
        ∂(singleBlockMeasure n N) ≤
        2 + 2 * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1) := by
    intro n N q lam alg hunit
    let μ := singleBlockMeasure n N
    let E : SingleBlockLeaf N q → Set (BlockState n N) :=
      fun ℓ => blockLeafEvent lam (singleLeafRegion alg ℓ)
    have hEm : ∀ ℓ, MeasurableSet (E ℓ) :=
      fun ℓ => blockLeafEvent_measurable lam _ (singleLeafRegion_measurable alg ℓ)
    have hdisj : Pairwise fun ℓ₁ ℓ₂ => Disjoint (E ℓ₁) (E ℓ₂) :=
      singleBlockLeafEvent_pairwiseDisjoint lam alg
    have hcov : (⋃ ℓ : SingleBlockLeaf N q, E ℓ) = Set.univ :=
      singleBlockLeafEvent_iUnion_univ lam alg
    -- Split the full integral over the finite measurable leaf partition `{E ℓ}`:
    have hdot_sq_int : ∀ v : Fin n → ℝ,
        Integrable (fun bs : BlockState n N => (dotProduct v bs.1) ^ 2) μ := by
      intro v
      have hexp : (fun bs : BlockState n N => (dotProduct v bs.1) ^ 2) =
          fun bs => ∑ r : Fin n, ∑ s : Fin n, (v r * v s) * (bs.1 r * bs.1 s) := by
        funext bs; unfold dotProduct; simp only [sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      rw [hexp]
      exact integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ =>
        (singleBlock_coord_mul_integrable r s).const_mul (v r * v s)
    have hfun_eq : (fun bs : BlockState n N => (dotProduct (alg.evalOut (shiftedRows lam bs)) bs.1) ^ 2) =
        fun bs => ∑ ℓ : SingleBlockLeaf N q, (E ℓ).indicator (fun bs => (dotProduct (alg.outOfLeaf ℓ) bs.1) ^ 2) bs := by
      funext bs
      let ℓ₀ := alg.evalTranscript (shiftedRows lam bs)
      have hmem0 : bs ∈ E ℓ₀ :=
        (singleEvalTranscript_eq_iff alg ℓ₀ (shiftedRows lam bs)).mp rfl
      rw [Finset.sum_eq_single ℓ₀]
      · simp [Set.indicator, hmem0, SingleRowOracleAlg.evalOut, ℓ₀]
      · intro ℓ _ hne
        have hnot : bs ∉ E ℓ := fun hmem =>
          Set.disjoint_left.mp (hdisj hne) hmem hmem0
        simp [Set.indicator, hnot]
      · intro h; exact absurd (Finset.mem_univ ℓ₀) h
    have hsplit : ∫ bs, (dotProduct (alg.evalOut (shiftedRows lam bs)) bs.1) ^ 2 ∂μ =
        ∑ ℓ : SingleBlockLeaf N q, ∫ bs in E ℓ, (dotProduct (alg.outOfLeaf ℓ) bs.1) ^ 2 ∂μ := by
      rw [hfun_eq, integral_finsetSum _ fun ℓ _ => (hdot_sq_int (alg.outOfLeaf ℓ)).indicator (hEm ℓ)]
      exact Finset.sum_congr rfl fun ℓ _ => integral_indicator (hEm ℓ)
    rw [hsplit]
    -- Leafwise bound: `∫_{E ℓ} (w ⬝ᵥ G)² ≤ 2 * μ(E ℓ).toReal + ∫_{E ℓ} ‖B_G‖²`!
    have hleaf : ∀ ℓ : SingleBlockLeaf N q,
        ∫ bs in E ℓ, (dotProduct (alg.outOfLeaf ℓ) bs.1) ^ 2 ∂μ ≤
          2 * (μ (E ℓ)).toReal +
            ∫ bs in E ℓ, sqNorm (blockCondRowSumMean lam (singleLeafRegion alg ℓ) bs.1) ∂μ := by
      intro ℓ
      let reg := singleLeafRegion alg ℓ
      have hreg := singleLeafRegion_measurable alg ℓ
      let w := alg.outOfLeaf ℓ
      have hw_sq : sqNorm w ≤ 1 := by
        rw [← eucNorm_sq]
        nlinarith [hunit ℓ, eucNorm_nonneg w]
      have hBsq_int : IntegrableOn (fun bs : BlockState n N => sqNorm (blockCondRowSumMean lam reg bs.1))
          (E ℓ) μ := singleBlock_condRowSumMean_sq_integrableOn lam reg hreg
      have hGmulB_int : ∀ r s : Fin n,
          IntegrableOn (fun bs : BlockState n N => bs.1 r * blockCondRowSumMean lam reg bs.1 s)
            (E ℓ) μ := by
        intro r s
        refine ((singleBlock_coord_sq_integrable r).integrableOn.add hBsq_int).mono'
          (((measurable_pi_apply r).comp measurable_fst).mul
            ((blockCondRowSumMean_measurable lam reg hreg s).comp measurable_fst)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun bs => ?_)
        simp only [Pi.add_apply, Real.norm_eq_abs]
        have hBs : (blockCondRowSumMean lam reg bs.1 s) ^ 2 ≤ sqNorm (blockCondRowSumMean lam reg bs.1) :=
          Finset.single_le_sum (f := fun k => (blockCondRowSumMean lam reg bs.1 k) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ s)
        rw [abs_mul]
        nlinarith [sq_nonneg (|bs.1 r| - |blockCondRowSumMean lam reg bs.1 s|),
          sq_abs (bs.1 r), sq_abs (blockCondRowSumMean lam reg bs.1 s)]
      -- Entrywise regression identity without subtracting `m`:
      -- `∫_{E ℓ} G_r G_s = δ_{rs} p + ∫_{E ℓ} G_r B_G(G)_s`
      have hentry : ∀ r s : Fin n,
          ∫ bs in E ℓ, bs.1 r * bs.1 s ∂μ =
            (1 : Matrix (Fin n) (Fin n) ℝ) r s * (μ (E ℓ)).toReal +
              ∫ bs in E ℓ, bs.1 r * blockCondRowSumMean lam reg bs.1 s ∂μ := by
        intro r s
        have hstein := (singleBlock_stein_identities lam reg hreg r s).2
        have hproj := singleBlock_rowSum_cond_proj lam reg hreg r s 0
        simp only [sub_zero] at hproj
        have hi1 : IntegrableOn (fun bs : BlockState n N => bs.1 r * bs.1 s) (E ℓ) μ :=
          (singleBlock_coord_mul_integrable r s).integrableOn
        have hi2 : IntegrableOn (fun bs : BlockState n N => bs.1 r * scaledRowSum lam bs.2 s) (E ℓ) μ :=
          (singleBlock_coord_mul_rowSum_integrable lam r s).integrableOn
        have hrew : (fun bs : BlockState n N => bs.1 r * (bs.1 s - scaledRowSum lam bs.2 s)) =
            fun bs => bs.1 r * bs.1 s - bs.1 r * scaledRowSum lam bs.2 s := funext fun _ => by ring
        rw [hrew, integral_sub hi1 hi2] at hstein
        dsimp only [E, μ, reg] at hstein hproj ⊢
        linarith
      -- Contract with `w r * w s`:
      have hY_eq : ∫ bs in E ℓ, (dotProduct w bs.1) ^ 2 ∂μ =
          sqNorm w * (μ (E ℓ)).toReal +
            ∫ bs in E ℓ, dotProduct w bs.1 * dotProduct w (blockCondRowSumMean lam reg bs.1) ∂μ := by
        have hlhs : ∫ bs in E ℓ, (dotProduct w bs.1) ^ 2 ∂μ =
            ∑ r : Fin n, ∑ s : Fin n, (w r * w s) * ∫ bs in E ℓ, bs.1 r * bs.1 s ∂μ := by
          have hexp : (fun bs : BlockState n N => (dotProduct w bs.1) ^ 2) =
              fun bs => ∑ r : Fin n, ∑ s : Fin n, (w r * w s) * (bs.1 r * bs.1 s) := by
            funext bs; unfold dotProduct; simp only [sq, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
          rw [hexp, integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ =>
            (singleBlock_coord_mul_integrable r s).integrableOn.const_mul (w r * w s)]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [integral_finsetSum _ fun s _ =>
            (singleBlock_coord_mul_integrable r s).integrableOn.const_mul (w r * w s)]
          exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _
        have hrhs : ∫ bs in E ℓ, dotProduct w bs.1 * dotProduct w (blockCondRowSumMean lam reg bs.1) ∂μ =
            ∑ r : Fin n, ∑ s : Fin n, (w r * w s) *
              ∫ bs in E ℓ, bs.1 r * blockCondRowSumMean lam reg bs.1 s ∂μ := by
          have hexp : (fun bs : BlockState n N =>
                dotProduct w bs.1 * dotProduct w (blockCondRowSumMean lam reg bs.1)) =
              fun bs => ∑ r : Fin n, ∑ s : Fin n,
                (w r * w s) * (bs.1 r * blockCondRowSumMean lam reg bs.1 s) := by
            funext bs; unfold dotProduct
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => by ring
          rw [hexp, integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ =>
            (hGmulB_int r s).const_mul (w r * w s)]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [integral_finsetSum _ fun s _ => (hGmulB_int r s).const_mul (w r * w s)]
          exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _
        rw [hlhs, hrhs]
        simp_rw [hentry, mul_add, Finset.sum_add_distrib]
        congr 1
        have hdiag : ∑ r : Fin n, ∑ s : Fin n,
            w r * w s * ((1 : Matrix (Fin n) (Fin n) ℝ) r s * (μ (E ℓ)).toReal) =
            sqNorm w * (μ (E ℓ)).toReal := by
          unfold sqNorm
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single r]
          · simp only [Matrix.one_apply_eq, one_mul]; ring
          · intro s _ hsr; simp [Matrix.one_apply_ne (Ne.symm hsr)]
          · intro h; exact absurd (Finset.mem_univ r) h
        exact hdiag
      -- Pointwise Young's inequality: `(w ⬝ᵥ G)(w ⬝ᵥ B_G) ≤ (1/2)(w ⬝ᵥ G)² + (1/2)‖B_G‖²`
      have hcross_int : IntegrableOn (fun bs : BlockState n N =>
          dotProduct w bs.1 * dotProduct w (blockCondRowSumMean lam reg bs.1)) (E ℓ) μ := by
        have hexp : (fun bs : BlockState n N =>
              dotProduct w bs.1 * dotProduct w (blockCondRowSumMean lam reg bs.1)) =
            fun bs => ∑ r : Fin n, ∑ s : Fin n,
              (w r * w s) * (bs.1 r * blockCondRowSumMean lam reg bs.1 s) := by
          funext bs; unfold dotProduct
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
        rw [hexp]
        exact integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ =>
          (hGmulB_int r s).const_mul (w r * w s)
      have hyoung : ∫ bs in E ℓ, dotProduct w bs.1 * dotProduct w (blockCondRowSumMean lam reg bs.1) ∂μ ≤
          (1 / 2 : ℝ) * ∫ bs in E ℓ, (dotProduct w bs.1) ^ 2 ∂μ +
            (1 / 2 : ℝ) * ∫ bs in E ℓ, sqNorm (blockCondRowSumMean lam reg bs.1) ∂μ := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((hdot_sq_int w).integrableOn.const_mul (1 / 2)) (hBsq_int.const_mul (1 / 2))]
        refine setIntegral_mono_on hcross_int
          (((hdot_sq_int w).integrableOn.const_mul (1 / 2)).add (hBsq_int.const_mul (1 / 2)))
          (hEm ℓ) fun bs _ => ?_
        have hcsB : (dotProduct w (blockCondRowSumMean lam reg bs.1)) ^ 2 ≤
            sqNorm (blockCondRowSumMean lam reg bs.1) := by
          have h1 : (dotProduct w (blockCondRowSumMean lam reg bs.1)) ^ 2 ≤
              sqNorm w * sqNorm (blockCondRowSumMean lam reg bs.1) := by
            unfold dotProduct sqNorm
            exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (blockCondRowSumMean lam reg bs.1)
          have h2 : sqNorm w * sqNorm (blockCondRowSumMean lam reg bs.1) ≤
              1 * sqNorm (blockCondRowSumMean lam reg bs.1) :=
            mul_le_mul_of_nonneg_right hw_sq (sqNorm_nonneg _)
          linarith
        nlinarith [sq_nonneg (dotProduct w bs.1 - dotProduct w (blockCondRowSumMean lam reg bs.1))]
      have hwp : sqNorm w * (μ (E ℓ)).toReal ≤ (μ (E ℓ)).toReal := by
        nlinarith [ENNReal.toReal_nonneg (a := μ (E ℓ))]
      linarith
    have hsum_p : ∑ ℓ : SingleBlockLeaf N q, (μ (E ℓ)).toReal = 1 := by
      have h1 : ∑ ℓ : SingleBlockLeaf N q, μ (E ℓ) = μ (⋃ ℓ ∈ (Finset.univ : Finset (SingleBlockLeaf N q)), E ℓ) :=
        (measure_biUnion_finset (fun a _ b _ hab => hdisj hab) (fun ℓ _ => hEm ℓ)).symm
      have h2 : (⋃ ℓ ∈ (Finset.univ : Finset (SingleBlockLeaf N q)), E ℓ) = Set.univ := by
        simpa using hcov
      rw [h2, measure_univ] at h1
      have hto := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_sum (fun ℓ _ => measure_ne_top μ (E ℓ)), ENNReal.toReal_one] at hto
      exact hto
    have henergy := lem_energy_single_block lam alg
    calc ∑ ℓ : SingleBlockLeaf N q, ∫ bs in E ℓ, (dotProduct (alg.outOfLeaf ℓ) bs.1) ^ 2 ∂μ
        ≤ ∑ ℓ : SingleBlockLeaf N q,
            (2 * (μ (E ℓ)).toReal +
              ∫ bs in E ℓ, sqNorm (blockCondRowSumMean lam (singleLeafRegion alg ℓ) bs.1) ∂μ) :=
          Finset.sum_le_sum fun ℓ _ => hleaf ℓ
      _ = 2 * (∑ ℓ : SingleBlockLeaf N q, (μ (E ℓ)).toReal) +
            ∑ ℓ : SingleBlockLeaf N q,
              ∫ bs in E ℓ, sqNorm (blockCondRowSumMean lam (singleLeafRegion alg ℓ) bs.1) ∂μ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * 1 + 2 * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1) := by
          rw [hsum_p]; linarith
      _ = 2 + 2 * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1) := by ring
  refine ⟨hpart1, ?_⟩
  -- Part 2: Conditional cubic direction-recovery bound for finite-seed trees given `Ernd`
  intro n Q hn hQ N lam R Ernd hErndm hErndP hOn
  let μ := singleBlockMeasure n N
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn400 : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  -- Key cap lemma: any `q : ℕ` achieving `failProb ≤ 1/2` on `Ernd` forces
  -- `(1 / 128) * n ≤ 2 * lam ^ 2 * q * log(N + 1)`!
  have hcap_lb : ∀ q : ℕ,
      (∀ bs ∈ Ernd,
        (R.cap 0 q).failProb (singleBlockPolytope (shiftedRows lam bs))
          (fun w => (1 / 5 : ℝ) * eucNorm bs.1 ≤ |dotProduct w bs.1|) ≤ 1 / 2) →
      (1 / 128 : ℝ) * (n : ℝ) ≤ 2 * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1) := by
    intro q hfail_cap
    -- Compile each seed's capped & unit-clipped policy into a `SingleRowOracleAlg`!
    have hdepth : ∀ ω : R.Seed, (((R.cap 0 q).policy ω).mapOut clipUnit).depth ≤ q := fun ω => by
      rw [MembershipAlg.mapOut_depth]
      exact capMembershipAlg_depth 0 q (R.policy ω)
    let alg : R.Seed → SingleRowOracleAlg n N (Fin n → ℝ) q := fun ω =>
      compileSingleMembershipToRow q (((R.cap 0 q).policy ω).mapOut clipUnit) (hdepth ω)
    have halg_unit : ∀ (ω : R.Seed) (ℓ : SingleBlockLeaf N q), eucNorm ((alg ω).outOfLeaf ℓ) ≤ 1 := by
      intro ω ℓ
      rcases compileSingleMembershipToRow_mapOut_leaf_range clipUnit q ((R.cap 0 q).policy ω)
        (hdepth ω) ℓ with ⟨a, ha⟩
      dsimp only [alg]; rw [ha]; exact eucNorm_clipUnit_le a
    have halg_eval : ∀ (ω : R.Seed) (bs : BlockState n N),
        (alg ω).evalOut (shiftedRows lam bs) =
          clipUnit (((R.cap 0 q).policy ω).run (singleBlockPolytope (shiftedRows lam bs))).1 := by
      intro ω bs
      dsimp only [alg]
      rw [compileSingleMembershipToRow_evalOut]
      exact MembershipAlg.mapOut_run_fst clipUnit _ _
    let Goodω : R.Seed → Set (BlockState n N) := fun ω =>
      {bs | (1 / 5 : ℝ) * eucNorm bs.1 ≤ |dotProduct ((alg ω).evalOut (shiftedRows lam bs)) bs.1|}
    have hGoodω_m : ∀ ω : R.Seed, MeasurableSet (Goodω ω) := by
      intro ω
      have heuc_m : Measurable (fun bs : BlockState n N => eucNorm bs.1) := by
        unfold eucNorm sqNorm
        exact (Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_fst).pow_const 2).sqrt
      have heq : Goodω ω = ⋃ ℓ ∈ (Finset.univ : Finset (SingleBlockLeaf N q)),
          blockLeafEvent lam (singleLeafRegion (alg ω) ℓ) ∩
            {bs | (1 / 5 : ℝ) * eucNorm bs.1 ≤ |dotProduct ((alg ω).outOfLeaf ℓ) bs.1|} := by
        ext bs
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_inter_iff, Goodω,
          Set.mem_ofPred_eq]
        constructor
        · intro h
          refine ⟨(alg ω).evalTranscript (shiftedRows lam bs),
            (singleEvalTranscript_eq_iff (alg ω) _ (shiftedRows lam bs)).mp rfl, h⟩
        · rintro ⟨ℓ, hℓ, h⟩
          have hev := (singleEvalTranscript_eq_iff (alg ω) ℓ (shiftedRows lam bs)).mpr hℓ
          unfold SingleRowOracleAlg.evalOut; rwa [hev]
      rw [heq]
      refine Finset.measurableSet_biUnion _ fun ℓ _ =>
        (blockLeafEvent_measurable lam _ (singleLeafRegion_measurable (alg ω) ℓ)).inter ?_
      have hdot_m : Measurable (fun bs : BlockState n N => dotProduct ((alg ω).outOfLeaf ℓ) bs.1) := by
        unfold dotProduct
        exact Finset.measurable_sum _ fun i _ => measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)
      exact measurableSet_le (measurable_const.mul heuc_m) (continuous_abs.measurable.comp hdot_m)
    -- Seedwise lower bound: `(81/2500) * n * μ(Ernd ∩ Goodω ω).toReal ≤ ∫ (alg ω · G)²`
    have hseed_lb : ∀ ω : R.Seed,
        (81 / 2500 : ℝ) * (n : ℝ) * (μ (Ernd ∩ Goodω ω)).toReal ≤
          ∫ bs, (dotProduct ((alg ω).evalOut (shiftedRows lam bs)) bs.1) ^ 2 ∂μ := by
      intro ω
      have hint_sq : Integrable (fun bs : BlockState n N =>
          (dotProduct ((alg ω).evalOut (shiftedRows lam bs)) bs.1) ^ 2) μ := by
        have hsum_sq : Integrable (fun bs : BlockState n N => sqNorm bs.1) μ := by
          unfold sqNorm
          exact integrable_finsetSum _ fun r _ => singleBlock_coord_sq_integrable r
        have hmeas_sq : Measurable (fun bs : BlockState n N =>
            (dotProduct ((alg ω).evalOut (shiftedRows lam bs)) bs.1) ^ 2) := by
          have heq_f : (fun bs : BlockState n N =>
              (dotProduct ((alg ω).evalOut (shiftedRows lam bs)) bs.1) ^ 2) =
              fun bs => ∑ ℓ : SingleBlockLeaf N q,
                (blockLeafEvent lam (singleLeafRegion (alg ω) ℓ)).indicator
                  (fun bs => (dotProduct ((alg ω).outOfLeaf ℓ) bs.1) ^ 2) bs := by
            funext bs
            let ℓ₀ := (alg ω).evalTranscript (shiftedRows lam bs)
            have hmem0 : bs ∈ blockLeafEvent lam (singleLeafRegion (alg ω) ℓ₀) :=
              (singleEvalTranscript_eq_iff (alg ω) ℓ₀ (shiftedRows lam bs)).mp rfl
            rw [Finset.sum_eq_single ℓ₀]
            · simp [Set.indicator, hmem0, SingleRowOracleAlg.evalOut, ℓ₀]
            · intro ℓ _ hne
              have hnot : bs ∉ blockLeafEvent lam (singleLeafRegion (alg ω) ℓ) := fun hm =>
                Set.disjoint_left.mp (singleBlockLeafEvent_pairwiseDisjoint lam (alg ω) hne) hm hmem0
              simp [Set.indicator, hnot]
            · intro h; exact absurd (Finset.mem_univ ℓ₀) h
          rw [heq_f]
          refine Finset.measurable_sum _ fun ℓ _ => ?_
          have hdot_m : Measurable (fun bs : BlockState n N => dotProduct ((alg ω).outOfLeaf ℓ) bs.1) := by
            unfold dotProduct
            exact Finset.measurable_sum _ fun i _ => measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)
          exact (hdot_m.pow_const 2).indicator (blockLeafEvent_measurable lam _ (singleLeafRegion_measurable (alg ω) ℓ))
        refine hsum_sq.mono' hmeas_sq.aestronglyMeasurable (Filter.Eventually.of_forall fun bs => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hcs : (dotProduct ((alg ω).evalOut (shiftedRows lam bs)) bs.1) ^ 2 ≤
            sqNorm ((alg ω).evalOut (shiftedRows lam bs)) * sqNorm bs.1 := by
          unfold dotProduct sqNorm
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        have hw1 : sqNorm ((alg ω).evalOut (shiftedRows lam bs)) ≤ 1 := by
          rw [← eucNorm_sq]
          have h : eucNorm ((alg ω).evalOut (shiftedRows lam bs)) ≤ 1 :=
            halg_unit ω ((alg ω).evalTranscript (shiftedRows lam bs))
          nlinarith [eucNorm_nonneg ((alg ω).evalOut (shiftedRows lam bs))]
        nlinarith [sqNorm_nonneg bs.1]
      have hge_on : ∀ bs ∈ Ernd ∩ Goodω ω,
          (81 / 2500 : ℝ) * (n : ℝ) ≤ (dotProduct ((alg ω).evalOut (shiftedRows lam bs)) bs.1) ^ 2 := by
        intro bs ⟨hE, hG⟩
        have hGnorm : (9 / 10 : ℝ) * Real.sqrt (n : ℝ) ≤ eucNorm bs.1 := (hOn bs hE).1
        have hdot_ge : (9 / 50 : ℝ) * Real.sqrt (n : ℝ) ≤ |dotProduct ((alg ω).evalOut (shiftedRows lam bs)) bs.1| := by
          have hG' : (1 / 5 : ℝ) * eucNorm bs.1 ≤ |dotProduct ((alg ω).evalOut (shiftedRows lam bs)) bs.1| := hG
          linarith
        have hsq : ((9 / 50 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 ≤
            |dotProduct ((alg ω).evalOut (shiftedRows lam bs)) bs.1| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdot_ge 2
        rw [sq_abs, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)] at hsq
        linarith
      calc (81 / 2500 : ℝ) * (n : ℝ) * (μ (Ernd ∩ Goodω ω)).toReal
          = ∫ _ in Ernd ∩ Goodω ω, ((81 / 2500 : ℝ) * (n : ℝ)) ∂μ := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
        _ ≤ ∫ bs in Ernd ∩ Goodω ω, (dotProduct ((alg ω).evalOut (shiftedRows lam bs)) bs.1) ^ 2 ∂μ :=
              setIntegral_mono_on (integrableOn_const (by simp)) hint_sq.integrableOn
                (hErndm.inter (hGoodω_m ω)) hge_on
        _ ≤ ∫ bs, (dotProduct ((alg ω).evalOut (shiftedRows lam bs)) bs.1) ^ 2 ∂μ :=
              setIntegral_le_integral hint_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    -- Average `μ(Ernd ∩ Goodω ω).toReal` over `ω` via finite Fubini:
    let g : BlockState n N → ℝ := fun bs =>
      ∑ ω : R.Seed, (Goodω ω).indicator (fun _ => R.weight ω) bs
    have hg_int : Integrable g μ :=
      integrable_finsetSum _ fun ω _ => (integrable_const (R.weight ω)).indicator (hGoodω_m ω)
    have hg_eq : ∫ bs in Ernd, g bs ∂μ =
        ∑ ω : R.Seed, R.weight ω * (μ (Ernd ∩ Goodω ω)).toReal := by
      dsimp only [g]
      rw [integral_finsetSum _ fun ω _ => ((integrable_const (R.weight ω)).indicator (hGoodω_m ω)).integrableOn]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [setIntegral_indicator (hGoodω_m ω), setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    have hg_ge_half : ∀ bs ∈ Ernd, (1 / 2 : ℝ) ≤ g bs := by
      intro bs hE
      have hfp := hfail_cap bs hE
      have hsum_one : g bs + (R.cap 0 q).failProb (singleBlockPolytope (shiftedRows lam bs))
          (fun w => (1 / 5 : ℝ) * eucNorm bs.1 ≤ |dotProduct w bs.1|) = 1 := by
        classical
        dsimp only [g, FiniteRandMembershipAlg.failProb, FiniteRandMembershipAlg.cap]
        rw [← Finset.sum_add_distrib]
        trans (∑ ω : R.Seed, R.weight ω)
        swap
        · exact R.weight_sum_one
        refine Finset.sum_congr rfl fun ω _ => ?_
        have hnorm_cap : eucNorm ((capMembershipAlg 0 q (R.policy ω)).run (singleBlockPolytope (shiftedRows lam bs))).1 ≤ 1 :=
          capMembershipAlg_out_eucNorm_le (R.policy ω) (singleBlockPolytope (shiftedRows lam bs)) q
            ((hOn bs hE).2.2.1 ω)
        have hclip : (alg ω).evalOut (shiftedRows lam bs) =
            ((capMembershipAlg 0 q (R.policy ω)).run (singleBlockPolytope (shiftedRows lam bs))).1 := by
          rw [halg_eval]
          dsimp only [FiniteRandMembershipAlg.cap]
          exact clipUnit_eq_self hnorm_cap
        by_cases hm : bs ∈ Goodω ω
        · have hok : (1 / 5 : ℝ) * eucNorm bs.1 ≤
              |dotProduct ((capMembershipAlg 0 q (R.policy ω)).run (singleBlockPolytope (shiftedRows lam bs))).1 bs.1| := by
            have hm' : (1 / 5 : ℝ) * eucNorm bs.1 ≤ |dotProduct ((alg ω).evalOut (shiftedRows lam bs)) bs.1| := hm
            rwa [hclip] at hm'
          simp only [Set.indicator, hm, hok, ↓reduceIte, add_zero]
        · have hbad : ¬ ((1 / 5 : ℝ) * eucNorm bs.1 ≤
              |dotProduct ((capMembershipAlg 0 q (R.policy ω)).run (singleBlockPolytope (shiftedRows lam bs))).1 bs.1|) := by
            intro hok
            apply hm
            change (1 / 5 : ℝ) * eucNorm bs.1 ≤ |dotProduct ((alg ω).evalOut (shiftedRows lam bs)) bs.1|
            rwa [hclip]
          simp only [Set.indicator, hm, hbad, ↓reduceIte, zero_add]
      linarith
    have hprob_avg : (19 / 40 : ℝ) ≤ ∑ ω : R.Seed, R.weight ω * (μ (Ernd ∩ Goodω ω)).toReal := by
      rw [← hg_eq]
      have h1 : (1 / 2 : ℝ) * (μ Ernd).toReal ≤ ∫ bs in Ernd, g bs ∂μ := by
        calc (1 / 2 : ℝ) * (μ Ernd).toReal
            = ∫ _ in Ernd, (1 / 2 : ℝ) ∂μ := by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
          _ ≤ ∫ bs in Ernd, g bs ∂μ :=
              setIntegral_mono_on (integrableOn_const (by simp)) hg_int.integrableOn hErndm hg_ge_half
      linarith
    have hY_lb : (81 / 2500 : ℝ) * (n : ℝ) * (19 / 40 : ℝ) ≤
        ∑ ω : R.Seed, R.weight ω *
          ∫ bs, (dotProduct ((alg ω).evalOut (shiftedRows lam bs)) bs.1) ^ 2 ∂μ := by
      calc (81 / 2500 : ℝ) * (n : ℝ) * (19 / 40 : ℝ)
          ≤ (81 / 2500 : ℝ) * (n : ℝ) * ∑ ω : R.Seed, R.weight ω * (μ (Ernd ∩ Goodω ω)).toReal :=
            mul_le_mul_of_nonneg_left hprob_avg (by positivity)
        _ = ∑ ω : R.Seed, R.weight ω * ((81 / 2500 : ℝ) * (n : ℝ) * (μ (Ernd ∩ Goodω ω)).toReal) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ ω : R.Seed, R.weight ω *
              ∫ bs, (dotProduct ((alg ω).evalOut (shiftedRows lam bs)) bs.1) ^ 2 ∂μ :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hseed_lb ω) (R.weight_nonneg ω)
    have hY_ub : ∑ ω : R.Seed, R.weight ω *
          ∫ bs, (dotProduct ((alg ω).evalOut (shiftedRows lam bs)) bs.1) ^ 2 ∂μ ≤
        2 + 2 * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1) := by
      calc _ ≤ ∑ ω : R.Seed, R.weight ω * (2 + 2 * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1)) :=
              Finset.sum_le_sum fun ω _ =>
                mul_le_mul_of_nonneg_left (hpart1 lam (alg ω) (halg_unit ω)) (R.weight_nonneg ω)
        _ = (∑ ω : R.Seed, R.weight ω) * (2 + 2 * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1)) :=
              (Finset.sum_mul _ _ _).symm
        _ = 2 + 2 * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1) := by rw [R.weight_sum_one, one_mul]
    linarith
  -- Case split on `6 * Q ≤ 1` vs `1 < 6 * Q`!
  by_cases hsmall : 6 * Q ≤ 1
  · have hq0 := hcap_lb 0 fun bs hE => by
      have hmk := finiteRand_cap_failProb_le R
        (singleBlockPolytope (shiftedRows lam bs))
        (fun w => (1 / 5 : ℝ) * eucNorm bs.1 ≤ |dotProduct w bs.1|) 0 0
      have hmax0 : max (1 : ℝ) ((0 : ℕ) : ℝ) = 1 := by norm_num
      rw [hmax0, div_one] at hmk
      have hE_q := (hOn bs hE).2.1
      have hE_f := (hOn bs hE).2.2.2
      linarith
    simp only [Nat.cast_zero, mul_zero, zero_mul] at hq0
    linarith
  · push Not at hsmall
    let q : ℕ := Nat.ceil (6 * Q)
    have hq_ge1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr fun h0 => by
      have hle : 6 * Q ≤ (q : ℝ) := Nat.le_ceil (6 * Q)
      have hq0 : q = 0 := h0
      rw [hq0, Nat.cast_zero] at hle; linarith
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq_ge : 6 * Q ≤ (q : ℝ) := Nat.le_ceil (6 * Q)
    have hq_le : (q : ℝ) ≤ 12 * Q := by
      have h1 : (q : ℝ) < 6 * Q + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hq_lb := hcap_lb q fun bs hE => by
      have hmk := finiteRand_cap_failProb_le R
        (singleBlockPolytope (shiftedRows lam bs))
        (fun w => (1 / 5 : ℝ) * eucNorm bs.1 ≤ |dotProduct w bs.1|) 0 q
      have hmax : (max 1 q : ℝ) = (q : ℝ) := by
        have : max 1 q = q := Nat.max_eq_right hq_ge1
        exact_mod_cast this
      rw [hmax] at hmk
      have hE_q := (hOn bs hE).2.1
      have hE_f := (hOn bs hE).2.2.2
      have hdiv : R.expectedQueries (singleBlockPolytope (shiftedRows lam bs)) / (q : ℝ) ≤ 1 / 6 := by
        rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 6)]
        linarith
      linarith
    -- Algebraic assembly to `thm2UniversalConst * (n³ / (log n)²) ≤ Q`!
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hN_le : (N : ℝ) + 1 ≤ (n : ℝ) ^ 101 := by
      have h1 : (N : ℝ) < (n : ℝ) ^ 100 + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 100 := one_le_pow₀ (by linarith)
      have h3 : (n : ℝ) ^ 101 = (n : ℝ) ^ 100 * (n : ℝ) := by ring
      nlinarith
    have hlogN_le : Real.log ((N : ℝ) + 1) ≤ 101 * Real.log (n : ℝ) := by
      calc Real.log ((N : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 101) :=
            Real.log_le_log (by positivity) hN_le
        _ = 101 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    have hlam_sq : lam ^ 2 = 16 * (202 * Real.log (n : ℝ)) / (n : ℝ) ^ 2 := by
      dsimp only [lam, thm2Lam, thm2b]
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have h2lam_q_log : 2 * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1) ≤
        (32 * 202 * 101 * 12 : ℝ) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * Q := by
      rw [hlam_sq]
      have hstep1 : 2 * (16 * (202 * Real.log (n : ℝ)) / (n : ℝ) ^ 2) * (q : ℝ) * Real.log ((N : ℝ) + 1) ≤
          2 * (16 * (202 * Real.log (n : ℝ)) / (n : ℝ) ^ 2) * (12 * Q) * (101 * Real.log (n : ℝ)) := by
        have ha : 0 ≤ 2 * (16 * (202 * Real.log (n : ℝ)) / (n : ℝ) ^ 2) := by positivity
        have hq_nn : 0 ≤ (q : ℝ) := le_of_lt hq_pos
        have hlogN_nn : 0 ≤ Real.log ((N : ℝ) + 1) :=
          Real.log_nonneg (by have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; linarith)
        have h1 : (q : ℝ) * Real.log ((N : ℝ) + 1) ≤ (12 * Q) * (101 * Real.log (n : ℝ)) :=
          mul_le_mul hq_le hlogN_le hlogN_nn (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 ha
        linarith
      have hrew : 2 * (16 * (202 * Real.log (n : ℝ)) / (n : ℝ) ^ 2) * (12 * Q) * (101 * Real.log (n : ℝ)) =
          (32 * 202 * 101 * 12 : ℝ) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * Q := by ring
      linarith
    have hchain : (1 / 128 : ℝ) * (n : ℝ) ≤
        (32 * 202 * 101 * 12 : ℝ) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * Q :=
      le_trans hq_lb h2lam_q_log
    have hden_pos : 0 < (Real.log (n : ℝ)) ^ 2 := sq_pos_of_pos hlogn_pos
    have hmul_n2 : (1 / 128 : ℝ) * (n : ℝ) ^ 3 ≤ (32 * 202 * 101 * 12 : ℝ) * (Real.log (n : ℝ)) ^ 2 * Q := by
      have h1 := mul_le_mul_of_nonneg_right hchain (sq_nonneg (n : ℝ))
      have hL : (1 / 128 : ℝ) * (n : ℝ) * (n : ℝ) ^ 2 = (1 / 128 : ℝ) * (n : ℝ) ^ 3 := by ring
      have hR : (32 * 202 * 101 * 12 : ℝ) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * Q * (n : ℝ) ^ 2 =
          (32 * 202 * 101 * 12 : ℝ) * (Real.log (n : ℝ)) ^ 2 * Q := by
        field_simp [ne_of_gt hn_pos]
      linarith
    unfold thm2UniversalConst
    have hgoal_rew : (1 : ℝ) / (6 * 128 * 32 * 202 * 101 * 2) * ((n : ℝ) ^ 3 / (Real.log (n : ℝ)) ^ 2) =
        ((1 / 128 : ℝ) * (n : ℝ) ^ 3) / ((32 * 202 * 101 * 12 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
      ring
    rw [hgoal_rew, div_le_iff₀ (by positivity)]
    linarith

end SuperquadVolLB
