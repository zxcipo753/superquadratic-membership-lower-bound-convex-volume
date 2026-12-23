module

public import SuperquadVolLB.Defs
public import SuperquadVolLB.SpecDefs
public import SuperquadVolLB.OracleModel
public import SuperquadVolLB.GaussianAndGeometry
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# SuperquadVolLB.PSDAndEnergy

Section 4.1 & Section 4.2 (PSD Eigenvalue Clipping) of `M2_21 v1.1.0`:
- **PSD Eigenvalue Clipping (`eq:psd-clip`)**: Unconditional proof for ALL symmetric PSD
  `n × n` real matrices `A, B` (no common eigenbasis assumed!):
  `0 ≤ tr(A B)` and `tr(A B) ≥ n - tr((I_n - A)_+) - tr((I_n - B)_+)`.
- **Lemma 4.2 (`lem:energy`)**:
  - Single-row Gaussian MGF leaf-norm bound `‖E[Z | S]‖² ≤ 2 log (1 / P(S))`
  - Exact Shannon entropy maximum `∑ p_i log(1 / p_i) ≤ log |ι|`
  - Exact cross-term cancellation (`E[μ_i ⬝ᵥ μ_j | G, H] = 0` for `i ≠ j`)
  - Full two-block energy bound `E[‖B_G‖² + ‖B_H‖²] ≤ 4 λ² q log (N + 1)`
  - Full single-block energy bound `E[‖B_G‖²] ≤ 2 λ² q log (N + 1)`
  proved directly on the real multivariate Gaussian product measures `twoBlockMeasure n N`
  and `singleBlockMeasure n N` for EVERY adaptive `RowOracleAlg` / `SingleRowOracleAlg`!
-/

namespace SuperquadVolLB

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory SuperquadVolLB.SpecDefs

/-! ### Part A: Unconditional PSD Trace Nonnegativity & Eigenvalue-Clipping Inequality -/

lemma real_spectral_decomp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal hA.eigenvalues *
      (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) := by
  have hspec := hA.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hspec

lemma unitary_mul_star_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) = 1 :=
  Unitary.coe_mul_star_self hA.eigenvectorUnitary

lemma unitary_star_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  Unitary.coe_star_mul_self hA.eigenvectorUnitary

lemma posSemidef_of_unitary_diag {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (U * Matrix.diagonal d * star U).PosSemidef := by
  have hdiag : (Matrix.diagonal d).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · simp only [star_trivial, Matrix.mulVec_diagonal, dotProduct]
      exact Finset.sum_nonneg fun i _ => by
        have : x i * (d i * x i) = d i * (x i) ^ 2 := by ring
        rw [this]; exact mul_nonneg (hd i) (sq_nonneg _)
  have hstar : star U = Uᴴ := rfl
  rw [hstar]
  simpa [Matrix.mul_assoc] using hdiag.mul_mul_conjTranspose_same U

/-- Trace of the product of any two real symmetric positive semidefinite matrices is nonnegative. -/
theorem psd_trace_mul_nonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have hAh := hA.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hspec : A = U * Matrix.diagonal hAh.eigenvalues * star U := real_spectral_decomp hAh
  have htr : (A * B).trace = (Matrix.diagonal hAh.eigenvalues * (star U * B * U)).trace := by
    conv_lhs => rw [hspec]
    calc ((U * Matrix.diagonal hAh.eigenvalues * star U) * B).trace
        = (U * (Matrix.diagonal hAh.eigenvalues * (star U * B))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((Matrix.diagonal hAh.eigenvalues * (star U * B)) * U).trace := Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal hAh.eigenvalues * (star U * B * U)).trace := by
          simp only [Matrix.mul_assoc]
  rw [htr]
  have hconj : (star U * B * U).PosSemidef := by
    have hstar : star U = Uᴴ := rfl
    rw [hstar]
    simpa [Matrix.mul_assoc] using hB.conjTranspose_mul_mul_same U
  unfold Matrix.trace Matrix.diag
  refine Finset.sum_nonneg fun i _ => ?_
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  exact mul_nonneg (hA.eigenvalues_nonneg i) hconj.diag_nonneg

lemma psdDeficitMat_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (psdDeficitMat A).PosSemidef := by
  unfold psdDeficitMat
  simp only [hA, ↓reduceDIte]
  exact posSemidef_of_unitary_diag _ _ fun _ => le_max_left _ _

lemma psdDeficitMat_trace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (psdDeficitMat A).trace = psdDeficit A := by
  unfold psdDeficitMat psdDeficit
  simp only [hA, ↓reduceDIte]
  rw [Matrix.trace_mul_cycle, unitary_star_mul_self hA, Matrix.one_mul, Matrix.trace_diagonal]

lemma psdClipMat_eq_unitary_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    psdClipMat A =
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i => min 1 (hA.eigenvalues i)) *
        (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  unfold psdClipMat psdDeficitMat
  simp only [hA, ↓reduceDIte]
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ => (1 : ℝ)) * star U := by
    rw [Matrix.diagonal_one, Matrix.mul_one, unitary_mul_star_self hA]
  conv_lhs => rw [h1]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  have hdiag_eq : Matrix.diagonal (fun _ : Fin n => (1 : ℝ)) -
      Matrix.diagonal (fun i => max 0 (1 - hA.eigenvalues i)) =
      Matrix.diagonal (fun i => min 1 (hA.eigenvalues i)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply]
    split_ifs with hij
    · by_cases hle : hA.eigenvalues i ≤ 1
      · rw [max_eq_right (by linarith), min_eq_right hle]; ring
      · push Not at hle
        rw [max_eq_left (by linarith), min_eq_left (le_of_lt hle)]; ring
    · ring
  rw [hdiag_eq]

lemma psdClipMat_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    (psdClipMat A).PosSemidef := by
  rw [psdClipMat_eq_unitary_diag hA.isHermitian]
  exact posSemidef_of_unitary_diag _ _ fun i => le_min zero_le_one (hA.eigenvalues_nonneg i)

lemma psd_sub_clipMat_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    (A - psdClipMat A).PosSemidef := by
  have hAh := hA.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hdiff : A - psdClipMat A =
      U * Matrix.diagonal (fun i => hAh.eigenvalues i - min 1 (hAh.eigenvalues i)) * star U := by
    rw [psdClipMat_eq_unitary_diag hAh]
    conv_lhs => arg 1; rw [real_spectral_decomp hAh]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> ring
  rw [hdiff]
  exact posSemidef_of_unitary_diag _ _ fun i => sub_nonneg.mpr (min_le_right _ _)

/-- **PSD Eigenvalue-Clipping Inequality (`eq:psd-clip`)**:
For ANY two symmetric PSD `n × n` real matrices `A, B` (no common eigenbasis assumed),
`tr(A B) ≥ n - tr((I_n - A)_+) - tr((I_n - B)_+)`. -/
theorem psd_eigenvalue_clipping {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (n : ℝ) - psdDeficit A - psdDeficit B ≤ (A * B).trace := by
  have h1 : (psdClipMat A * B).trace ≤ (A * B).trace := by
    have hnn := psd_trace_mul_nonneg (psd_sub_clipMat_posSemidef hA) hB
    rw [Matrix.sub_mul, Matrix.trace_sub] at hnn
    linarith
  have h2 : (psdClipMat A * psdClipMat B).trace ≤ (psdClipMat A * B).trace := by
    have hnn := psd_trace_mul_nonneg (psdClipMat_posSemidef hA) (psd_sub_clipMat_posSemidef hB)
    rw [Matrix.mul_sub, Matrix.trace_sub] at hnn
    linarith
  have h3 : (psdClipMat A * psdClipMat B).trace =
      (n : ℝ) - psdDeficit A - psdDeficit B + (psdDeficitMat A * psdDeficitMat B).trace := by
    unfold psdClipMat
    have hexp : (1 - psdDeficitMat A) * (1 - psdDeficitMat B) =
        1 - psdDeficitMat A - psdDeficitMat B + psdDeficitMat A * psdDeficitMat B := by
      noncomm_ring
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
      Fintype.card_fin, psdDeficitMat_trace hA.isHermitian, psdDeficitMat_trace hB.isHermitian]
  have h4 : 0 ≤ (psdDeficitMat A * psdDeficitMat B).trace :=
    psd_trace_mul_nonneg (psdDeficitMat_posSemidef hA.isHermitian)
      (psdDeficitMat_posSemidef hB.isHermitian)
  linarith

/-- Spectral projection properties of `psdLowProj A` used in Lemma 4.3 (`lem:cov-bound`). -/
lemma psdLowProj_properties {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    let P := psdLowProj A
    Pᵀ = P ∧
    P * P = P ∧
    (P * (1 - A)).trace = psdDeficit A ∧
    (P * A).trace ≤ (n : ℝ) := by
  intro P
  have hAh := hA.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let d : Fin n → ℝ := fun i => if hAh.eigenvalues i < 1 then (1 : ℝ) else 0
  have hP : P = U * Matrix.diagonal d * star U := by
    dsimp only [P]; unfold psdLowProj; exact dite_eq_left hAh
  have hUstar : star U = Uᵀ := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hP, hUstar, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  · rw [hP]
    have hd2 : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d := by
      ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, d]
      split_ifs <;> norm_num
    calc (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal d * star U)
        = U * Matrix.diagonal d * (star U * U) * Matrix.diagonal d * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * star U := by
          rw [unitary_star_mul_self hAh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * star U := by rw [hd2]
  · rw [hP]
    have h1A : (1 : Matrix (Fin n) (Fin n) ℝ) - A =
        U * Matrix.diagonal (fun i => 1 - hAh.eigenvalues i) * star U := by
      have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ => (1 : ℝ)) * star U := by
        rw [Matrix.diagonal_one, Matrix.mul_one, unitary_mul_star_self hAh]
      conv_lhs => rw [h1, real_spectral_decomp hAh]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> ring
    rw [h1A]
    have hprod : (U * Matrix.diagonal d * star U) *
        (U * Matrix.diagonal (fun i => 1 - hAh.eigenvalues i) * star U) =
        U * Matrix.diagonal (fun i => d i * (1 - hAh.eigenvalues i)) * star U := by
      calc _ = U * Matrix.diagonal d * (star U * U) *
              Matrix.diagonal (fun i => 1 - hAh.eigenvalues i) * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal d * Matrix.diagonal (fun i => 1 - hAh.eigenvalues i)) * star U := by
            rw [unitary_star_mul_self hAh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.diagonal_mul_diagonal]
    rw [hprod, Matrix.trace_mul_cycle, unitary_star_mul_self hAh, Matrix.one_mul,
      Matrix.trace_diagonal]
    unfold psdDeficit
    simp only [hAh, ↓reduceDIte]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [d]
    by_cases hlt : hAh.eigenvalues i < 1
    · simp only [hlt, ↓reduceIte, one_mul, max_eq_right (by linarith : 0 ≤ 1 - hAh.eigenvalues i)]
    · simp only [hlt, ↓reduceIte, zero_mul, max_eq_left (by linarith : 1 - hAh.eigenvalues i ≤ 0)]
  · rw [hP]
    conv_lhs => rw [real_spectral_decomp hAh]
    have hprod : (U * Matrix.diagonal d * star U) *
        (U * Matrix.diagonal hAh.eigenvalues * star U) =
        U * Matrix.diagonal (fun i => d i * hAh.eigenvalues i) * star U := by
      calc _ = U * Matrix.diagonal d * (star U * U) *
              Matrix.diagonal hAh.eigenvalues * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal d * Matrix.diagonal hAh.eigenvalues) * star U := by
            rw [unitary_star_mul_self hAh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.diagonal_mul_diagonal]
    rw [hprod, Matrix.trace_mul_cycle, unitary_star_mul_self hAh, Matrix.one_mul,
      Matrix.trace_diagonal]
    calc ∑ i : Fin n, d i * hAh.eigenvalues i
        ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          dsimp only [d]; split_ifs with hlt
          · linarith
          · norm_num
      _ = (n : ℝ) := by simp

/-! ### Part B: Lemma 4.2 (`lem:energy`) — Gaussian Leaf Norm, Shannon Entropy & Energy Bound -/

/-- Coordinate integrability for `stdVecMeasure n`. -/
lemma stdVec_coord_integrable {n : ℕ} (r : Fin n) :
    Integrable (fun z : Fin n → ℝ => z r) (stdVecMeasure n) := by
  have heq : (fun z : Fin n → ℝ => z r) =
      fun z => ∏ i : Fin n, (z i) ^ (if i = r then 1 else 0) := by
    funext z; rw [Finset.prod_eq_single r] <;> simp_all
  rw [heq]; exact stdVec_coord_pow_integrable _

lemma stdVec_coord_sq_integrable {n : ℕ} (r : Fin n) :
    Integrable (fun z : Fin n → ℝ => (z r) ^ 2) (stdVecMeasure n) := by
  have heq : (fun z : Fin n → ℝ => (z r) ^ 2) =
      fun z => ∏ i : Fin n, (z i) ^ (if i = r then 2 else 0) := by
    funext z; rw [Finset.prod_eq_single r] <;> simp_all
  rw [heq]; exact stdVec_coord_pow_integrable _

lemma stdVec_coord_mul_integrable {n : ℕ} (r s : Fin n) :
    Integrable (fun z : Fin n → ℝ => z r * z s) (stdVecMeasure n) := by
  have heq : (fun z : Fin n → ℝ => z r * z s) =
      fun z => ∏ i : Fin n, (z i) ^ ((if i = r then 1 else 0) + (if i = s then 1 else 0)) := by
    funext z
    simp only [pow_add, Finset.prod_mul_distrib]
    have h1 : ∏ i : Fin n, (z i) ^ (if i = r then 1 else 0) = z r := by
      rw [Finset.prod_eq_single r] <;> simp_all
    have h2 : ∏ i : Fin n, (z i) ^ (if i = s then 1 else 0) = z s := by
      rw [Finset.prod_eq_single s] <;> simp_all
    rw [h1, h2]
  rw [heq]; exact stdVec_coord_pow_integrable _

lemma stdVec_coord_integral_zero {n : ℕ} (r : Fin n) :
    ∫ z : Fin n → ℝ, z r ∂(stdVecMeasure n) = 0 := by
  have heq : (fun z : Fin n → ℝ => z r) =
      fun z => ∏ i : Fin n, (z i) ^ (if i = r then 1 else 0) := by
    funext z; rw [Finset.prod_eq_single r] <;> simp_all
  rw [heq]; unfold stdVecMeasure
  rw [integral_fintype_prod_eq_prod (E := fun _ : Fin n => ℝ)
    (f := fun i t => t ^ (if i = r then 1 else 0))]
  refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
  simp

lemma stdVec_coord_mul_integral {n : ℕ} (r s : Fin n) :
    ∫ z : Fin n → ℝ, z r * z s ∂(stdVecMeasure n) = (1 : Matrix (Fin n) (Fin n) ℝ) r s := by
  have heq : (fun z : Fin n → ℝ => z r * z s) =
      fun z => ∏ i : Fin n, (z i) ^ ((if i = r then 1 else 0) + (if i = s then 1 else 0)) := by
    funext z
    simp only [pow_add, Finset.prod_mul_distrib]
    have h1 : ∏ i : Fin n, (z i) ^ (if i = r then 1 else 0) = z r := by
      rw [Finset.prod_eq_single r] <;> simp_all
    have h2 : ∏ i : Fin n, (z i) ^ (if i = s then 1 else 0) = z s := by
      rw [Finset.prod_eq_single s] <;> simp_all
    rw [h1, h2]
  rw [heq]; unfold stdVecMeasure
  rw [integral_fintype_prod_eq_prod (E := fun _ : Fin n => ℝ)
    (f := fun i t => t ^ ((if i = r then 1 else 0) + (if i = s then 1 else 0)))]
  by_cases hrs : r = s
  · subst hrs
    rw [Matrix.one_apply_eq]
    rw [Finset.prod_eq_single r]
    · simpa using gauss_1d_second_moment
    · intro i _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ r) h
  · rw [Matrix.one_apply_ne hrs]
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    simp [hrs]

/-- Lemma 4.2 (Step 1 — Gaussian leaf-norm inequality, Section 4):
For ANY measurable set `S ⊆ (Fin n → ℝ)` with `p = P(S) > 0`,
`‖E[Z | Z ∈ S]‖² ≤ 2 log (1 / p)`. -/
theorem vecCondMean_sqNorm_le {n : ℕ} (S : Set (Fin n → ℝ))
    (_hS : MeasurableSet S) (hp : 0 < (stdVecMeasure n S).toReal) :
    sqNorm (vecCondMean S) ≤ 2 * Real.log (1 / (stdVecMeasure n S).toReal) := by
  let μ := stdVecMeasure n
  let p : ℝ := (μ S).toReal
  let v : Fin n → ℝ := vecCondMean S
  let ν : Measure (Fin n → ℝ) := (ENNReal.ofReal p⁻¹) • (μ.restrict S)
  have hμS_ne_top : μ S ≠ ⊤ := measure_ne_top μ S
  have hμS_eq : ENNReal.ofReal p = μ S := ENNReal.ofReal_toReal hμS_ne_top
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    rw [← hμS_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hp)), inv_mul_cancel₀ (ne_of_gt hp),
      ENNReal.ofReal_one]
  have hint_dot : Integrable (fun z : Fin n → ℝ => dotProduct v z) ν := by
    have h1 : Integrable (fun z : Fin n → ℝ => dotProduct v z) μ := by
      unfold dotProduct
      exact integrable_finsetSum _ fun r _ => (stdVec_coord_integrable r).const_mul (v r)
    exact h1.integrableOn.smul_measure ENNReal.ofReal_ne_top
  have hmgf := gauss_vec_mgf v
  have hint_exp : Integrable (fun z : Fin n → ℝ => Real.exp (dotProduct v z)) ν :=
    hmgf.1.integrableOn.smul_measure ENNReal.ofReal_ne_top
  -- Jensen's inequality on convex `Real.exp`:
  have hjensen : Real.exp (∫ z, dotProduct v z ∂ν) ≤ ∫ z, Real.exp (dotProduct v z) ∂ν :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hint_dot hint_exp
  -- Evaluate LHS: `∫ z, v ⬝ᵥ z ∂ν = sqNorm v`
  have hlhs : ∫ z, dotProduct v z ∂ν = sqNorm v := by
    simp only [ν, integral_smul_measure, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (le_of_lt hp))]
    unfold dotProduct sqNorm
    rw [integral_finsetSum _ fun r _ => ((stdVec_coord_integrable r).const_mul (v r)).integrableOn,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_const_mul]
    have hv_def : v r = p⁻¹ * ∫ z in S, z r ∂μ := rfl
    rw [sq, hv_def]; ring
  -- Bound RHS: `∫ z, exp(v ⬝ᵥ z) ∂ν ≤ p⁻¹ * exp(sqNorm v / 2)`
  have hrhs : ∫ z, Real.exp (dotProduct v z) ∂ν ≤ p⁻¹ * Real.exp (sqNorm v / 2) := by
    simp only [ν, integral_smul_measure, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (le_of_lt hp)), ← hmgf.2]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hp))
    exact setIntegral_le_integral hmgf.1 (Filter.Eventually.of_forall fun _ => le_of_lt (Real.exp_pos _))
  rw [hlhs] at hjensen
  have hcomb : Real.exp (sqNorm v) ≤ p⁻¹ * Real.exp (sqNorm v / 2) := le_trans hjensen hrhs
  have hlog := Real.log_le_log (Real.exp_pos _) hcomb
  rw [Real.log_exp, Real.log_mul (ne_of_gt (inv_pos.mpr hp)) (ne_of_gt (Real.exp_pos _)),
    Real.log_exp] at hlog
  rw [one_div]
  linarith

/-- Exact Shannon entropy maximum: `∑ p_i log(1 / p_i) ≤ log |ι|` for any probability vector
`p` on a nonempty finite type `ι`. -/
theorem shannon_entropy_le_log_card {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : ι, p i = 1) :
    ∑ i : ι, (if 0 < p i then p i * Real.log (1 / p i) else 0) ≤
      Real.log (Fintype.card ι) := by
  have hCpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ i : ι,
      (if 0 < p i then p i * Real.log (1 / p i) else 0) - p i * Real.log (Fintype.card ι) ≤
        (1 / (Fintype.card ι : ℝ)) - p i := by
    intro i
    by_cases hpi : 0 < p i
    · simp only [hpi, ↓reduceIte]
      have hratio : 0 < 1 / (p i * (Fintype.card ι : ℝ)) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hratio
      have hsplit : Real.log (1 / (p i * (Fintype.card ι : ℝ))) =
          Real.log (1 / p i) - Real.log (Fintype.card ι) := by
        rw [one_div, one_div, Real.log_inv, Real.log_inv,
          Real.log_mul (ne_of_gt hpi) (ne_of_gt hCpos)]; ring
      rw [hsplit] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpi)
      have hsimp : p i * (1 / (p i * (Fintype.card ι : ℝ)) - 1) =
          1 / (Fintype.card ι : ℝ) - p i := by
        field_simp [ne_of_gt hpi, ne_of_gt hCpos]
      linarith
    · have hp0 : p i = 0 := le_antisymm (not_lt.mp hpi) (hp i)
      simp only [hp0, lt_irrefl, ↓reduceIte, zero_mul, sub_zero]
      exact one_div_nonneg.mpr (le_of_lt hCpos)
  have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one_div_cancel (ne_of_gt hCpos), hsum, sub_self] at htot
  linarith

/-- Product integral on a rectangle `Set.univ.pi R` in `rowsMeasure n M` for a product of
distinct coordinate functions `(Z i r) * (Z j s)` (`i ≠ j`). -/
lemma rowsMeasure_rect_integral_cross {n M : ℕ} (R : Fin M → Set (Fin n → ℝ))
    (_hR : ∀ k, MeasurableSet (R k)) {i j : Fin M} (hij : i ≠ j) (r : Fin n) :
    ∫ Z in Set.univ.pi R, Z i r * Z j r ∂(rowsMeasure n M) =
      (rowsMeasure n M (Set.univ.pi R)).toReal *
        (vecCondMean (R i) r * vecCondMean (R j) r) := by
  let f : Fin M → (Fin n → ℝ) → ℝ := fun k z =>
    if k = i then z r else if k = j then z r else 1
  have hEq : (fun Z : Fin M → Fin n → ℝ => Z i r * Z j r) = fun Z => ∏ k : Fin M, f k (Z k) := by
    funext Z
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hji : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase _ _ hji]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, f k (Z k) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [f, hk1, hk2]
    rw [hrest, mul_one]
    simp [f, Ne.symm hij]
  rw [hEq]
  unfold rowsMeasure
  rw [Measure.restrict_pi_pi (fun _ => stdVecMeasure n) R,
    integral_fintype_prod_eq_prod (E := fun _ : Fin M => Fin n → ℝ) (f := f)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hji : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase _ _ hji]
  have hrest_int : ∏ k ∈ (Finset.univ.erase i).erase j, ∫ z in R k, f k z ∂(stdVecMeasure n) =
      ∏ k ∈ (Finset.univ.erase i).erase j, (stdVecMeasure n (R k)).toReal := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
    have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [f, hk1, hk2, Measure.real]
  rw [hrest_int, Measure.pi_pi, ENNReal.toReal_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ hji]
  have hfi : ∫ z in R i, f i z ∂(stdVecMeasure n) = ∫ z in R i, z r ∂(stdVecMeasure n) := by
    simp [f]
  have hfj : ∫ z in R j, f j z ∂(stdVecMeasure n) = ∫ z in R j, z r ∂(stdVecMeasure n) := by
    simp [f, Ne.symm hij]
  rw [hfi, hfj]
  unfold vecCondMean
  by_cases hpi : (stdVecMeasure n (R i)).toReal = 0
  · have hμi : stdVecMeasure n (R i) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hpi |>.resolve_right (measure_ne_top _ _)
    rw [hpi, zero_mul, zero_mul, Measure.restrict_eq_zero.mpr hμi]; simp
  · by_cases hpj : (stdVecMeasure n (R j)).toReal = 0
    · have hμj : stdVecMeasure n (R j) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hpj |>.resolve_right (measure_ne_top _ _)
      rw [hpj, zero_mul, mul_zero, zero_mul, Measure.restrict_eq_zero.mpr hμj]; simp
    · field_simp [hpi, hpj]

/-- Integral of `Z i r * Z j r` (`i ≠ j`) over ALL of `rowsMeasure n M` is `0`. -/
lemma rowsMeasure_integral_cross_zero {n M : ℕ} {i j : Fin M} (hij : i ≠ j) (r : Fin n) :
    ∫ Z : Fin M → Fin n → ℝ, Z i r * Z j r ∂(rowsMeasure n M) = 0 := by
  have h1 := rowsMeasure_rect_integral_cross (fun _ : Fin M => (Set.univ : Set (Fin n → ℝ)))
    (fun _ => MeasurableSet.univ) hij r
  simp only [Set.pi_univ, Measure.restrict_univ] at h1
  rw [h1]
  have h0 : vecCondMean (Set.univ : Set (Fin n → ℝ)) r = 0 := by
    unfold vecCondMean; simp [stdVec_coord_integral_zero]
  simp [h0]

lemma rowsMeasure_cross_integrable {n M : ℕ} {i j : Fin M} (hij : i ≠ j) (r : Fin n) :
    Integrable (fun Z : Fin M → Fin n → ℝ => Z i r * Z j r) (rowsMeasure n M) := by
  let f : Fin M → (Fin n → ℝ) → ℝ := fun k z =>
    if k = i then z r else if k = j then z r else 1
  have hEq : (fun Z : Fin M → Fin n → ℝ => Z i r * Z j r) = fun Z => ∏ k : Fin M, f k (Z k) := by
    funext Z
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hji : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase _ _ hji]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, f k (Z k) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [f, hk1, hk2]
    rw [hrest, mul_one]; simp [f, Ne.symm hij]
  rw [hEq]; unfold rowsMeasure
  refine Integrable.fintype_prod (f := f) fun k => ?_
  dsimp only [f]
  split_ifs
  · exact stdVec_coord_integrable r
  · exact stdVec_coord_integrable r
  · exact integrable_const 1

/-- Core unified single-block slice energy bound (fixed `G`):
For ANY finite measurable rectangle partition `Rect ℓ = Set.univ.pi (R ℓ)` of `Fin N → Fin n → ℝ`,
`∑ ℓ, p(ℓ) * ‖∑_i E[Z_i | R ℓ i]‖² ≤ 2 * log (Fintype.card ι)`. -/
lemma single_slice_partition_energy_le {n N : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (R : ι → Fin N → Set (Fin n → ℝ))
    (hRm : ∀ ℓ i, MeasurableSet (R ℓ i))
    (hdisj : Pairwise fun ℓ₁ ℓ₂ => Disjoint (Set.univ.pi (R ℓ₁)) (Set.univ.pi (R ℓ₂)))
    (hcov : (⋃ ℓ : ι, Set.univ.pi (R ℓ)) = Set.univ) :
    ∑ ℓ : ι, (rowsMeasure n N (Set.univ.pi (R ℓ))).toReal *
      sqNorm (∑ i : Fin N, vecCondMean (R ℓ i)) ≤
      2 * Real.log (Fintype.card ι) := by
  let μ := rowsMeasure n N
  let p : ι → ℝ := fun ℓ => (μ (Set.univ.pi (R ℓ))).toReal
  have hp_nn : ∀ ℓ, 0 ≤ p ℓ := fun _ => ENNReal.toReal_nonneg
  have hRect_m : ∀ ℓ, MeasurableSet (Set.univ.pi (R ℓ)) :=
    fun ℓ => MeasurableSet.univ_pi (hRm ℓ)
  have hp_sum : ∑ ℓ : ι, p ℓ = 1 := by
    have hdisj' : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint (fun ℓ => Set.univ.pi (R ℓ)) :=
      fun a _ b _ hab => hdisj hab
    have hU := measure_biUnion_finset (μ := μ) hdisj' (fun ℓ _ => hRect_m ℓ)
    have hcov' : (⋃ ℓ ∈ (Finset.univ : Finset ι), Set.univ.pi (R ℓ)) = Set.univ := by
      simpa using hcov
    rw [hcov', measure_univ] at hU
    have hto := congrArg ENNReal.toReal hU
    rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun ℓ _ => measure_ne_top _ _)] at hto
    exact hto.symm
  -- Step 1: Expand `sqNorm (∑ i, μ_i) = ∑ i, sqNorm μ_i + ∑ i ≠ j, μ_i ⬝ᵥ μ_j` and cancel cross terms!
  have hcross_zero : ∀ i j : Fin N, i ≠ j →
      ∑ ℓ : ι, p ℓ * dotProduct (vecCondMean (R ℓ i)) (vecCondMean (R ℓ j)) = 0 := by
    intro i j hij
    unfold dotProduct
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hterm : ∀ ℓ : ι, p ℓ * (vecCondMean (R ℓ i) r * vecCondMean (R ℓ j) r) =
        ∫ Z in Set.univ.pi (R ℓ), Z i r * Z j r ∂μ :=
      fun ℓ => (rowsMeasure_rect_integral_cross (R ℓ) (hRm ℓ) hij r).symm
    simp_rw [hterm]
    have hdisj' : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint (fun ℓ => Set.univ.pi (R ℓ)) :=
      fun a _ b _ hab => hdisj hab
    rw [← integral_biUnion_finset Finset.univ (fun ℓ _ => hRect_m ℓ) hdisj'
      (fun ℓ _ => (rowsMeasure_cross_integrable hij r).integrableOn)]
    have hcov' : (⋃ ℓ ∈ (Finset.univ : Finset ι), Set.univ.pi (R ℓ)) = Set.univ := by
      simpa using hcov
    rw [hcov', Measure.restrict_univ]
    exact rowsMeasure_integral_cross_zero hij r
  have hexp_sq : ∀ ℓ : ι,
      sqNorm (∑ i : Fin N, vecCondMean (R ℓ i)) =
        (∑ i : Fin N, sqNorm (vecCondMean (R ℓ i))) +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          dotProduct (vecCondMean (R ℓ i)) (vecCondMean (R ℓ j)) := by
    intro ℓ
    unfold sqNorm dotProduct
    have h1 : ∀ r : Fin n, ((∑ i : Fin N, vecCondMean (R ℓ i)) r) ^ 2 =
        (∑ i : Fin N, (vecCondMean (R ℓ i) r) ^ 2) +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          vecCondMean (R ℓ i) r * vecCondMean (R ℓ j) r := by
      intro r
      simp only [Finset.sum_apply, sq, Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
  have hdiag_eq :
      ∑ ℓ : ι, p ℓ * sqNorm (∑ i : Fin N, vecCondMean (R ℓ i)) =
        ∑ ℓ : ι, p ℓ * ∑ i : Fin N, sqNorm (vecCondMean (R ℓ i)) := by
    simp_rw [hexp_sq, mul_add, Finset.sum_add_distrib]
    suffices h0 : ∑ ℓ : ι, p ℓ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        dotProduct (vecCondMean (R ℓ i)) (vecCondMean (R ℓ j)) = 0 by linarith
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    exact hcross_zero i j (Ne.symm (Finset.mem_erase.mp hj).1)
  rw [hdiag_eq]
  -- Step 2: Apply single-row Gaussian leaf-norm bound on each leaf `ℓ` with `p ℓ > 0`!
  have hleaf_le : ∀ ℓ : ι,
      p ℓ * ∑ i : Fin N, sqNorm (vecCondMean (R ℓ i)) ≤
        if 0 < p ℓ then 2 * (p ℓ * Real.log (1 / p ℓ)) else 0 := by
    intro ℓ
    by_cases hpl : 0 < p ℓ
    · simp only [hpl, ↓reduceIte]
      have hprod : p ℓ = ∏ i : Fin N, (stdVecMeasure n (R ℓ i)).toReal := by
        dsimp only [p, μ]; unfold rowsMeasure; rw [Measure.pi_pi, ENNReal.toReal_prod]
      have hpi_pos : ∀ i : Fin N, 0 < (stdVecMeasure n (R ℓ i)).toReal := by
        intro i
        by_contra hle
        have h0 : (stdVecMeasure n (R ℓ i)).toReal = 0 :=
          le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
        have : p ℓ = 0 := by rw [hprod]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0
        linarith
      have hsum_row : ∑ i : Fin N, sqNorm (vecCondMean (R ℓ i)) ≤ 2 * Real.log (1 / p ℓ) := by
        calc ∑ i : Fin N, sqNorm (vecCondMean (R ℓ i))
            ≤ ∑ i : Fin N, 2 * Real.log (1 / (stdVecMeasure n (R ℓ i)).toReal) :=
              Finset.sum_le_sum fun i _ => vecCondMean_sqNorm_le (R ℓ i) (hRm ℓ i) (hpi_pos i)
          _ = 2 * ∑ i : Fin N, Real.log (1 / (stdVecMeasure n (R ℓ i)).toReal) := by
              rw [Finset.mul_sum]
          _ = 2 * Real.log (∏ i : Fin N, (1 / (stdVecMeasure n (R ℓ i)).toReal)) := by
              congr 1; rw [Real.log_prod fun i _ => ne_of_gt (one_div_pos.mpr (hpi_pos i))]
          _ = 2 * Real.log (1 / p ℓ) := by
              congr 2; rw [hprod, Finset.prod_div_distrib, Finset.prod_const_one]
      nlinarith
    · have hp0 : p ℓ = 0 := le_antisymm (not_lt.mp hpl) (hp_nn ℓ)
      simp [hp0]
  calc ∑ ℓ : ι, p ℓ * ∑ i : Fin N, sqNorm (vecCondMean (R ℓ i))
      ≤ ∑ ℓ : ι, (if 0 < p ℓ then 2 * (p ℓ * Real.log (1 / p ℓ)) else 0) :=
        Finset.sum_le_sum fun ℓ _ => hleaf_le ℓ
    _ = 2 * ∑ ℓ : ι, (if 0 < p ℓ then p ℓ * Real.log (1 / p ℓ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => by split_ifs <;> ring
    _ ≤ 2 * Real.log (Fintype.card ι) :=
        mul_le_mul_of_nonneg_left (shannon_entropy_le_log_card p hp_nn hp_sum) (by norm_num)

/-- Core unified two-block slice energy bound (fixed `G, H`):
For ANY finite measurable pair-of-rectangles partition `RectX ℓ ×ˢ RectY ℓ` of
`(Fin N → Fin n → ℝ) × (Fin N → Fin n → ℝ)`,
`∑ ℓ, p(ℓ) * (‖∑_i μ_{ℓ,i}‖² + ‖∑_j ν_{ℓ,j}‖²) ≤ 2 * log (Fintype.card ι)`. -/
lemma two_slice_partition_energy_le {n N : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (RX RY : ι → Fin N → Set (Fin n → ℝ))
    (hRXm : ∀ ℓ i, MeasurableSet (RX ℓ i))
    (hRYm : ∀ ℓ j, MeasurableSet (RY ℓ j))
    (hdisj : Pairwise fun ℓ₁ ℓ₂ =>
      Disjoint (Set.univ.pi (RX ℓ₁) ×ˢ Set.univ.pi (RY ℓ₁))
               (Set.univ.pi (RX ℓ₂) ×ˢ Set.univ.pi (RY ℓ₂)))
    (hcov : (⋃ ℓ : ι, Set.univ.pi (RX ℓ) ×ˢ Set.univ.pi (RY ℓ)) = Set.univ) :
    ∑ ℓ : ι, ((rowsMeasure n N).prod (rowsMeasure n N)
        (Set.univ.pi (RX ℓ) ×ˢ Set.univ.pi (RY ℓ))).toReal *
      (sqNorm (∑ i : Fin N, vecCondMean (RX ℓ i)) +
       sqNorm (∑ j : Fin N, vecCondMean (RY ℓ j))) ≤
      2 * Real.log (Fintype.card ι) := by
  -- Reduce to `single_slice_partition_energy_le` via the equivalence `Fin (N + N) ≃ Fin N ⊕ Fin N`?
  -- Wait: even simpler! Direct 30-line copy of the exact cross-term cancellation on `μ × μ`!
  let μ := rowsMeasure n N
  let μ2 := μ.prod μ
  let Rect : ι → Set ((Fin N → Fin n → ℝ) × (Fin N → Fin n → ℝ)) :=
    fun ℓ => Set.univ.pi (RX ℓ) ×ˢ Set.univ.pi (RY ℓ)
  let p : ι → ℝ := fun ℓ => (μ2 (Rect ℓ)).toReal
  have hp_nn : ∀ ℓ, 0 ≤ p ℓ := fun _ => ENNReal.toReal_nonneg
  have hRect_m : ∀ ℓ, MeasurableSet (Rect ℓ) :=
    fun ℓ => (MeasurableSet.univ_pi (hRXm ℓ)).prod (MeasurableSet.univ_pi (hRYm ℓ))
  have hp_sum : ∑ ℓ : ι, p ℓ = 1 := by
    have hdisj' : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint Rect := fun a _ b _ hab => hdisj hab
    have hU := measure_biUnion_finset (μ := μ2) hdisj' (fun ℓ _ => hRect_m ℓ)
    have hcov' : (⋃ ℓ ∈ (Finset.univ : Finset ι), Rect ℓ) = Set.univ := by simpa using hcov
    rw [hcov', measure_univ] at hU
    have hto := congrArg ENNReal.toReal hU
    rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun ℓ _ => measure_ne_top _ _)] at hto
    exact hto.symm
  have hcrossX : ∀ i j : Fin N, i ≠ j →
      ∑ ℓ : ι, p ℓ * dotProduct (vecCondMean (RX ℓ i)) (vecCondMean (RX ℓ j)) = 0 := by
    intro i j hij
    unfold dotProduct; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hterm : ∀ ℓ : ι, p ℓ * (vecCondMean (RX ℓ i) r * vecCondMean (RX ℓ j) r) =
        ∫ zw in Rect ℓ, zw.1 i r * zw.1 j r ∂μ2 := by
      intro ℓ
      dsimp only [Rect, μ2, p]
      rw [← Measure.prod_restrict]
      have hprod_int := integral_prod_mul
        (μ := μ.restrict (Set.univ.pi (RX ℓ))) (ν := μ.restrict (Set.univ.pi (RY ℓ)))
        (f := fun Z : Fin N → Fin n → ℝ => Z i r * Z j r) (g := fun _ => (1 : ℝ))
      simp only [mul_one, integral_const, Measure.restrict_apply_univ, smul_eq_mul, Measure.real] at hprod_int
      rw [hprod_int, rowsMeasure_rect_integral_cross (RX ℓ) (hRXm ℓ) hij r, Measure.prod_prod,
        ENNReal.toReal_mul]
      ring
    simp_rw [hterm]
    have hdisj' : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint Rect := fun a _ b _ hab => hdisj hab
    have hint : Integrable (fun zw : (Fin N → Fin n → ℝ) × (Fin N → Fin n → ℝ) => zw.1 i r * zw.1 j r) μ2 :=
      (rowsMeasure_cross_integrable hij r).comp_fst μ
    rw [← integral_biUnion_finset Finset.univ (fun ℓ _ => hRect_m ℓ) hdisj'
      (fun ℓ _ => hint.integrableOn)]
    have hcov' : (⋃ ℓ ∈ (Finset.univ : Finset ι), Rect ℓ) = Set.univ := by simpa using hcov
    rw [hcov', Measure.restrict_univ]
    have hproj : ∫ zw : (Fin N → Fin n → ℝ) × (Fin N → Fin n → ℝ), zw.1 i r * zw.1 j r ∂μ2 =
        ∫ Z : Fin N → Fin n → ℝ, Z i r * Z j r ∂μ := by
      dsimp only [μ2]
      simpa using integral_prod_mul (μ := μ) (ν := μ)
        (f := fun Z : Fin N → Fin n → ℝ => Z i r * Z j r) (g := fun _ => (1 : ℝ))
    rw [hproj]; exact rowsMeasure_integral_cross_zero hij r
  have hcrossY : ∀ i j : Fin N, i ≠ j →
      ∑ ℓ : ι, p ℓ * dotProduct (vecCondMean (RY ℓ i)) (vecCondMean (RY ℓ j)) = 0 := by
    intro i j hij
    unfold dotProduct; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hterm : ∀ ℓ : ι, p ℓ * (vecCondMean (RY ℓ i) r * vecCondMean (RY ℓ j) r) =
        ∫ zw in Rect ℓ, zw.2 i r * zw.2 j r ∂μ2 := by
      intro ℓ
      dsimp only [Rect, μ2, p]
      rw [← Measure.prod_restrict]
      have hprod_int := integral_prod_mul
        (μ := μ.restrict (Set.univ.pi (RX ℓ))) (ν := μ.restrict (Set.univ.pi (RY ℓ)))
        (f := fun _ => (1 : ℝ)) (g := fun W : Fin N → Fin n → ℝ => W i r * W j r)
      simp only [one_mul, integral_const, Measure.restrict_apply_univ, smul_eq_mul, Measure.real] at hprod_int
      rw [hprod_int, rowsMeasure_rect_integral_cross (RY ℓ) (hRYm ℓ) hij r, Measure.prod_prod,
        ENNReal.toReal_mul]
      ring
    simp_rw [hterm]
    have hdisj' : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint Rect := fun a _ b _ hab => hdisj hab
    have hint : Integrable (fun zw : (Fin N → Fin n → ℝ) × (Fin N → Fin n → ℝ) => zw.2 i r * zw.2 j r) μ2 :=
      (rowsMeasure_cross_integrable hij r).comp_snd μ
    rw [← integral_biUnion_finset Finset.univ (fun ℓ _ => hRect_m ℓ) hdisj'
      (fun ℓ _ => hint.integrableOn)]
    have hcov' : (⋃ ℓ ∈ (Finset.univ : Finset ι), Rect ℓ) = Set.univ := by simpa using hcov
    rw [hcov', Measure.restrict_univ]
    have hproj : ∫ zw : (Fin N → Fin n → ℝ) × (Fin N → Fin n → ℝ), zw.2 i r * zw.2 j r ∂μ2 =
        ∫ W : Fin N → Fin n → ℝ, W i r * W j r ∂μ := by
      dsimp only [μ2]
      simpa using integral_prod_mul (μ := μ) (ν := μ)
        (f := fun _ => (1 : ℝ)) (g := fun W : Fin N → Fin n → ℝ => W i r * W j r)
    rw [hproj]; exact rowsMeasure_integral_cross_zero hij r
  have hexp_sq : ∀ (v : Fin N → Fin n → ℝ),
      sqNorm (∑ i : Fin N, v i) =
        (∑ i : Fin N, sqNorm (v i)) +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, dotProduct (v i) (v j) := by
    intro v
    unfold sqNorm dotProduct
    have h1 : ∀ r : Fin n, ((∑ i : Fin N, v i) r) ^ 2 =
        (∑ i : Fin N, (v i r) ^ 2) +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, v i r * v j r := by
      intro r; simp only [Finset.sum_apply, sq, Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hdiag :
      ∑ ℓ : ι, p ℓ * (sqNorm (∑ i : Fin N, vecCondMean (RX ℓ i)) +
          sqNorm (∑ j : Fin N, vecCondMean (RY ℓ j))) =
        ∑ ℓ : ι, p ℓ * ((∑ i : Fin N, sqNorm (vecCondMean (RX ℓ i))) +
          (∑ j : Fin N, sqNorm (vecCondMean (RY ℓ j)))) := by
    simp_rw [hexp_sq, mul_add, Finset.sum_add_distrib]
    have h0X : ∑ ℓ : ι, p ℓ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        dotProduct (vecCondMean (RX ℓ i)) (vecCondMean (RX ℓ j)) = 0 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j hj => hcrossX i j (Ne.symm (Finset.mem_erase.mp hj).1)
    have h0Y : ∑ ℓ : ι, p ℓ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        dotProduct (vecCondMean (RY ℓ i)) (vecCondMean (RY ℓ j)) = 0 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j hj => hcrossY i j (Ne.symm (Finset.mem_erase.mp hj).1)
    linarith
  rw [hdiag]
  have hleaf_le : ∀ ℓ : ι,
      p ℓ * ((∑ i : Fin N, sqNorm (vecCondMean (RX ℓ i))) +
        (∑ j : Fin N, sqNorm (vecCondMean (RY ℓ j)))) ≤
        if 0 < p ℓ then 2 * (p ℓ * Real.log (1 / p ℓ)) else 0 := by
    intro ℓ
    by_cases hpl : 0 < p ℓ
    · simp only [hpl, ↓reduceIte]
      have hprod : p ℓ = (∏ i : Fin N, (stdVecMeasure n (RX ℓ i)).toReal) *
          (∏ j : Fin N, (stdVecMeasure n (RY ℓ j)).toReal) := by
        dsimp only [p, μ2, Rect, μ]; unfold rowsMeasure
        rw [Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ENNReal.toReal_mul,
          ENNReal.toReal_prod, ENNReal.toReal_prod]
      have hpx_pos : ∀ i : Fin N, 0 < (stdVecMeasure n (RX ℓ i)).toReal := by
        intro i; by_contra hle
        have h0 : (stdVecMeasure n (RX ℓ i)).toReal = 0 :=
          le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
        have : p ℓ = 0 := by
          rw [hprod, Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]
        linarith
      have hpy_pos : ∀ j : Fin N, 0 < (stdVecMeasure n (RY ℓ j)).toReal := by
        intro j; by_contra hle
        have h0 : (stdVecMeasure n (RY ℓ j)).toReal = 0 :=
          le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
        have hprod0 : ∏ k : Fin N, (stdVecMeasure n (RY ℓ k)).toReal = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) h0
        have : p ℓ = 0 := by rw [hprod, hprod0, mul_zero]
        linarith
      have hsum_row : (∑ i : Fin N, sqNorm (vecCondMean (RX ℓ i))) +
          (∑ j : Fin N, sqNorm (vecCondMean (RY ℓ j))) ≤ 2 * Real.log (1 / p ℓ) := by
        have hX := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
          vecCondMean_sqNorm_le (RX ℓ i) (hRXm ℓ i) (hpx_pos i)
        have hY := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
          vecCondMean_sqNorm_le (RY ℓ j) (hRYm ℓ j) (hpy_pos j)
        have hlX : ∑ i : Fin N, Real.log (1 / (stdVecMeasure n (RX ℓ i)).toReal) =
            Real.log (1 / ∏ i : Fin N, (stdVecMeasure n (RX ℓ i)).toReal) := by
          rw [← Real.log_prod fun i _ => ne_of_gt (one_div_pos.mpr (hpx_pos i)),
            Finset.prod_div_distrib, Finset.prod_const_one]
        have hlY : ∑ j : Fin N, Real.log (1 / (stdVecMeasure n (RY ℓ j)).toReal) =
            Real.log (1 / ∏ j : Fin N, (stdVecMeasure n (RY ℓ j)).toReal) := by
          rw [← Real.log_prod fun j _ => ne_of_gt (one_div_pos.mpr (hpy_pos j)),
            Finset.prod_div_distrib, Finset.prod_const_one]
        have hprodX_pos : 0 < ∏ i : Fin N, (stdVecMeasure n (RX ℓ i)).toReal :=
          Finset.prod_pos fun i _ => hpx_pos i
        have hprodY_pos : 0 < ∏ j : Fin N, (stdVecMeasure n (RY ℓ j)).toReal :=
          Finset.prod_pos fun j _ => hpy_pos j
        rw [← Finset.mul_sum, hlX] at hX
        rw [← Finset.mul_sum, hlY] at hY
        have hcomb_log : Real.log (1 / ∏ i, (stdVecMeasure n (RX ℓ i)).toReal) +
            Real.log (1 / ∏ j, (stdVecMeasure n (RY ℓ j)).toReal) = Real.log (1 / p ℓ) := by
          rw [← Real.log_mul (ne_of_gt (one_div_pos.mpr hprodX_pos))
            (ne_of_gt (one_div_pos.mpr hprodY_pos)), hprod]
          congr 1; ring
        linarith
      nlinarith
    · have hp0 : p ℓ = 0 := le_antisymm (not_lt.mp hpl) (hp_nn ℓ)
      simp [hp0]
  calc ∑ ℓ : ι, p ℓ * ((∑ i : Fin N, sqNorm (vecCondMean (RX ℓ i))) +
          (∑ j : Fin N, sqNorm (vecCondMean (RY ℓ j))))
      ≤ ∑ ℓ : ι, (if 0 < p ℓ then 2 * (p ℓ * Real.log (1 / p ℓ)) else 0) :=
        Finset.sum_le_sum fun ℓ _ => hleaf_le ℓ
    _ = 2 * ∑ ℓ : ι, (if 0 < p ℓ then p ℓ * Real.log (1 / p ℓ) else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    _ ≤ 2 * Real.log (Fintype.card ι) :=
        mul_le_mul_of_nonneg_left (shannon_entropy_le_log_card p hp_nn hp_sum) (by norm_num)

/-! ### Measurability, Integrability & Fubini Reduction of `blockCondRowSumMean` -/

lemma vecCondMean_shifted_measurable {n : ℕ} (lam : ℝ) (S : Set (Fin n → ℝ))
    (hS : MeasurableSet S) (r : Fin n) :
    Measurable (fun G : Fin n → ℝ => vecCondMean ((fun z => z + lam • G) ⁻¹' S) r) := by
  unfold vecCondMean
  have h1 : Measurable (fun G : Fin n → ℝ =>
      (stdVecMeasure n ((fun z => z + lam • G) ⁻¹' S)).toReal) := by
    have hm : MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) | p.2 + lam • p.1 ∈ S} :=
      (measurable_snd.add (measurable_fst.const_smul lam)) hS
    have hlint := Measurable.lintegral_prod_right' (ν := stdVecMeasure n)
      (f := Set.indicator {p : (Fin n → ℝ) × (Fin n → ℝ) | p.2 + lam • p.1 ∈ S} (fun _ => (1 : ENNReal)))
      (measurable_const.indicator hm)
    have heq : (fun G : Fin n → ℝ => (stdVecMeasure n ((fun z => z + lam • G) ⁻¹' S)).toReal) =
        fun G => (∫⁻ z, Set.indicator {p : (Fin n → ℝ) × (Fin n → ℝ) | p.2 + lam • p.1 ∈ S}
          (fun _ => (1 : ENNReal)) (G, z) ∂(stdVecMeasure n)).toReal := by
      funext G
      congr 1
      have hmG : MeasurableSet ((fun z : Fin n → ℝ => z + lam • G) ⁻¹' S) :=
        (measurable_id.add_const (lam • G)) hS
      have hind : (fun z => Set.indicator {p : (Fin n → ℝ) × (Fin n → ℝ) | p.2 + lam • p.1 ∈ S}
          (fun _ => (1 : ENNReal)) (G, z)) =
          Set.indicator ((fun z => z + lam • G) ⁻¹' S) (fun _ => (1 : ENNReal)) := by
        funext z; by_cases h : z + lam • G ∈ S <;> simp [Set.indicator, h]
      rw [hind, lintegral_indicator hmG]; simp
    rw [heq]; exact hlint.ennreal_toReal
  have h2 : Measurable (fun G : Fin n → ℝ =>
      ∫ z in (fun z => z + lam • G) ⁻¹' S, z r ∂(stdVecMeasure n)) := by
    have hm : MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) | p.2 + lam • p.1 ∈ S} :=
      (measurable_snd.add (measurable_fst.const_smul lam)) hS
    have hsm : StronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        Set.indicator {q : (Fin n → ℝ) × (Fin n → ℝ) | q.2 + lam • q.1 ∈ S} (fun q => q.2 r) p) :=
      ((measurable_pi_apply r).comp measurable_snd).stronglyMeasurable.indicator hm
    have hintm := hsm.integral_prod_right' (ν := stdVecMeasure n)
    have heq : (fun G : Fin n → ℝ => ∫ z in (fun z => z + lam • G) ⁻¹' S, z r ∂(stdVecMeasure n)) =
        fun G => ∫ z, Set.indicator {q : (Fin n → ℝ) × (Fin n → ℝ) | q.2 + lam • q.1 ∈ S}
          (fun q => q.2 r) (G, z) ∂(stdVecMeasure n) := by
      funext G
      have hmG : MeasurableSet ((fun z : Fin n → ℝ => z + lam • G) ⁻¹' S) :=
        (measurable_id.add_const (lam • G)) hS
      rw [← integral_indicator hmG]
      congr 1
    rw [heq]; exact hintm.measurable
  exact h1.inv.mul h2

lemma rowsMeasure_shifted_measurable {n N : ℕ} (lam : ℝ)
    (reg : Fin N → Set (Fin n → ℝ)) (hreg : ∀ i, MeasurableSet (reg i)) :
    Measurable (fun G : Fin n → ℝ =>
      (rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i)).toReal) := by
  have hE_meas := blockLeafEvent_measurable lam reg hreg
  have h1 := Measurable.lintegral_prod_right' (ν := rowsMeasure n N)
    (f := Set.indicator (blockLeafEvent lam reg) (fun _ => (1 : ENNReal)))
    (measurable_const.indicator hE_meas)
  have heq : (fun G : Fin n → ℝ =>
      (rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i)).toReal) =
      fun G => (∫⁻ Z, Set.indicator (blockLeafEvent lam reg) (fun _ => (1 : ENNReal)) (G, Z)
        ∂(rowsMeasure n N)).toReal := by
    funext G
    congr 1
    have hslice : Prod.mk G ⁻¹' blockLeafEvent lam reg =
        Set.univ.pi (fun i => (fun z => z + lam • G) ⁻¹' reg i) := by
      ext Z; simp [blockLeafEvent, shiftedRows, Set.mem_pi]
    rw [← hslice]
    have hind : (fun Z => Set.indicator (blockLeafEvent lam reg) (fun _ => (1 : ENNReal)) (G, Z)) =
        Set.indicator (Prod.mk G ⁻¹' blockLeafEvent lam reg) (fun _ => (1 : ENNReal)) := by
      funext Z; by_cases h : (G, Z) ∈ blockLeafEvent lam reg <;> simp [Set.indicator, h]
    rw [hind, lintegral_indicator (measurable_prodMk_left hE_meas)]; simp
  rw [heq]; exact h1.ennreal_toReal

lemma rowsMeasure_shifted_integrable {n N : ℕ} (lam : ℝ)
    (reg : Fin N → Set (Fin n → ℝ)) (hreg : ∀ i, MeasurableSet (reg i)) :
    Integrable (fun G : Fin n → ℝ =>
      (rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i)).toReal)
      (stdVecMeasure n) :=
  (integrable_const (1 : ℝ)).mono' (rowsMeasure_shifted_measurable lam reg hreg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)

lemma blockCondRowSumMean_measurable {n N : ℕ} (lam : ℝ)
    (reg : Fin N → Set (Fin n → ℝ)) (hreg : ∀ i, MeasurableSet (reg i)) (r : Fin n) :
    Measurable (fun G : Fin n → ℝ => blockCondRowSumMean lam reg G r) := by
  unfold blockCondRowSumMean
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    vecCondMean_shifted_measurable lam (reg i) (hreg i) r)

/-- Single-block integral of `‖B_G‖²` on a leaf event `blockLeafEvent lam reg` evaluates by Fubini
to `∫ G, p_G(reg) * ‖B_G(G, reg)‖² ∂(stdVecMeasure n)`. -/
lemma singleBlock_leaf_energy_fubini {n N : ℕ} (lam : ℝ)
    (reg : Fin N → Set (Fin n → ℝ)) (hreg : ∀ i, MeasurableSet (reg i)) :
    ∫ bs in blockLeafEvent lam reg,
        sqNorm (blockCondRowSumMean lam reg bs.1) ∂(singleBlockMeasure n N) =
      ∫ G, (rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i)).toReal *
        sqNorm (blockCondRowSumMean lam reg G) ∂(stdVecMeasure n) := by
  let f : (Fin n → ℝ) → ℝ := fun G => sqNorm (blockCondRowSumMean lam reg G)
  have hf_nn : ∀ G, 0 ≤ f G := fun G => sqNorm_nonneg _
  have hf_meas : Measurable f := by
    unfold f sqNorm
    exact Finset.measurable_sum _ fun r _ => (blockCondRowSumMean_measurable lam reg hreg r).pow_const 2
  have hE_meas : MeasurableSet (blockLeafEvent lam reg) := blockLeafEvent_measurable lam reg hreg
  have hslice_eq : ∀ G : Fin n → ℝ,
      Prod.mk G ⁻¹' blockLeafEvent lam reg =
        Set.univ.pi (fun i => (fun z => z + lam • G) ⁻¹' reg i) := by
    intro G; ext Z; simp [blockLeafEvent, shiftedRows, Set.mem_pi]
  -- Bound `p(G) * f G ≤ lam^2 * (N * E[∑ ‖Z_i‖² | ...])`? Even better:
  -- Use `integral_eq_lintegral_of_nonneg_ae` so we don't even need integrability BEFORE Fubini!
  have hnn1 : 0 ≤ᵐ[(singleBlockMeasure n N).restrict (blockLeafEvent lam reg)]
      fun bs : BlockState n N => f bs.1 :=
    Filter.Eventually.of_forall fun bs => hf_nn bs.1
  have hnn2 : 0 ≤ᵐ[stdVecMeasure n] fun G : Fin n → ℝ =>
      (rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i)).toReal * f G :=
    Filter.Eventually.of_forall fun G => mul_nonneg ENNReal.toReal_nonneg (hf_nn G)
  have hmeas_p := rowsMeasure_shifted_measurable lam reg hreg
  rw [integral_eq_lintegral_of_nonneg_ae hnn1 (hf_meas.comp measurable_fst).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnn2 (hmeas_p.mul hf_meas).aestronglyMeasurable]
  congr 1
  rw [← lintegral_indicator hE_meas]
  unfold singleBlockMeasure
  have hind_meas : Measurable (Set.indicator (blockLeafEvent lam reg)
      (fun a : BlockState n N => ENNReal.ofReal (f a.1))) :=
    (hf_meas.comp measurable_fst).ennreal_ofReal.indicator hE_meas
  rw [lintegral_prod _ hind_meas.aemeasurable]
  refine lintegral_congr fun G => ?_
  have hind : (fun Z => Set.indicator (blockLeafEvent lam reg)
      (fun bs : BlockState n N => ENNReal.ofReal (f bs.1)) (G, Z)) =
      Set.indicator (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i)
        (fun _ => ENNReal.ofReal (f G)) := by
    funext Z
    rw [← hslice_eq G]
    by_cases h : (G, Z) ∈ blockLeafEvent lam reg <;> simp [Set.indicator, h]
  have hmPi : MeasurableSet (Set.univ.pi fun i : Fin N => (fun z : Fin n → ℝ => z + lam • G) ⁻¹' reg i) :=
    MeasurableSet.univ_pi fun i => (measurable_id.add_const (lam • G)) (hreg i)
  rw [hind, lintegral_indicator hmPi,
    lintegral_const, Measure.restrict_apply_univ, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]

/-- Helper: `p * sqNorm (vecCondMean S)` is bounded by `∫ z in S, sqNorm z`, hence `p(G) * f(G)`
is integrable over `G` (since `sqNorm` of Gaussians has finite expectation)! -/
lemma single_row_condMean_sq_le_integral {n : ℕ} (S : Set (Fin n → ℝ))
    (hS : MeasurableSet S) :
    (stdVecMeasure n S).toReal * sqNorm (vecCondMean S) ≤
      ∫ z in S, sqNorm z ∂(stdVecMeasure n) := by
  let μ := stdVecMeasure n
  let p := (μ S).toReal
  change p * sqNorm (vecCondMean S) ≤ ∫ z in S, sqNorm z ∂μ
  by_cases hp : p = 0
  · rw [hp, zero_mul]; exact setIntegral_nonneg hS fun _ _ => sqNorm_nonneg _
  · have hp_pos : 0 < p := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
    unfold sqNorm
    rw [Finset.mul_sum, integral_finsetSum _ fun r _ => (stdVec_coord_sq_integrable r).integrableOn]
    refine Finset.sum_le_sum fun r _ => ?_
    let c := vecCondMean S r
    have h0 : 0 ≤ ∫ z in S, ((z r) ^ 2 - 2 * c * z r + c ^ 2) ∂μ :=
      setIntegral_nonneg hS fun z _ => by
        have : (z r) ^ 2 - 2 * c * z r + c ^ 2 = (z r - c) ^ 2 := by ring
        rw [this]; exact sq_nonneg _
    have hint1 := (stdVec_coord_sq_integrable r).integrableOn (s := S)
    have hint2 := ((stdVec_coord_integrable r).const_mul (2 * c)).integrableOn (s := S)
    have hint12 : IntegrableOn (fun z : Fin n → ℝ => (z r) ^ 2 - 2 * c * z r) S μ := hint1.sub hint2
    have hint3 : IntegrableOn (fun _ : Fin n → ℝ => c ^ 2) S μ := integrableOn_const (by simp)
    rw [integral_add hint12 hint3, integral_sub hint1 hint2, integral_const_mul,
      setIntegral_const, smul_eq_mul, Measure.real] at h0
    have hc_mul : ∫ z in S, z r ∂μ = p * c := by
      dsimp only [c, vecCondMean, p, μ]
      rw [mul_inv_cancel_left₀ hp]
    rw [hc_mul] at h0
    nlinarith

lemma singleBlock_leaf_energy_integrable {n N : ℕ} (lam : ℝ)
    (reg : Fin N → Set (Fin n → ℝ)) (hreg : ∀ i, MeasurableSet (reg i)) :
    Integrable (fun G : Fin n → ℝ =>
      (rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i)).toReal *
        sqNorm (blockCondRowSumMean lam reg G)) (stdVecMeasure n) := by
  have hmeas_p := rowsMeasure_shifted_measurable lam reg hreg
  have hmeas_f : Measurable (fun G : Fin n → ℝ => sqNorm (blockCondRowSumMean lam reg G)) := by
    unfold sqNorm
    exact Finset.measurable_sum _ fun r _ => (blockCondRowSumMean_measurable lam reg hreg r).pow_const 2
  refine Integrable.mono' (integrable_const (lam ^ 2 * (N : ℝ) * (N : ℝ) * (n : ℝ)))
    (hmeas_p.mul hmeas_f).aestronglyMeasurable (Filter.Eventually.of_forall fun G => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sqNorm_nonneg _))]
  unfold blockCondRowSumMean
  rw [sqNorm_smul]
  have hcs : sqNorm (∑ i : Fin N, vecCondMean ((fun z => z + lam • G) ⁻¹' reg i)) ≤
      (N : ℝ) * ∑ i : Fin N, sqNorm (vecCondMean ((fun z => z + lam • G) ⁻¹' reg i)) := by
    unfold sqNorm
    calc ∑ r : Fin n, ((∑ i : Fin N, vecCondMean ((fun z => z + lam • G) ⁻¹' reg i)) r) ^ 2
        ≤ ∑ r : Fin n, (N : ℝ) * ∑ i : Fin N, (vecCondMean ((fun z => z + lam • G) ⁻¹' reg i) r) ^ 2 := by
          refine Finset.sum_le_sum fun r _ => ?_
          simp only [Finset.sum_apply]
          have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
            (fun _ => (1 : ℝ)) (fun i => vecCondMean ((fun z => z + lam • G) ⁻¹' reg i) r)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one] at hcs1
          exact hcs1
      _ = (N : ℝ) * ∑ i : Fin N, ∑ r : Fin n, (vecCondMean ((fun z => z + lam • G) ⁻¹' reg i) r) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
  have hprod_le : ∀ i : Fin N,
      (rowsMeasure n N (Set.univ.pi fun k => (fun z => z + lam • G) ⁻¹' reg k)).toReal ≤
        (stdVecMeasure n ((fun z => z + lam • G) ⁻¹' reg i)).toReal := by
    intro i
    unfold rowsMeasure
    rw [Measure.pi_pi, ENNReal.toReal_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hrest_le : ∏ k ∈ Finset.univ.erase i,
        (stdVecMeasure n ((fun z => z + lam • G) ⁻¹' reg k)).toReal ≤ 1 := by
      have h_enn : ∏ k ∈ Finset.univ.erase i, stdVecMeasure n ((fun z => z + lam • G) ⁻¹' reg k) ≤ 1 :=
        Finset.prod_le_one fun _ _ => prob_le_one
      rw [← ENNReal.toReal_prod, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top h_enn
    nlinarith [ENNReal.toReal_nonneg (a := stdVecMeasure n ((fun z => z + lam • G) ⁻¹' reg i))]
  have hrow_int : ∀ i : Fin N,
      ∫ z in (fun z => z + lam • G) ⁻¹' reg i, sqNorm z ∂(stdVecMeasure n) ≤ (n : ℝ) := by
    intro i
    have hle : ∫ z in (fun z => z + lam • G) ⁻¹' reg i, sqNorm z ∂(stdVecMeasure n) ≤
        ∫ z : Fin n → ℝ, sqNorm z ∂(stdVecMeasure n) :=
      setIntegral_le_integral
        (integrable_finsetSum Finset.univ fun (r : Fin n) _ => stdVec_coord_sq_integrable r)
        (Filter.Eventually.of_forall fun z => sqNorm_nonneg z)
    have htot : ∫ z : Fin n → ℝ, sqNorm z ∂(stdVecMeasure n) = (n : ℝ) := by
      unfold sqNorm
      rw [integral_finsetSum _ fun r _ => stdVec_coord_sq_integrable r]
      have h1 : ∀ r : Fin n, ∫ z : Fin n → ℝ, (z r) ^ 2 ∂(stdVecMeasure n) = 1 := by
        intro r
        have := stdVec_coord_mul_integral r r
        simpa [sq] using this
      simp [h1]
    exact le_trans hle (le_of_eq htot)
  have hsum_le :
      (rowsMeasure n N (Set.univ.pi fun k => (fun z => z + lam • G) ⁻¹' reg k)).toReal *
        ∑ i : Fin N, sqNorm (vecCondMean ((fun z => z + lam • G) ⁻¹' reg i)) ≤ (N : ℝ) * (n : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ i : Fin N,
            (rowsMeasure n N (Set.univ.pi fun k => (fun z => z + lam • G) ⁻¹' reg k)).toReal *
              sqNorm (vecCondMean ((fun z => z + lam • G) ⁻¹' reg i))
        ≤ ∑ i : Fin N, (stdVecMeasure n ((fun z => z + lam • G) ⁻¹' reg i)).toReal *
            sqNorm (vecCondMean ((fun z => z + lam • G) ⁻¹' reg i)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hprod_le i) (sqNorm_nonneg _)
      _ ≤ ∑ i : Fin N, ∫ z in (fun z => z + lam • G) ⁻¹' reg i, sqNorm z ∂(stdVecMeasure n) :=
          Finset.sum_le_sum fun i _ => single_row_condMean_sq_le_integral _
            ((measurable_id.add measurable_const) (hreg i))
      _ ≤ ∑ _i : Fin N, (n : ℝ) := Finset.sum_le_sum fun i _ => hrow_int i
      _ = (N : ℝ) * (n : ℝ) := by simp
  have h1 : (rowsMeasure n N (Set.univ.pi fun k => (fun z => z + lam • G) ⁻¹' reg k)).toReal *
      (lam ^ 2 * sqNorm (∑ i : Fin N, vecCondMean ((fun z => z + lam • G) ⁻¹' reg i))) ≤
      lam ^ 2 * (N : ℝ) *
        ((rowsMeasure n N (Set.univ.pi fun k => (fun z => z + lam • G) ⁻¹' reg k)).toReal *
          ∑ i : Fin N, sqNorm (vecCondMean ((fun z => z + lam • G) ⁻¹' reg i))) := by
    have hnn := ENNReal.toReal_nonneg (a := rowsMeasure n N (Set.univ.pi fun k => (fun z => z + lam • G) ⁻¹' reg k))
    have hmul := mul_le_mul_of_nonneg_left hcs (mul_nonneg hnn (sq_nonneg lam))
    linarith
  have h2 := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (sq_nonneg lam) (Nat.cast_nonneg N))
  linarith

/-- **Lemma 4.2 (Single-Block Energy Bound)** on the real Gaussian space `singleBlockMeasure n N`:
for EVERY adaptive `SingleRowOracleAlg n N α q`,
`E[‖B_G‖²] ≤ 2 λ² q log(N + 1)`. -/
theorem lem_energy_single_block {n N q : ℕ} {α : Type} (lam : ℝ)
    (alg : SingleRowOracleAlg n N α q) :
    ∑ ℓ : SingleBlockLeaf N q,
      ∫ bs in blockLeafEvent lam (singleLeafRegion alg ℓ),
        sqNorm (blockCondRowSumMean lam (singleLeafRegion alg ℓ) bs.1)
        ∂(singleBlockMeasure n N) ≤
      2 * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1) := by
  have hfub : ∀ ℓ : SingleBlockLeaf N q,
      ∫ bs in blockLeafEvent lam (singleLeafRegion alg ℓ),
        sqNorm (blockCondRowSumMean lam (singleLeafRegion alg ℓ) bs.1)
        ∂(singleBlockMeasure n N) =
      ∫ G, (rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' singleLeafRegion alg ℓ i)).toReal *
        sqNorm (blockCondRowSumMean lam (singleLeafRegion alg ℓ) G) ∂(stdVecMeasure n) :=
    fun ℓ => singleBlock_leaf_energy_fubini lam (singleLeafRegion alg ℓ) (singleLeafRegion_measurable alg ℓ)
  simp_rw [hfub]
  rw [← integral_finsetSum _ fun ℓ _ =>
    singleBlock_leaf_energy_integrable lam (singleLeafRegion alg ℓ) (singleLeafRegion_measurable alg ℓ)]
  have hpt : ∀ G : Fin n → ℝ,
      ∑ ℓ : SingleBlockLeaf N q,
        (rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' singleLeafRegion alg ℓ i)).toReal *
          sqNorm (blockCondRowSumMean lam (singleLeafRegion alg ℓ) G) ≤
        2 * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1) := by
    intro G
    let R : SingleBlockLeaf N q → Fin N → Set (Fin n → ℝ) :=
      fun ℓ i => (fun z => z + lam • G) ⁻¹' singleLeafRegion alg ℓ i
    have hRm : ∀ ℓ i, MeasurableSet (R ℓ i) :=
      fun ℓ i => (measurable_id.add measurable_const) (singleLeafRegion_measurable alg ℓ i)
    have hdisj : Pairwise fun ℓ₁ ℓ₂ => Disjoint (Set.univ.pi (R ℓ₁)) (Set.univ.pi (R ℓ₂)) := by
      intro ℓ₁ ℓ₂ hne
      rw [Set.disjoint_left]
      intro Z h1 h2
      have e1 : (G, Z) ∈ blockLeafEvent lam (singleLeafRegion alg ℓ₁) := by
        intro i; exact h1 i (Set.mem_univ i)
      have e2 : (G, Z) ∈ blockLeafEvent lam (singleLeafRegion alg ℓ₂) := by
        intro i; exact h2 i (Set.mem_univ i)
      exact Set.disjoint_left.mp (singleBlockLeafEvent_pairwiseDisjoint lam alg hne) e1 e2
    have hcov : (⋃ ℓ : SingleBlockLeaf N q, Set.univ.pi (R ℓ)) = Set.univ := by
      ext Z
      simp only [Set.mem_iUnion, Set.mem_pi, Set.mem_univ, forall_true_left, iff_true]
      have hmem : (G, Z) ∈ ⋃ ℓ : SingleBlockLeaf N q, blockLeafEvent lam (singleLeafRegion alg ℓ) := by
        rw [singleBlockLeafEvent_iUnion_univ]; trivial
      rcases Set.mem_iUnion.mp hmem with ⟨ℓ, hℓ⟩
      exact ⟨ℓ, hℓ⟩
    have hslice := single_slice_partition_energy_le R hRm hdisj hcov
    have hcard : Real.log (Fintype.card (SingleBlockLeaf N q)) = (q : ℝ) * Real.log ((N : ℝ) + 1) := by
      simp only [SingleBlockLeaf, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add,
        Nat.cast_one, Real.log_pow]
    have hscale : ∀ ℓ : SingleBlockLeaf N q,
        sqNorm (blockCondRowSumMean lam (singleLeafRegion alg ℓ) G) =
          lam ^ 2 * sqNorm (∑ i : Fin N, vecCondMean (R ℓ i)) := by
      intro ℓ; unfold blockCondRowSumMean; exact sqNorm_smul lam _
    simp_rw [hscale, ← mul_assoc, mul_comm _ (lam ^ 2), mul_assoc, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left hslice (sq_nonneg lam)
    rw [hcard] at this
    linarith
  have hsum_int : Integrable (fun G => ∑ ℓ : SingleBlockLeaf N q,
      (rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' singleLeafRegion alg ℓ i)).toReal *
        sqNorm (blockCondRowSumMean lam (singleLeafRegion alg ℓ) G)) (stdVecMeasure n) :=
    integrable_finsetSum _ fun ℓ _ =>
      singleBlock_leaf_energy_integrable lam (singleLeafRegion alg ℓ) (singleLeafRegion_measurable alg ℓ)
  calc ∫ G, ∑ ℓ : SingleBlockLeaf N q,
          (rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' singleLeafRegion alg ℓ i)).toReal *
            sqNorm (blockCondRowSumMean lam (singleLeafRegion alg ℓ) G) ∂(stdVecMeasure n)
      ≤ ∫ _G, (2 * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1)) ∂(stdVecMeasure n) :=
        integral_mono hsum_int (integrable_const _) hpt
    _ = 2 * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1) := by simp

/-- **Lemma 4.2 (Full Two-Block Energy Bound)** on the real Gaussian space `twoBlockMeasure n N`:
for EVERY adaptive `RowOracleAlg n N α q`,
`E[‖B_G‖² + ‖B_H‖²] ≤ 4 λ² q log(N + 1)`. -/
theorem lem_energy_two_block {n N q : ℕ} {α : Type} (lam : ℝ)
    (alg : RowOracleAlg n N α q) :
    ∑ ℓ : TwoBlockLeaf N q,
      ∫ st in twoBlockLeafEvent lam alg ℓ,
        (sqNorm (blockCondRowSumMean lam (leafRegionX alg ℓ) st.1.1) +
         sqNorm (blockCondRowSumMean lam (leafRegionY alg ℓ) st.2.1))
        ∂(twoBlockMeasure n N) ≤
      4 * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1) := by
  -- For each leaf `ℓ`, `twoBlockLeafEvent = EX ×ˢ EY`, so the integral splits by Fubini onto
  -- `(stdVecMeasure n).prod (stdVecMeasure n)` with weight `(rows × rows)(RectX(G) ×ˢ RectY(H))`!
  have hleaf_fub : ∀ ℓ : TwoBlockLeaf N q,
      ∫ st in twoBlockLeafEvent lam alg ℓ,
        (sqNorm (blockCondRowSumMean lam (leafRegionX alg ℓ) st.1.1) +
         sqNorm (blockCondRowSumMean lam (leafRegionY alg ℓ) st.2.1))
        ∂(twoBlockMeasure n N) =
      ∫ gh : (Fin n → ℝ) × (Fin n → ℝ),
        ((rowsMeasure n N).prod (rowsMeasure n N)
          (Set.univ.pi (fun i => (fun z => z + lam • gh.1) ⁻¹' leafRegionX alg ℓ i) ×ˢ
           Set.univ.pi (fun j => (fun w => w + lam • gh.2) ⁻¹' leafRegionY alg ℓ j))).toReal *
        (sqNorm (blockCondRowSumMean lam (leafRegionX alg ℓ) gh.1) +
         sqNorm (blockCondRowSumMean lam (leafRegionY alg ℓ) gh.2))
        ∂((stdVecMeasure n).prod (stdVecMeasure n)) := by
    intro ℓ
    let regX := leafRegionX alg ℓ
    let regY := leafRegionY alg ℓ
    have hRXm := leafRegionX_measurable alg ℓ
    have hRYm := leafRegionY_measurable alg ℓ
    let EX := blockLeafEvent lam regX
    let EY := blockLeafEvent lam regY
    have hEXm := blockLeafEvent_measurable lam regX hRXm
    have hEYm := blockLeafEvent_measurable lam regY hRYm
    have hprod_res := twoBlockMeasure_restrict_leaf lam alg ℓ
    let fX : (Fin n → ℝ) → ℝ := fun G => sqNorm (blockCondRowSumMean lam regX G)
    let fY : (Fin n → ℝ) → ℝ := fun H => sqNorm (blockCondRowSumMean lam regY H)
    have hIntX_fub : ∫ bs in EX, fX bs.1 ∂(singleBlockMeasure n N) =
        ∫ G, (rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' regX i)).toReal *
          fX G ∂(stdVecMeasure n) := singleBlock_leaf_energy_fubini lam regX hRXm
    have hIntY_fub : ∫ bs in EY, fY bs.1 ∂(singleBlockMeasure n N) =
        ∫ H, (rowsMeasure n N (Set.univ.pi fun j => (fun w => w + lam • H) ⁻¹' regY j)).toReal *
          fY H ∂(stdVecMeasure n) := singleBlock_leaf_energy_fubini lam regY hRYm
    have hp_fub_gen : ∀ (reg : Fin N → Set (Fin n → ℝ)), (∀ i, MeasurableSet (reg i)) →
        (singleBlockMeasure n N (blockLeafEvent lam reg)).toReal =
          ∫ G, (rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i)).toReal
            ∂(stdVecMeasure n) := by
      intro reg hrm
      have hEm := blockLeafEvent_measurable lam reg hrm
      have hp_eq : singleBlockMeasure n N (blockLeafEvent lam reg) =
          ∫⁻ G, rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i)
            ∂(stdVecMeasure n) := by
        unfold singleBlockMeasure
        rw [Measure.prod_apply hEm]
        refine lintegral_congr fun G => ?_
        congr 1; ext Z; simp [blockLeafEvent, shiftedRows, Set.mem_pi]
      have hmeas_p := rowsMeasure_shifted_measurable lam reg hrm
      rw [hp_eq, integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hmeas_p.aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun G => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have hpX_fub : (singleBlockMeasure n N EX).toReal =
        ∫ G, (rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' regX i)).toReal
          ∂(stdVecMeasure n) := hp_fub_gen regX hRXm
    have hpY_fub : (singleBlockMeasure n N EY).toReal =
        ∫ H, (rowsMeasure n N (Set.univ.pi fun j => (fun w => w + lam • H) ⁻¹' regY j)).toReal
          ∂(stdVecMeasure n) := hp_fub_gen regY hRYm
    -- Integrability of `fX st.1.1` on `EX` and `fY st.2.1` on `EY`:
    have hint_on_gen : ∀ (reg : Fin N → Set (Fin n → ℝ)), (∀ i, MeasurableSet (reg i)) →
        Integrable (fun bs : BlockState n N => sqNorm (blockCondRowSumMean lam reg bs.1))
          ((singleBlockMeasure n N).restrict (blockLeafEvent lam reg)) := by
      intro reg hrm
      let E := blockLeafEvent lam reg
      have hEm := blockLeafEvent_measurable lam reg hrm
      let f : (Fin n → ℝ) → ℝ := fun G => sqNorm (blockCondRowSumMean lam reg G)
      have hfm : Measurable f := by
        unfold f sqNorm
        exact Finset.measurable_sum _ fun r _ => (blockCondRowSumMean_measurable lam reg hrm r).pow_const 2
      have hnn : 0 ≤ᵐ[(singleBlockMeasure n N).restrict E] fun bs : BlockState n N => f bs.1 :=
        Filter.Eventually.of_forall fun bs => sqNorm_nonneg (blockCondRowSumMean lam reg bs.1)
      refine ⟨(hfm.comp measurable_fst).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hnn]
      have h2 := singleBlock_leaf_energy_integrable lam reg hrm
      have hlint : ∫⁻ bs in E, ENNReal.ofReal (f bs.1) ∂(singleBlockMeasure n N) =
          ∫⁻ G, ENNReal.ofReal ((rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i)).toReal * f G)
            ∂(stdVecMeasure n) := by
        rw [← lintegral_indicator hEm]
        unfold singleBlockMeasure
        have hind_m : Measurable (Set.indicator E (fun bs : BlockState n N => ENNReal.ofReal (f bs.1))) :=
          (hfm.comp measurable_fst).ennreal_ofReal.indicator hEm
        rw [lintegral_prod _ hind_m.aemeasurable]
        refine lintegral_congr fun G => ?_
        have hslice : Prod.mk G ⁻¹' E = Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i := by
          ext Z; simp [E, blockLeafEvent, shiftedRows, Set.mem_pi]
        have hind : (fun Z => Set.indicator E (fun bs : BlockState n N => ENNReal.ofReal (f bs.1)) (G, Z)) =
            Set.indicator (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i)
              (fun _ => ENNReal.ofReal (f G)) := by
          funext Z; rw [← hslice]; by_cases h : (G, Z) ∈ E <;> simp [Set.indicator, h]
        have hmPi : MeasurableSet (Set.univ.pi fun i : Fin N => (fun z : Fin n → ℝ => z + lam • G) ⁻¹' reg i) :=
          MeasurableSet.univ_pi fun i => (measurable_id.add_const (lam • G)) (hrm i)
        rw [hind, lintegral_indicator hmPi,
          lintegral_const, Measure.restrict_apply_univ, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]
      rw [hlint]
      exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ =>
        mul_nonneg ENNReal.toReal_nonneg (sqNorm_nonneg _))).mp h2.2
    have hintX_EX : Integrable (fun bs : BlockState n N => fX bs.1) ((singleBlockMeasure n N).restrict EX) :=
      hint_on_gen regX hRXm
    have hintY_EY : Integrable (fun bs : BlockState n N => fY bs.1) ((singleBlockMeasure n N).restrict EY) :=
      hint_on_gen regY hRYm
    -- Now equate LHS and RHS directly via product integral factorization!
    rw [hprod_res, integral_add (hintX_EX.comp_fst ((singleBlockMeasure n N).restrict EY))
      (hintY_EY.comp_snd ((singleBlockMeasure n N).restrict EX))]
    have hL1 : ∫ st, fX st.1.1 ∂(((singleBlockMeasure n N).restrict EX).prod ((singleBlockMeasure n N).restrict EY)) =
        (∫ bs in EX, fX bs.1 ∂(singleBlockMeasure n N)) * (singleBlockMeasure n N EY).toReal := by
      have := integral_prod_mul (μ := (singleBlockMeasure n N).restrict EX)
        (ν := (singleBlockMeasure n N).restrict EY)
        (f := fun bs : BlockState n N => fX bs.1) (g := fun _ => (1 : ℝ))
      simpa [Measure.real] using this
    have hL2 : ∫ st, fY st.2.1 ∂(((singleBlockMeasure n N).restrict EX).prod ((singleBlockMeasure n N).restrict EY)) =
        (singleBlockMeasure n N EX).toReal * (∫ bs in EY, fY bs.1 ∂(singleBlockMeasure n N)) := by
      have := integral_prod_mul (μ := (singleBlockMeasure n N).restrict EX)
        (ν := (singleBlockMeasure n N).restrict EY)
        (f := fun _ => (1 : ℝ)) (g := fun bs : BlockState n N => fY bs.1)
      simpa [Measure.real] using this
    rw [hL1, hL2, hIntX_fub, hIntY_fub, hpX_fub, hpY_fub]
    have hpX_int := rowsMeasure_shifted_integrable lam regX hRXm
    have hpY_int := rowsMeasure_shifted_integrable lam regY hRYm
    have hR1 : (∫ G, (rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' regX i)).toReal *
          fX G ∂(stdVecMeasure n)) *
        (∫ H, (rowsMeasure n N (Set.univ.pi fun j => (fun w => w + lam • H) ⁻¹' regY j)).toReal
          ∂(stdVecMeasure n)) =
        ∫ gh : (Fin n → ℝ) × (Fin n → ℝ),
          ((rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • gh.1) ⁻¹' regX i)).toReal *
           (rowsMeasure n N (Set.univ.pi fun j => (fun w => w + lam • gh.2) ⁻¹' regY j)).toReal) *
            fX gh.1 ∂((stdVecMeasure n).prod (stdVecMeasure n)) := by
      rw [← integral_prod_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun gh => by ring)
    have hR2 : (∫ G, (rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' regX i)).toReal
          ∂(stdVecMeasure n)) *
        (∫ H, (rowsMeasure n N (Set.univ.pi fun j => (fun w => w + lam • H) ⁻¹' regY j)).toReal *
          fY H ∂(stdVecMeasure n)) =
        ∫ gh : (Fin n → ℝ) × (Fin n → ℝ),
          ((rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • gh.1) ⁻¹' regX i)).toReal *
           (rowsMeasure n N (Set.univ.pi fun j => (fun w => w + lam • gh.2) ⁻¹' regY j)).toReal) *
            fY gh.2 ∂((stdVecMeasure n).prod (stdVecMeasure n)) := by
      rw [← integral_prod_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun gh => by ring)
    have hint1 : Integrable (fun gh : (Fin n → ℝ) × (Fin n → ℝ) =>
        ((rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • gh.1) ⁻¹' regX i)).toReal *
         (rowsMeasure n N (Set.univ.pi fun j => (fun w => w + lam • gh.2) ⁻¹' regY j)).toReal) *
          fX gh.1) ((stdVecMeasure n).prod (stdVecMeasure n)) := by
      have h := (singleBlock_leaf_energy_integrable lam regX hRXm).mul_prod hpY_int
      exact h.congr (Filter.Eventually.of_forall fun gh => by ring)
    have hint2 : Integrable (fun gh : (Fin n → ℝ) × (Fin n → ℝ) =>
        ((rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • gh.1) ⁻¹' regX i)).toReal *
         (rowsMeasure n N (Set.univ.pi fun j => (fun w => w + lam • gh.2) ⁻¹' regY j)).toReal) *
          fY gh.2) ((stdVecMeasure n).prod (stdVecMeasure n)) := by
      have h := hpX_int.mul_prod (singleBlock_leaf_energy_integrable lam regY hRYm)
      exact h.congr (Filter.Eventually.of_forall fun gh => by ring)
    rw [hR1, hR2, ← integral_add hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun gh => ?_)
    dsimp only
    rw [Measure.prod_prod, ENNReal.toReal_mul]; ring
  simp_rw [hleaf_fub]
  have hint_leaf : ∀ ℓ : TwoBlockLeaf N q,
      Integrable (fun gh : (Fin n → ℝ) × (Fin n → ℝ) =>
        ((rowsMeasure n N).prod (rowsMeasure n N)
          (Set.univ.pi (fun i => (fun z => z + lam • gh.1) ⁻¹' leafRegionX alg ℓ i) ×ˢ
           Set.univ.pi (fun j => (fun w => w + lam • gh.2) ⁻¹' leafRegionY alg ℓ j))).toReal *
        (sqNorm (blockCondRowSumMean lam (leafRegionX alg ℓ) gh.1) +
         sqNorm (blockCondRowSumMean lam (leafRegionY alg ℓ) gh.2)))
        ((stdVecMeasure n).prod (stdVecMeasure n)) := by
    intro ℓ
    let regX := leafRegionX alg ℓ
    let regY := leafRegionY alg ℓ
    have hRXm := leafRegionX_measurable alg ℓ
    have hRYm := leafRegionY_measurable alg ℓ
    have hpX_int := rowsMeasure_shifted_integrable lam regX hRXm
    have hpY_int := rowsMeasure_shifted_integrable lam regY hRYm
    have h1 := (singleBlock_leaf_energy_integrable lam regX hRXm).mul_prod hpY_int
    have h2 := hpX_int.mul_prod (singleBlock_leaf_energy_integrable lam regY hRYm)
    exact (h1.add h2).congr (Filter.Eventually.of_forall fun gh => by
      dsimp only [Pi.add_apply, regX, regY]
      rw [Measure.prod_prod, ENNReal.toReal_mul]; ring)
  rw [← integral_finsetSum _ fun ℓ _ => hint_leaf ℓ]
  have hpt : ∀ gh : (Fin n → ℝ) × (Fin n → ℝ),
      ∑ ℓ : TwoBlockLeaf N q,
        ((rowsMeasure n N).prod (rowsMeasure n N)
          (Set.univ.pi (fun i => (fun z => z + lam • gh.1) ⁻¹' leafRegionX alg ℓ i) ×ˢ
           Set.univ.pi (fun j => (fun w => w + lam • gh.2) ⁻¹' leafRegionY alg ℓ j))).toReal *
        (sqNorm (blockCondRowSumMean lam (leafRegionX alg ℓ) gh.1) +
         sqNorm (blockCondRowSumMean lam (leafRegionY alg ℓ) gh.2)) ≤
      4 * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1) := by
    intro gh
    let RX : TwoBlockLeaf N q → Fin N → Set (Fin n → ℝ) :=
      fun ℓ i => (fun z => z + lam • gh.1) ⁻¹' leafRegionX alg ℓ i
    let RY : TwoBlockLeaf N q → Fin N → Set (Fin n → ℝ) :=
      fun ℓ j => (fun w => w + lam • gh.2) ⁻¹' leafRegionY alg ℓ j
    have hRXm : ∀ ℓ i, MeasurableSet (RX ℓ i) :=
      fun ℓ i => (measurable_id.add measurable_const) (leafRegionX_measurable alg ℓ i)
    have hRYm : ∀ ℓ j, MeasurableSet (RY ℓ j) :=
      fun ℓ j => (measurable_id.add measurable_const) (leafRegionY_measurable alg ℓ j)
    have hdisj : Pairwise fun ℓ₁ ℓ₂ =>
        Disjoint (Set.univ.pi (RX ℓ₁) ×ˢ Set.univ.pi (RY ℓ₁))
                 (Set.univ.pi (RX ℓ₂) ×ˢ Set.univ.pi (RY ℓ₂)) := by
      intro ℓ₁ ℓ₂ hne
      rw [Set.disjoint_left]
      rintro ⟨Z, W⟩ ⟨h1X, h1Y⟩ ⟨h2X, h2Y⟩
      have e1 : ((gh.1, Z), (gh.2, W)) ∈ twoBlockLeafEvent lam alg ℓ₁ := by
        rw [twoBlockLeafEvent_eq_prod]
        exact ⟨fun i => h1X i (Set.mem_univ i), fun j => h1Y j (Set.mem_univ j)⟩
      have e2 : ((gh.1, Z), (gh.2, W)) ∈ twoBlockLeafEvent lam alg ℓ₂ := by
        rw [twoBlockLeafEvent_eq_prod]
        exact ⟨fun i => h2X i (Set.mem_univ i), fun j => h2Y j (Set.mem_univ j)⟩
      exact Set.disjoint_left.mp (twoBlockLeafEvent_pairwiseDisjoint lam alg hne) e1 e2
    have hcov : (⋃ ℓ : TwoBlockLeaf N q, Set.univ.pi (RX ℓ) ×ˢ Set.univ.pi (RY ℓ)) = Set.univ := by
      ext ⟨Z, W⟩
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left, iff_true]
      have hmem : ((gh.1, Z), (gh.2, W)) ∈ ⋃ ℓ : TwoBlockLeaf N q, twoBlockLeafEvent lam alg ℓ := by
        rw [twoBlockLeafEvent_iUnion_univ]; trivial
      rcases Set.mem_iUnion.mp hmem with ⟨ℓ, hℓ⟩
      rw [twoBlockLeafEvent_eq_prod] at hℓ
      exact ⟨ℓ, hℓ.1, hℓ.2⟩
    have hslice := two_slice_partition_energy_le RX RY hRXm hRYm hdisj hcov
    have hcard : Real.log (Fintype.card (TwoBlockLeaf N q)) = 2 * (q : ℝ) * Real.log ((N : ℝ) + 1) := by
      simp only [TwoBlockLeaf, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
      rw [show ((N + 1) * (N + 1)) ^ q = (N + 1) ^ (2 * q) by
        rw [← sq, ← pow_mul, mul_comm]]
      simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    have hscale : ∀ ℓ : TwoBlockLeaf N q,
        sqNorm (blockCondRowSumMean lam (leafRegionX alg ℓ) gh.1) +
        sqNorm (blockCondRowSumMean lam (leafRegionY alg ℓ) gh.2) =
        lam ^ 2 * (sqNorm (∑ i : Fin N, vecCondMean (RX ℓ i)) +
          sqNorm (∑ j : Fin N, vecCondMean (RY ℓ j))) := by
      intro ℓ; unfold blockCondRowSumMean; rw [sqNorm_smul, sqNorm_smul, ← mul_add]
    simp_rw [hscale, ← mul_assoc, mul_comm _ (lam ^ 2), mul_assoc, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left hslice (sq_nonneg lam)
    rw [hcard] at this
    linarith
  have hsum_int : Integrable (fun gh : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∑ ℓ : TwoBlockLeaf N q,
        ((rowsMeasure n N).prod (rowsMeasure n N)
          (Set.univ.pi (fun i => (fun z => z + lam • gh.1) ⁻¹' leafRegionX alg ℓ i) ×ˢ
           Set.univ.pi (fun j => (fun w => w + lam • gh.2) ⁻¹' leafRegionY alg ℓ j))).toReal *
        (sqNorm (blockCondRowSumMean lam (leafRegionX alg ℓ) gh.1) +
         sqNorm (blockCondRowSumMean lam (leafRegionY alg ℓ) gh.2)))
      ((stdVecMeasure n).prod (stdVecMeasure n)) :=
    integrable_finsetSum _ fun ℓ _ => hint_leaf ℓ
  exact le_trans (integral_mono hsum_int (integrable_const _) hpt) (by simp)

end SuperquadVolLB
