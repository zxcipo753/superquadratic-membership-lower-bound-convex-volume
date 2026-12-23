module

public import SuperquadVolLB.Defs
public import SuperquadVolLB.SpecDefs
public import SuperquadVolLB.SpecGate
public import SuperquadVolLB.GaussianAndGeometry
public import SuperquadVolLB.PSDAndEnergy
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# SuperquadVolLB.EllipsoidAndVolumeStat

Section 3 components of `M2_21 v1.1.0`:
- **Lemma 3.1 (geometry part, `lemEllipsoidGeometryAndVolumeStmt`)**: For `‖w‖ < 1`, positive
  definiteness and determinant `det(I_n - w wᵀ) = 1 - ‖w‖²`, quadratic ellipsoid representation
  of `shiftedEllipsoid w`, and Lebesgue volume
  `volume (shiftedEllipsoid w) = (1 - ‖w‖²)^{-(n+1)/2} * volume (eucBall n 1)`.
- **Lemma 3.1 (angular/tilting part, `lemAngularDerivAndTiltingStmt`)**: One-variable
  derivative and monotonicity of `ellipsoidWeight`, general monotone tilting bound for antitone
  weights, and the abstract weighted-ratio lower bound `(n + 1) / (4 b²)` (spherical-integral
  differentiation for the random polytope remains analytic in `main.tex`).
- **Lemma 3.2 ingredients (`lemVarianceCoreToolsStmt`)**: Mixed-derivative double integral
  identity, binomial perturbation `|(1 + η)^N - 1| ≤ 2 N |η|` for `N |η| ≤ 1/2`, log margin
  `log(202/180) < (1/2) log(4/3)`, and Gaussian cone tail `≤ 2 (3/4)^{(n-1)/2}`
  (random-polytope relative variance assembly remains analytic in `main.tex`).
- **Proposition 3.3 stability (`propInverseReductionStmt`)**: Log-linearization
  `|log(1+x)| ≤ 2|x|` for `|x| ≤ 1/2` and deterministic monotone inversion stability
  `|volumeToNormStat n alpha f Vhat - R| ≤ (3/64) √n < √n / 8`.
-/

namespace SuperquadVolLB

open scoped BigOperators Matrix Pointwise
open MeasureTheory ProbabilityTheory SuperquadVolLB.SpecDefs SuperquadVolLB.SpecGate

/-! ### Part A: Lemma 3.1a — Shifted Ellipsoid Geometry & Exact Lebesgue Volume -/

theorem lem_ellipsoid_geometry_and_volume : lemEllipsoidGeometryAndVolumeStmt := by
  intro n w hw B c
  have hsq_lt : sqNorm w < 1 := by
    have h1 : (eucNorm w) ^ 2 < 1 ^ 2 := by nlinarith [eucNorm_nonneg w]
    rwa [eucNorm_sq, one_pow] at h1
  have h1mw_pos : 0 < 1 - sqNorm w := by linarith
  have hc_pos : 0 < c := inv_pos.mpr h1mw_pos
  -- Quadratic form identity: `x ⬝ᵥ (B *ᵥ x) = ‖x‖² - (w ⬝ᵥ x)²`
  have hBmul : ∀ x : Fin n → ℝ, B.mulVec x = x - (dotProduct w x) • w := by
    intro x
    dsimp only [B]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, outerProd, dotProduct]
    rw [Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hBquad : ∀ x : Fin n → ℝ, dotProduct x (B.mulVec x) = sqNorm x - (dotProduct w x) ^ 2 := by
    intro x
    rw [hBmul, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm x w]
    have hxx : dotProduct x x = sqNorm x := Finset.sum_congr rfl fun i _ => by ring
    rw [hxx, sq]
  have hBherm : B.IsHermitian := by
    ext i j
    simp [B, outerProd, mul_comm, Matrix.one_apply, eq_comm]
  have hBposdef : B.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hBherm, fun x hx => ?_⟩
    simp only [star_trivial, hBquad]
    have hx_pos : 0 < sqNorm x := by
      have hne : eucNorm x ≠ 0 := mt (eucNorm_eq_zero_iff x).mp hx
      have hpos : 0 < eucNorm x := lt_of_le_of_ne (eucNorm_nonneg x) (Ne.symm hne)
      rw [← eucNorm_sq]; exact sq_pos_of_pos hpos
    have hcs : (dotProduct w x) ^ 2 ≤ sqNorm w * sqNorm x := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (dotProduct_le_eucNorm_mul w x) 2
      rwa [sq_abs, mul_pow, eucNorm_sq, eucNorm_sq] at h
    nlinarith
  have hBdet : B.det = 1 - sqNorm w := by
    let U : Matrix (Fin n) (Fin 1) ℝ := fun i _ => -w i
    let V : Matrix (Fin 1) (Fin n) ℝ := fun _ j => w j
    have hBeq : B = 1 + U * V := by
      ext i j
      rw [Matrix.add_apply, Matrix.mul_apply]
      simp only [B, U, V, Matrix.sub_apply, outerProd, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      ring
    rw [hBeq, Matrix.det_one_add_mul_comm, Matrix.det_unique, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.mul_apply]
    dsimp only [V, U]
    have hsum : ∑ i : Fin n, w i * (-w i) = -sqNorm w := by
      unfold sqNorm; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]; ring
  -- Algebraic identity `(y + c w)ᵀ B (y + c w) - c = ‖y‖² - (1 - wᵀ y)²`
  have hshift_quad : ∀ y : Fin n → ℝ,
      dotProduct (y + c • w) (B.mulVec (y + c • w)) - c =
        sqNorm y - (1 - dotProduct w y) ^ 2 := by
    intro y
    have hBcw : B.mulVec (c • w) = w := by
      rw [hBmul, dotProduct_smul, smul_eq_mul]
      have hww : dotProduct w w = sqNorm w := Finset.sum_congr rfl fun i _ => by ring
      rw [hww, ← sub_smul]
      have hc1 : c - c * sqNorm w = 1 := by
        dsimp only [c]; field_simp [ne_of_gt h1mw_pos]
      rw [hc1, one_smul]
    have h1 : B.mulVec (y + c • w) = B.mulVec y + w := by
      rw [Matrix.mulVec_add, hBcw]
    rw [h1, add_dotProduct, dotProduct_add, dotProduct_add, hBquad y]
    have hcwy : dotProduct (c • w) (B.mulVec y) = dotProduct w y := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        ← Matrix.conjTranspose_eq_transpose_of_trivial, hBherm.eq, hBcw]
    have hcww : dotProduct (c • w) w = c - 1 := by
      rw [smul_dotProduct, smul_eq_mul]
      have hww : dotProduct w w = sqNorm w := Finset.sum_congr rfl fun i _ => by ring
      rw [hww]
      dsimp only [c]; field_simp [ne_of_gt h1mw_pos]; ring
    have hyw : dotProduct y w = dotProduct w y := dotProduct_comm y w
    rw [hcwy, hcww, hyw]
    ring
  have hset_eq : shiftedEllipsoid w =
      {y | dotProduct (y + c • w) (B.mulVec (y + c • w)) ≤ c} := by
    ext y
    simp only [shiftedEllipsoid, Set.mem_ofPred_eq]
    have hq := hshift_quad y
    constructor
    · intro hy
      have h1 : eucNorm y ≤ 1 - dotProduct w y := by linarith
      have h2 : (eucNorm y) ^ 2 ≤ (1 - dotProduct w y) ^ 2 :=
        pow_le_pow_left₀ (eucNorm_nonneg y) h1 2
      rw [eucNorm_sq] at h2
      linarith
    · intro hy
      have hsq_le : sqNorm y ≤ (1 - dotProduct w y) ^ 2 := by linarith
      have h1mw_nn : 0 ≤ 1 - dotProduct w y := by
        by_contra hneg
        push Not at hneg
        have hlt : 1 < dotProduct w y := by linarith
        have hcs : dotProduct w y ≤ eucNorm w * eucNorm y :=
          le_trans (le_abs_self _) (dotProduct_le_eucNorm_mul w y)
        have hny_pos : 0 < eucNorm y := by
          by_contra hle
          have h0 : eucNorm y = 0 := le_antisymm (not_lt.mp hle) (eucNorm_nonneg y)
          rw [h0, mul_zero] at hcs; linarith
        have hwy_lt : dotProduct w y < eucNorm y := by nlinarith
        have hrad : eucNorm y ≤ dotProduct w y - 1 := by
          have hsq' : (eucNorm y) ^ 2 ≤ (dotProduct w y - 1) ^ 2 := by
            rw [eucNorm_sq]; linarith
          have hsqrt := Real.sqrt_le_sqrt hsq'
          rw [Real.sqrt_sq (eucNorm_nonneg y), Real.sqrt_sq (by linarith : 0 ≤ dotProduct w y - 1)] at hsqrt
          exact hsqrt
        linarith
      have hsqrt := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq h1mw_nn] at hsqrt
      change eucNorm y ≤ 1 - dotProduct w y at hsqrt
      linarith
  -- Exact Lebesgue volume via spectral affine map `T(u) = A u - c w`!
  have hvol : volume (shiftedEllipsoid w) =
      ENNReal.ofReal ((1 - sqNorm w) ^ (-(((n : ℝ) + 1) / 2))) * volume (eucBall n 1) := by
    let U : Matrix (Fin n) (Fin n) ℝ := (hBherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let ev : Fin n → ℝ := hBherm.eigenvalues
    have hev_pos : ∀ i : Fin n, 0 < ev i := fun i => hBposdef.eigenvalues_pos i
    let A : Matrix (Fin n) (Fin n) ℝ :=
      Real.sqrt c • (U * Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * star U)
    let Ainv : Matrix (Fin n) (Fin n) ℝ :=
      (Real.sqrt c)⁻¹ • (U * Matrix.diagonal (fun i => Real.sqrt (ev i)) * star U)
    have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
    have hUU : U * star U = 1 := unitary_mul_star_self hBherm
    have hUtU : star U * U = 1 := unitary_star_mul_self hBherm
    have hAAinv : A * Ainv = 1 := by
      dsimp only [A, Ainv]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hsc_pos), one_smul]
      calc (U * Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * star U) *
              (U * Matrix.diagonal (fun i => Real.sqrt (ev i)) * star U)
          = U * (Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * (star U * U) *
              Matrix.diagonal (fun i => Real.sqrt (ev i))) * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) *
              Matrix.diagonal (fun i => Real.sqrt (ev i))) * star U := by
            rw [hUtU, Matrix.mul_one]
        _ = U * 1 * star U := by
            rw [Matrix.diagonal_mul_diagonal]
            have h1 : (fun i => (Real.sqrt (ev i))⁻¹ * Real.sqrt (ev i)) = fun _ => (1 : ℝ) := by
              funext i; exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hev_pos i)))
            rw [h1, Matrix.diagonal_one]
        _ = 1 := by rw [Matrix.mul_one, hUU]
    have hAinvA : Ainv * A = 1 := by
      dsimp only [A, Ainv]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hsc_pos), one_smul]
      calc (U * Matrix.diagonal (fun i => Real.sqrt (ev i)) * star U) *
              (U * Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * star U)
          = U * (Matrix.diagonal (fun i => Real.sqrt (ev i)) * (star U * U) *
              Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹)) * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => Real.sqrt (ev i)) *
              Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹)) * star U := by
            rw [hUtU, Matrix.mul_one]
        _ = U * 1 * star U := by
            rw [Matrix.diagonal_mul_diagonal]
            have h1 : (fun i => Real.sqrt (ev i) * (Real.sqrt (ev i))⁻¹) = fun _ => (1 : ℝ) := by
              funext i; exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hev_pos i)))
            rw [h1, Matrix.diagonal_one]
        _ = 1 := by rw [Matrix.mul_one, hUU]
    have hAt : Aᵀ = A := by
      dsimp only [A]
      rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
      have hstar : star U = Uᵀ := rfl
      rw [hstar, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hABA : Aᵀ * B * A = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [hAt]
      dsimp only [A]
      conv_lhs => rw [real_spectral_decomp hBherm]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        Real.mul_self_sqrt (le_of_lt hc_pos)]
      congr 1
      calc (U * Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * star U) *
              (U * Matrix.diagonal ev * star U) *
              (U * Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * star U)
          = U * (Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * (star U * U) *
              Matrix.diagonal ev * (star U * U) *
              Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹)) * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * Matrix.diagonal ev *
              Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹)) * star U := by
            rw [hUtU, Matrix.mul_one, Matrix.mul_one]
        _ = U * 1 * star U := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            have h1 : (fun i => (Real.sqrt (ev i))⁻¹ * ev i * (Real.sqrt (ev i))⁻¹) =
                fun _ => (1 : ℝ) := by
              funext i
              have hsq : Real.sqrt (ev i) * Real.sqrt (ev i) = ev i :=
                Real.mul_self_sqrt (le_of_lt (hev_pos i))
              have hne := ne_of_gt (Real.sqrt_pos.mpr (hev_pos i))
              calc (Real.sqrt (ev i))⁻¹ * ev i * (Real.sqrt (ev i))⁻¹
                  = (Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev i) * Real.sqrt (ev i)) * (Real.sqrt (ev i))⁻¹ := by
                    rw [hsq]
                _ = 1 := by field_simp [hne]
            rw [h1, Matrix.diagonal_one]
        _ = 1 := by rw [Matrix.mul_one, hUU]
    have himg : shiftedEllipsoid w =
        (fun z => z + (-(c • w))) '' (A.mulVecLin '' eucBall n 1) := by
      rw [hset_eq]
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_image, Matrix.mulVecLin_apply, eucBall]
      constructor
      · intro hy
        refine ⟨y + c • w, ⟨Ainv.mulVec (y + c • w), ?_, ?_⟩, by abel⟩
        · have hquad : dotProduct (Ainv.mulVec (y + c • w)) (Ainv.mulVec (y + c • w)) =
              c⁻¹ * dotProduct (y + c • w) (B.mulVec (y + c • w)) := by
            have hinvB : Ainvᵀ * Ainv = c⁻¹ • B := by
              have h1 : Ainvᵀ * (Aᵀ * B * A) * Ainv = B := by
                calc Ainvᵀ * (Aᵀ * B * A) * Ainv
                    = (A * Ainv)ᵀ * B * (A * Ainv) := by
                      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
                  _ = B := by rw [hAAinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
              have h1' : c • (Ainvᵀ * Ainv) = B := by
                calc c • (Ainvᵀ * Ainv)
                    = Ainvᵀ * (c • (1 : Matrix (Fin n) (Fin n) ℝ)) * Ainv := by
                      symm; rw [Matrix.mul_smul Ainvᵀ c (1 : Matrix (Fin n) (Fin n) ℝ),
                        Matrix.mul_one, Matrix.smul_mul]
                  _ = Ainvᵀ * (Aᵀ * B * A) * Ainv := by rw [hABA]
                  _ = B := h1
              calc Ainvᵀ * Ainv = c⁻¹ • (c • (Ainvᵀ * Ainv)) := by
                    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hc_pos), one_smul]
                _ = c⁻¹ • B := by rw [h1']
            have h2 : dotProduct (Ainv.mulVec (y + c • w)) (Ainv.mulVec (y + c • w)) =
                dotProduct (y + c • w) ((Ainvᵀ * Ainv).mulVec (y + c • w)) := by
              symm
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
            rw [h2, hinvB, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          have hsq_le : sqNorm (Ainv.mulVec (y + c • w)) ≤ 1 := by
            have hdd : sqNorm (Ainv.mulVec (y + c • w)) =
                dotProduct (Ainv.mulVec (y + c • w)) (Ainv.mulVec (y + c • w)) :=
              Finset.sum_congr rfl fun i _ => by ring
            rw [hdd, hquad, inv_mul_le_iff₀ hc_pos, mul_one]
            exact hy
          calc eucNorm (Ainv.mulVec (y + c • w))
              = Real.sqrt (sqNorm (Ainv.mulVec (y + c • w))) := rfl
            _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq_le
            _ = 1 := Real.sqrt_one
        · rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
      · rintro ⟨z, ⟨u, hu, rfl⟩, rfl⟩
        have hadd : A.mulVec u + -(c • w) + c • w = A.mulVec u := by abel
        rw [hadd]
        have hq : dotProduct (A.mulVec u) (B.mulVec (A.mulVec u)) = c * sqNorm u := by
          have h1 : dotProduct (A.mulVec u) (B.mulVec (A.mulVec u)) =
              dotProduct u ((Aᵀ * B * A).mulVec u) := by
            symm
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
              Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
          rw [h1, hABA, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
          congr 1; exact Finset.sum_congr rfl fun i _ => by ring
        rw [hq]
        have hsq_u : sqNorm u ≤ 1 := by
          have := pow_le_pow_left₀ (eucNorm_nonneg u) hu 2
          rwa [eucNorm_sq, one_pow] at this
        nlinarith
    have hdetU_mul : U.det * (star U).det = 1 := by
      rw [← Matrix.det_mul, hUU, Matrix.det_one]
    have hdetB_prod : ∏ i : Fin n, ev i = 1 - sqNorm w := by
      have h1 := congrArg Matrix.det (real_spectral_decomp hBherm)
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hBdet] at h1
      have h2 : U.det * (∏ i, ev i) * (star U).det = (U.det * (star U).det) * ∏ i, ev i := by ring
      rw [h2, hdetU_mul, one_mul] at h1
      exact h1.symm
    have hdetA : A.det = (1 - sqNorm w) ^ (-(((n : ℝ) + 1) / 2)) := by
      dsimp only [A]
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      have h2 : U.det * (∏ i : Fin n, (Real.sqrt (ev i))⁻¹) * (star U).det =
          (U.det * (star U).det) * ∏ i : Fin n, (Real.sqrt (ev i))⁻¹ := by ring
      rw [h2, hdetU_mul, one_mul]
      have hprod_sqrt : ∏ i : Fin n, (Real.sqrt (ev i))⁻¹ = (Real.sqrt (1 - sqNorm w))⁻¹ := by
        rw [Finset.prod_inv_distrib, ← Real.sqrt_prod _ fun i _ => le_of_lt (hev_pos i), hdetB_prod]
      rw [hprod_sqrt]
      dsimp only [c]
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.inv_rpow (le_of_lt h1mw_pos),
        ← Real.rpow_neg (le_of_lt h1mw_pos), ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt h1mw_pos), ← Real.rpow_add h1mw_pos]
      congr 1; ring
    have hdetA_pos : 0 < A.det := by rw [hdetA]; exact Real.rpow_pos_of_pos h1mw_pos _
    rw [himg]
    have htrans : (fun z => z + (-(c • w))) '' (A.mulVecLin '' eucBall n 1) =
        (fun z => z + c • w) ⁻¹' (A.mulVecLin '' eucBall n 1) := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hcancel : z + -(c • w) + c • w = z := by
          rw [add_assoc, neg_add_cancel, add_zero]
        rwa [hcancel]
      · intro hy; exact ⟨y + c • w, hy, by abel⟩
    rw [htrans, measure_preimage_add_right volume (c • w),
      Measure.addHaar_image_linearMap volume A.mulVecLin (eucBall n 1)]
    have hdet_lin : LinearMap.det A.mulVecLin = A.det := LinearMap.det_toLin' A
    rw [hdet_lin, abs_of_pos hdetA_pos, hdetA]
  exact ⟨hBposdef, hBdet, hset_eq, hvol⟩

/-! ### Part B: Lemma 3.1b — Angular Derivative & Harris/FKG Monotone Tilting -/

theorem lem_angular_deriv_and_tilting : lemAngularDerivAndTiltingStmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Derivative of `ellipsoidWeight n t z` at `t = s`
    intro n s z hz hsz
    have hpos : 0 < 1 - s / z ^ 2 := by
      have hz2 : 0 < z ^ 2 := sq_pos_of_pos hz
      rw [sub_pos, div_lt_one hz2]; exact hsz
    have hinner : HasDerivAt (fun t : ℝ => 1 - t / z ^ 2) (-(1 / z ^ 2)) s := by
      have h1 : HasDerivAt (fun t : ℝ => t / z ^ 2) (1 / z ^ 2) s := (hasDerivAt_id s).div_const _
      convert (hasDerivAt_const s (1 : ℝ)).sub h1 using 1
      ring
    have hpow := hinner.rpow_const (p := -((n + 1 : ℝ) / 2)) (Or.inl (ne_of_gt hpos))
    have hfull := hpow.const_mul (z ^ (-(n : ℝ)))
    unfold ellipsoidWeight
    convert hfull using 1
    have hsplit : (1 - s / z ^ 2) ^ (-((n + 1 : ℝ) / 2) - 1) =
        (1 - s / z ^ 2) ^ (-((n + 1 : ℝ) / 2)) * (1 - s / z ^ 2)⁻¹ := by
      rw [Real.rpow_sub hpos, Real.rpow_one, div_eq_mul_inv]
    rw [hsplit]
    have hinv : (z ^ 2 - s)⁻¹ = (1 - s / z ^ 2)⁻¹ * (1 / z ^ 2) := by
      have hz2 : z ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hz)
      have h1 : 1 - s / z ^ 2 = (z ^ 2 - s) / z ^ 2 := by field_simp [hz2]
      rw [h1, inv_div]; field_simp [hz2]
    rw [hinv]; ring
  · -- (2) Strict decreasingness of `ellipsoidWeight n s z` in `z`
    intro n s z₁ z₂ hn hs hz₁ hsz₁ hlt
    have hz₂ : 0 < z₂ := lt_trans hz₁ hlt
    have h1_pos : 0 < 1 - s / z₁ ^ 2 := by rw [sub_pos, div_lt_one (sq_pos_of_pos hz₁)]; exact hsz₁
    have hz_sq_lt : z₁ ^ 2 < z₂ ^ 2 := by nlinarith
    have hdiv_le : s / z₂ ^ 2 ≤ s / z₁ ^ 2 := by
      by_cases hs0 : s = 0
      · subst hs0; simp
      · exact div_le_div_of_nonneg_left hs (sq_pos_of_pos hz₁) (le_of_lt hz_sq_lt)
    have hbase_le : 1 - s / z₁ ^ 2 ≤ 1 - s / z₂ ^ 2 := by linarith
    have hpow_n_lt : z₂ ^ (-(n : ℝ)) < z₁ ^ (-(n : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hz₂), Real.rpow_neg (le_of_lt hz₁),
        Real.rpow_natCast, Real.rpow_natCast]
      exact inv_strictAnti₀ (pow_pos hz₁ n) (pow_lt_pow_left₀ hlt (le_of_lt hz₁) (by omega))
    have hpow_w_le : (1 - s / z₂ ^ 2) ^ (-((n + 1 : ℝ) / 2)) ≤
        (1 - s / z₁ ^ 2) ^ (-((n + 1 : ℝ) / 2)) := by
      rw [Real.rpow_neg (by linarith : 0 ≤ 1 - s / z₂ ^ 2), Real.rpow_neg (le_of_lt h1_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos h1_pos _)
        (Real.rpow_le_rpow (le_of_lt h1_pos) hbase_le (by positivity))
    unfold ellipsoidWeight
    have hw_pos : 0 < (1 - s / z₁ ^ 2) ^ (-((n + 1 : ℝ) / 2)) := Real.rpow_pos_of_pos h1_pos _
    have hz2_pos : 0 < z₂ ^ (-(n : ℝ)) := Real.rpow_pos_of_pos hz₂ _
    calc z₂ ^ (-(n : ℝ)) * (1 - s / z₂ ^ 2) ^ (-((n + 1 : ℝ) / 2))
        ≤ z₂ ^ (-(n : ℝ)) * (1 - s / z₁ ^ 2) ^ (-((n + 1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hpow_w_le (le_of_lt hz2_pos)
      _ < z₁ ^ (-(n : ℝ)) * (1 - s / z₁ ^ 2) ^ (-((n + 1 : ℝ) / 2)) :=
          mul_lt_mul_of_pos_right hpow_n_lt hw_pos
  · -- (3) Harris/FKG monotone tilting for antitone `φ ≥ 0`
    intro Ω _ μ _ Λ φ b hΛm hφm hφnn hφanti hint hpos
    let S : Set Ω := {ω | Λ ω ≤ b}
    have hSm : MeasurableSet S := measurableSet_le hΛm measurable_const
    have hsplit : ∫ ω in S, φ (Λ ω) ∂μ + ∫ ω in Sᶜ, φ (Λ ω) ∂μ = ∫ ω, φ (Λ ω) ∂μ :=
      integral_add_compl hSm hint
    have hS_lo : φ b * (μ S).toReal ≤ ∫ ω in S, φ (Λ ω) ∂μ := by
      have h1 : φ b * (μ S).toReal = ∫ _ in S, φ b ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      rw [h1]
      exact setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn hSm
        fun ω hω => hφanti hω
    have hSc_hi : ∫ ω in Sᶜ, φ (Λ ω) ∂μ ≤ φ b * (μ Sᶜ).toReal := by
      have h1 : φ b * (μ Sᶜ).toReal = ∫ _ in Sᶜ, φ b ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      rw [h1]
      exact setIntegral_mono_on hint.integrableOn (integrableOn_const (by simp)) hSm.compl
        fun ω hω => hφanti (le_of_lt (not_le.mp hω))
    have hPsum : (μ S).toReal + (μ Sᶜ).toReal = 1 := by
      have h := measure_add_measure_compl hSm (μ := μ)
      rw [measure_univ] at h
      have hto := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hto
      exact hto
    have hcross : (μ S).toReal * ∫ ω in Sᶜ, φ (Λ ω) ∂μ ≤ (μ Sᶜ).toReal * ∫ ω in S, φ (Λ ω) ∂μ := by
      calc (μ S).toReal * ∫ ω in Sᶜ, φ (Λ ω) ∂μ
          ≤ (μ S).toReal * (φ b * (μ Sᶜ).toReal) :=
            mul_le_mul_of_nonneg_left hSc_hi ENNReal.toReal_nonneg
        _ = (μ Sᶜ).toReal * (φ b * (μ S).toReal) := by ring
        _ ≤ (μ Sᶜ).toReal * ∫ ω in S, φ (Λ ω) ∂μ :=
            mul_le_mul_of_nonneg_left hS_lo ENNReal.toReal_nonneg
    have hmul : (μ S).toReal * ∫ ω, φ (Λ ω) ∂μ ≤ ∫ ω in S, φ (Λ ω) ∂μ := by
      rw [← hsplit]
      have h1 : (μ S).toReal * (∫ ω in S, φ (Λ ω) ∂μ + ∫ ω in Sᶜ, φ (Λ ω) ∂μ) ≤
          ((μ S).toReal + (μ Sᶜ).toReal) * ∫ ω in S, φ (Λ ω) ∂μ := by linarith
      rwa [hPsum, one_mul] at h1
    exact (le_div_iff₀ hpos).mpr hmul
  · -- (4) Lower bound on log-derivative `(n + 1) / (4 b²)`
    intro Ω _ μ _ n Λ a b s hn ha hab hs hsa hΛm hΛge hhalf
    have hb_pos : 0 < b := lt_of_lt_of_le ha hab
    have ha2_s : 0 < a ^ 2 - s := by linarith
    have h1msa_pos : 0 < 1 - s / a ^ 2 := by rw [sub_pos, div_lt_one (sq_pos_of_pos ha)]; exact hsa
    -- Define bounded antitone extension `φ(z) = ellipsoidWeight n s (max a z)`
    let φ : ℝ → ℝ := fun z => ellipsoidWeight n s (max a z)
    have hφ_eq : ∀ ω, φ (Λ ω) = ellipsoidWeight n s (Λ ω) := fun ω => by
      dsimp only [φ]; rw [max_eq_right (hΛge ω)]
    have hφ_nn : ∀ z, 0 ≤ φ z := by
      intro z
      dsimp only [φ, ellipsoidWeight]
      have hz_ge : a ≤ max a z := le_max_left a z
      have hz_pos : 0 < max a z := lt_of_lt_of_le ha hz_ge
      have h1_pos : 0 < 1 - s / (max a z) ^ 2 := by
        rw [sub_pos, div_lt_one (sq_pos_of_pos hz_pos)]
        have : a ^ 2 ≤ (max a z) ^ 2 := by nlinarith
        linarith
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt hz_pos) _) (Real.rpow_nonneg (le_of_lt h1_pos) _)
    have hφ_anti : Antitone φ := by
      intro z₁ z₂ hle
      dsimp only [φ]
      have hm : max a z₁ ≤ max a z₂ := max_le_max_left a hle
      rcases eq_or_lt_of_le hm with heq | hlt
      · rw [heq]
      · have hz1_pos : 0 < max a z₁ := lt_of_lt_of_le ha (le_max_left a z₁)
        have hsz1 : s < (max a z₁) ^ 2 := by
          have : a ^ 2 ≤ (max a z₁) ^ 2 := by nlinarith [le_max_left a z₁]
          linarith
        -- Same monotonicity proof:
        have hz2_pos : 0 < max a z₂ := lt_trans hz1_pos hlt
        have h1_pos : 0 < 1 - s / (max a z₁) ^ 2 := by
          rw [sub_pos, div_lt_one (sq_pos_of_pos hz1_pos)]; exact hsz1
        have hsq_lt : (max a z₁) ^ 2 < (max a z₂) ^ 2 := by nlinarith
        have hdiv_le : s / (max a z₂) ^ 2 ≤ s / (max a z₁) ^ 2 := by
          by_cases hs0 : s = 0
          · subst hs0; simp
          · exact div_le_div_of_nonneg_left hs (sq_pos_of_pos hz1_pos) (le_of_lt hsq_lt)
        have hbase_le : 1 - s / (max a z₁) ^ 2 ≤ 1 - s / (max a z₂) ^ 2 := by linarith
        have hpow_n_le : (max a z₂) ^ (-(n : ℝ)) ≤ (max a z₁) ^ (-(n : ℝ)) := by
          rw [Real.rpow_neg (le_of_lt hz2_pos), Real.rpow_neg (le_of_lt hz1_pos),
            Real.rpow_natCast, Real.rpow_natCast]
          exact inv_anti₀ (pow_pos hz1_pos n) (pow_le_pow_left₀ (le_of_lt hz1_pos) (le_of_lt hlt) n)
        have hpow_w_le : (1 - s / (max a z₂) ^ 2) ^ (-((n + 1 : ℝ) / 2)) ≤
            (1 - s / (max a z₁) ^ 2) ^ (-((n + 1 : ℝ) / 2)) := by
          rw [Real.rpow_neg (by linarith : 0 ≤ 1 - s / (max a z₂) ^ 2), Real.rpow_neg (le_of_lt h1_pos)]
          exact inv_anti₀ (Real.rpow_pos_of_pos h1_pos _)
            (Real.rpow_le_rpow (le_of_lt h1_pos) hbase_le (by positivity))
        unfold ellipsoidWeight
        exact mul_le_mul hpow_n_le hpow_w_le (Real.rpow_nonneg (by linarith) _)
          (Real.rpow_nonneg (le_of_lt hz1_pos) _)
    have hφ_meas : Measurable φ := by
      dsimp only [φ, ellipsoidWeight]
      have hm : Measurable (fun z : ℝ => max a z) := measurable_const.max measurable_id
      exact (hm.pow_const _).mul ((measurable_const.sub (measurable_const.div (hm.pow_const 2))).pow_const _)
    have hφ_le_a : ∀ z, φ z ≤ φ a := fun z => by
      have h1 : φ z = φ (max a z) := by simp [φ]
      rw [h1]
      exact hφ_anti (le_max_left a z)
    have hφ_int : Integrable (fun ω => φ (Λ ω)) μ :=
      (integrable_const (φ a)).mono' (hφ_meas.comp hΛm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn _)]
          exact hφ_le_a (Λ ω))
    let S : Set Ω := {ω | Λ ω ≤ b}
    have hSm : MeasurableSet S := measurableSet_le hΛm measurable_const
    have hφb_pos : 0 < φ b := by
      dsimp only [φ, ellipsoidWeight]
      rw [max_eq_right hab]
      have h1b : 0 < 1 - s / b ^ 2 := by
        rw [sub_pos, div_lt_one (sq_pos_of_pos hb_pos)]; nlinarith
      exact mul_pos (Real.rpow_pos_of_pos hb_pos _) (Real.rpow_pos_of_pos h1b _)
    have hφ_pos_int : 0 < ∫ ω, φ (Λ ω) ∂μ := by
      have h1 : φ b * (μ S).toReal ≤ ∫ ω in S, φ (Λ ω) ∂μ := by
        rw [show φ b * (μ S).toReal = ∫ _ in S, φ b ∂μ by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]]
        exact setIntegral_mono_on (integrableOn_const (by simp)) hφ_int.integrableOn hSm
          fun ω hω => hφ_anti hω
      have h2 : ∫ ω in S, φ (Λ ω) ∂μ ≤ ∫ ω, φ (Λ ω) ∂μ :=
        setIntegral_le_integral hφ_int (Filter.Eventually.of_forall fun _ => hφ_nn _)
      nlinarith
    -- Apply Harris tilting directly:
    have htilt : (μ S).toReal ≤ (∫ ω in S, φ (Λ ω) ∂μ) / (∫ ω, φ (Λ ω) ∂μ) := by
      have hsplit : ∫ ω in S, φ (Λ ω) ∂μ + ∫ ω in Sᶜ, φ (Λ ω) ∂μ = ∫ ω, φ (Λ ω) ∂μ :=
        integral_add_compl hSm hφ_int
      have hS_lo : φ b * (μ S).toReal ≤ ∫ ω in S, φ (Λ ω) ∂μ := by
        rw [show φ b * (μ S).toReal = ∫ _ in S, φ b ∂μ by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]]
        exact setIntegral_mono_on (integrableOn_const (by simp)) hφ_int.integrableOn hSm
          fun ω hω => hφ_anti hω
      have hSc_hi : ∫ ω in Sᶜ, φ (Λ ω) ∂μ ≤ φ b * (μ Sᶜ).toReal := by
        rw [show φ b * (μ Sᶜ).toReal = ∫ _ in Sᶜ, φ b ∂μ by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]]
        exact setIntegral_mono_on hφ_int.integrableOn (integrableOn_const (by simp)) hSm.compl
          fun ω hω => hφ_anti (le_of_lt (not_le.mp hω))
      have hPsum : (μ S).toReal + (μ Sᶜ).toReal = 1 := by
        have h := measure_add_measure_compl hSm (μ := μ); rw [measure_univ] at h
        have hto := congrArg ENNReal.toReal h
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hto
        exact hto
      have hcross : (μ S).toReal * ∫ ω in Sᶜ, φ (Λ ω) ∂μ ≤ (μ Sᶜ).toReal * ∫ ω in S, φ (Λ ω) ∂μ := by
        calc _ ≤ (μ S).toReal * (φ b * (μ Sᶜ).toReal) :=
              mul_le_mul_of_nonneg_left hSc_hi ENNReal.toReal_nonneg
          _ = (μ Sᶜ).toReal * (φ b * (μ S).toReal) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hS_lo ENNReal.toReal_nonneg
      exact (le_div_iff₀ hφ_pos_int).mpr (by
        rw [← hsplit]
        have h1 : (μ S).toReal * (∫ ω in S, φ (Λ ω) ∂μ + ∫ ω in Sᶜ, φ (Λ ω) ∂μ) ≤
            ((μ S).toReal + (μ Sᶜ).toReal) * ∫ ω in S, φ (Λ ω) ∂μ := by linarith
        rwa [hPsum, one_mul] at h1)
    -- Bound numerator integral from below on `S` using `(Λ^2 - s)⁻¹ ≥ b⁻²`
    have hnum_int : Integrable (fun ω => ((Λ ω) ^ 2 - s)⁻¹ * φ (Λ ω)) μ := by
      refine (hφ_int.const_mul (a ^ 2 - s)⁻¹).mono'
        ((((hΛm.pow_const 2).sub measurable_const).inv).mul (hφ_meas.comp hΛm)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      have hL2s : a ^ 2 - s ≤ (Λ ω) ^ 2 - s := by nlinarith [hΛge ω]
      have hinv_le : ((Λ ω) ^ 2 - s)⁻¹ ≤ (a ^ 2 - s)⁻¹ :=
        inv_anti₀ ha2_s hL2s
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith)) (hφ_nn _))]
      exact mul_le_mul_of_nonneg_right hinv_le (hφ_nn _)
    have hnum_ge : b ^ (-2 : ℤ) * ∫ ω in S, φ (Λ ω) ∂μ ≤
        ∫ ω, ((Λ ω) ^ 2 - s)⁻¹ * φ (Λ ω) ∂μ := by
      calc b ^ (-2 : ℤ) * ∫ ω in S, φ (Λ ω) ∂μ
          = ∫ ω in S, (b ^ 2)⁻¹ * φ (Λ ω) ∂μ := by
            rw [integral_const_mul, zpow_neg, zpow_two, sq]
        _ ≤ ∫ ω in S, ((Λ ω) ^ 2 - s)⁻¹ * φ (Λ ω) ∂μ := by
            refine setIntegral_mono_on (hφ_int.const_mul _).integrableOn hnum_int.integrableOn hSm
              fun ω hω => ?_
            have hω' : Λ ω ≤ b := hω
            have h1 : (Λ ω) ^ 2 - s ≤ b ^ 2 := by
              have hΛpos : 0 ≤ Λ ω := le_trans (le_of_lt ha) (hΛge ω)
              nlinarith
            have h2 : 0 < (Λ ω) ^ 2 - s := by nlinarith [hΛge ω]
            exact mul_le_mul_of_nonneg_right (inv_anti₀ h2 h1) (hφ_nn _)
        _ ≤ ∫ ω, ((Λ ω) ^ 2 - s)⁻¹ * φ (Λ ω) ∂μ :=
            setIntegral_le_integral hnum_int (Filter.Eventually.of_forall fun ω =>
              mul_nonneg (inv_nonneg.mpr (by nlinarith [hΛge ω])) (hφ_nn _))
    simp_rw [← hφ_eq]
    have hratio : (1 / (2 * b ^ 2)) ≤
        (∫ ω, ((Λ ω) ^ 2 - s)⁻¹ * φ (Λ ω) ∂μ) / (∫ ω, φ (Λ ω) ∂μ) := by
      have h1 : (1 / 2 : ℝ) ≤ (∫ ω in S, φ (Λ ω) ∂μ) / (∫ ω, φ (Λ ω) ∂μ) := le_trans hhalf htilt
      have h2 : (b ^ 2)⁻¹ * ((∫ ω in S, φ (Λ ω) ∂μ) / (∫ ω, φ (Λ ω) ∂μ)) ≤
          (∫ ω, ((Λ ω) ^ 2 - s)⁻¹ * φ (Λ ω) ∂μ) / (∫ ω, φ (Λ ω) ∂μ) := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (le_of_lt hφ_pos_int)
        simpa [zpow_neg, zpow_two, sq] using hnum_ge
      have h3 : 1 / (2 * b ^ 2) = (b ^ 2)⁻¹ * (1 / 2) := by ring
      rw [h3]
      exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
    have hmul := mul_le_mul_of_nonneg_left hratio (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) / 2)
    have heq : (((n : ℝ) + 1) / 2) * (1 / (2 * b ^ 2)) = ((n : ℝ) + 1) / (4 * b ^ 2) := by ring
    linarith

/-! ### Part C: Lemma 3.2 Core Analytic Tools -/

lemma integral_Ioi_rpow_shift {p c z : ℝ} (hp : 1 < p) (hc : 0 < z / 2 + c) :
    ∫ y in Set.Ioi z, ((p - 1) / 2) * (y / 2 + c) ^ (-p) = (z / 2 + c) ^ (-(p - 1)) := by
  let F : ℝ → ℝ := fun y => -((y / 2 + c) ^ (-(p - 1)))
  have hderiv : ∀ y ∈ Set.Ici z,
      HasDerivAt F (((p - 1) / 2) * (y / 2 + c) ^ (-p)) y := by
    intro y hy
    have hpos : 0 < y / 2 + c := by linarith [Set.mem_Ici.mp hy]
    have hlin : HasDerivAt (fun t : ℝ => t / 2 + c) (1 / 2) y := by
      simpa using ((hasDerivAt_id y).div_const 2).add_const c
    have hpow := (hlin.rpow_const (p := -(p - 1)) (Or.inl (ne_of_gt hpos))).neg
    convert hpow using 1
    have hexp : -(p - 1) - 1 = -p := by ring
    rw [hexp]; ring
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun y : ℝ => y / 2 + c) Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun y : ℝ => y / 2) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id
      exact h1.atTop_add tendsto_const_nhds
    have hrpow : Filter.Tendsto (fun u : ℝ => u ^ (-(p - 1))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < p - 1)
    simpa [F] using (hrpow.comp hlin).neg
  have hnonneg : ∀ y ∈ Set.Ioi z, 0 ≤ ((p - 1) / 2) * (y / 2 + c) ^ (-p) := by
    intro y hy
    have hpos : 0 < y / 2 + c := by linarith [Set.mem_Ioi.mp hy]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (le_of_lt hpos) _)
  have hint : IntegrableOn (fun y : ℝ => ((p - 1) / 2) * (y / 2 + c) ^ (-p)) (Set.Ioi z) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa [F] using hval

theorem lem_variance_core_tools : lemVarianceCoreToolsStmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Exact double integral `eq:mixed-deriv`
    intro n a z w ζ hn ha hζ hz hw
    have hinner : ∀ y ∈ Set.Ioi z,
        ∫ y' in Set.Ioi w,
          ((n : ℝ) * ((n : ℝ) + 1) / 4) * ((y + y') / 2 + ζ) ^ (-((n : ℝ) + 2)) =
        ((n : ℝ) / 2) * ((y + w) / 2 + ζ) ^ (-((n : ℝ) + 1)) := by
      intro y hy
      have hc : 0 < w / 2 + (y / 2 + ζ) := by
        have hζ1 : -a < ζ := (abs_lt.mp hζ).1
        have hygt : z < y := hy
        linarith
      have hrew : (fun y' : ℝ => ((n : ℝ) * ((n : ℝ) + 1) / 4) * ((y + y') / 2 + ζ) ^ (-((n : ℝ) + 2))) =
          fun y' => ((n : ℝ) / 2) * ((((n : ℝ) + 2 - 1) / 2) * (y' / 2 + (y / 2 + ζ)) ^ (-((n : ℝ) + 2))) := by
        funext y'
        rw [← mul_assoc]
        congr 1
        · ring
        · congr 1; ring
      rw [hrew, integral_const_mul, integral_Ioi_rpow_shift (p := (n : ℝ) + 2)
        (by have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith) hc]
      congr 1
      have h1 : -((n : ℝ) + 2 - 1) = -((n : ℝ) + 1) := by ring
      have h2 : w / 2 + (y / 2 + ζ) = (y + w) / 2 + ζ := by ring
      rw [h1, h2]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner]
    have hrew2 : (fun y : ℝ => ((n : ℝ) / 2) * ((y + w) / 2 + ζ) ^ (-((n : ℝ) + 1))) =
        fun y => (((n : ℝ) + 1 - 1) / 2) * (y / 2 + (w / 2 + ζ)) ^ (-((n : ℝ) + 1)) := by
      funext y; congr 1
      · ring
      · congr 1; ring
    rw [hrew2]
    have hc2 : 0 < z / 2 + (w / 2 + ζ) := by
      have hζ1 : -a < ζ := (abs_lt.mp hζ).1
      linarith
    have hres := integral_Ioi_rpow_shift (p := (n : ℝ) + 1)
      (by have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith) hc2
    rw [hres]
    congr 1
    · ring
    · ring
  · -- (2) Perturbation bound `|(1 + η)^N - 1| ≤ 2 N |η|` when `N |η| ≤ 1/2`
    intro N η hNη
    have hind : ∀ k : ℕ, |(1 + η) ^ k - 1| ≤ (1 + |η|) ^ k - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : (1 + η) ^ (k + 1) - 1 = (1 + η) * ((1 + η) ^ k - 1) + η := by ring
        rw [h1]
        have htri := abs_add_le ((1 + η) * ((1 + η) ^ k - 1)) η
        rw [abs_mul] at htri
        have h1η : |1 + η| ≤ 1 + |η| := by
          calc |1 + η| ≤ |1| + |η| := abs_add_le 1 η
            _ = 1 + |η| := by rw [abs_one]
        have hmul : |1 + η| * |(1 + η) ^ k - 1| ≤ (1 + |η|) * ((1 + |η|) ^ k - 1) :=
          mul_le_mul h1η ih (abs_nonneg _) (by positivity)
        have hexp : (1 + |η|) * ((1 + |η|) ^ k - 1) + |η| = (1 + |η|) ^ (k + 1) - 1 := by ring
        linarith
    have hexp_pow : (1 + |η|) ^ N ≤ Real.exp ((N : ℝ) * |η|) := by
      calc (1 + |η|) ^ N
          ≤ (Real.exp |η|) ^ N := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp |η|]) N
        _ = Real.exp ((N : ℝ) * |η|) := by rw [← Real.exp_nat_mul]
    have hexp_lin : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → Real.exp u ≤ 1 + 2 * u := by
      intro u hu0 hu1
      have h1mu_pos : 0 < 1 - u := by linarith
      have hneg : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have hinv : Real.exp u ≤ (1 - u)⁻¹ := by
        rw [← inv_inv (Real.exp u), ← Real.exp_neg]
        exact inv_anti₀ h1mu_pos hneg
      have hfrac : (1 - u)⁻¹ ≤ 1 + 2 * u := by
        rw [inv_le_iff_one_le_mul₀ h1mu_pos]
        nlinarith
      exact le_trans hinv hfrac
    have h2 := hexp_lin ((N : ℝ) * |η|) (by positivity) hNη
    linarith [hind N]
  · -- (3) Case-2 log margin: `log(202/180) < (1/2) log(4/3)`
    have hlt : Real.log ((202 / 180 : ℝ) ^ 2) < Real.log (4 / 3 : ℝ) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow] at hlt
    push_cast at hlt
    linarith
  · -- (4) Case-2 spherical cap `Pr(∑_{j≠0} Γ_j² < 3 Γ_0²) ≤ 2 (3/4)^{(n-1)/2}`
    intro n hn
    cases n with
    | zero => omega
    | succ m =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))
      have hmp : MeasurePreserving e (stdVecMeasure (m + 1))
          ((gaussianReal 0 1).prod (stdVecMeasure m)) := by
        unfold stdVecMeasure
        exact measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) 0
      let S : Set (Fin (m + 1) → ℝ) :=
        {Γ | ∑ j : Fin (m + 1), (if j.val = 0 then (0 : ℝ) else (Γ j) ^ 2) <
          3 * (Γ ⟨0, hn⟩) ^ 2}
      let T : Set (ℝ × (Fin m → ℝ)) := {p | sqNorm p.2 < 3 * p.1 ^ 2}
      have hST : S = e ⁻¹' T := by
        ext Γ
        simp only [S, T, Set.mem_preimage, Set.mem_ofPred_eq, e,
          MeasurableEquiv.piFinSuccAbove_apply]
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, zero_add]
        rfl
      have hTm : MeasurableSet T := by
        have h1 : Measurable (fun p : ℝ × (Fin m → ℝ) => sqNorm p.2) := by
          unfold sqNorm
          exact Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp measurable_snd).pow_const 2
        exact measurableSet_lt h1 (measurable_const.mul (measurable_fst.pow_const 2))
      have hmeas_eq : stdVecMeasure (m + 1) S =
          ((gaussianReal 0 1).prod (stdVecMeasure m)) T := by
        rw [hST, ← hmp.measure_preimage hTm.nullMeasurableSet]
      rw [hmeas_eq]
      -- Swap coordinates to integrate `Γ_0` inside for fixed `Γ_perp`!
      have hswap : ((gaussianReal 0 1).prod (stdVecMeasure m)) T =
          ∫⁻ y : Fin m → ℝ, gaussianReal 0 1 {x : ℝ | sqNorm y < 3 * x ^ 2} ∂(stdVecMeasure m) := by
        rw [Measure.prod_apply_symm hTm]
        refine lintegral_congr fun y => rfl
      rw [hswap]
      -- For each `y`, `Pr(3 x² > ‖y‖²) ≤ 2 * exp(-(1/6) ‖y‖²)`!
      have hslice : ∀ y : Fin m → ℝ,
          gaussianReal 0 1 {x : ℝ | sqNorm y < 3 * x ^ 2} ≤
            ENNReal.ofReal (2 * Real.exp (-(1 / 6 : ℝ) * sqNorm y)) := by
        intro y
        let r := Real.sqrt (sqNorm y / 3)
        have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
        have hr_sq : r ^ 2 = sqNorm y / 3 := Real.sq_sqrt (by positivity [sqNorm_nonneg y])
        have hsub : {x : ℝ | sqNorm y < 3 * x ^ 2} ⊆ Set.Ioi r ∪ (fun x => -x) ⁻¹' Set.Ioi r := by
          intro x hx
          simp only [Set.mem_ofPred_eq] at hx
          have hrx : r ^ 2 < x ^ 2 := by linarith
          have habs : r < |x| := by
            have := Real.sqrt_lt_sqrt (sq_nonneg r) hrx
            rwa [Real.sqrt_sq hr_nn, Real.sqrt_sq_eq_abs] at this
          rcases le_total 0 x with h | h
          · rw [abs_of_nonneg h] at habs; exact Or.inl habs
          · rw [abs_of_nonpos h] at habs; exact Or.inr habs
        have hsym : gaussianReal 0 1 ((fun x => -x) ⁻¹' Set.Ioi r) = gaussianReal 0 1 (Set.Ioi r) := by
          have hmap : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
            simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : NNReal))
          rw [← Measure.map_apply measurable_neg measurableSet_Ioi, hmap]
        have h1 : gaussianReal 0 1 {x : ℝ | sqNorm y < 3 * x ^ 2} ≤
            gaussianReal 0 1 (Set.Ioi r) + gaussianReal 0 1 (Set.Ioi r) := by
          calc _ ≤ gaussianReal 0 1 (Set.Ioi r ∪ (fun x => -x) ⁻¹' Set.Ioi r) := measure_mono hsub
            _ ≤ gaussianReal 0 1 (Set.Ioi r) + gaussianReal 0 1 ((fun x => -x) ⁻¹' Set.Ioi r) :=
                measure_union_le _ _
            _ = _ := by rw [hsym]
        have htail : gaussianReal 0 1 (Set.Ioi r) ≤ ENNReal.ofReal (Real.exp (-(1 / 6 : ℝ) * sqNorm y)) := by
          have h := gauss_tail_upper r hr_nn
          have heq : -(r ^ 2) / 2 = -(1 / 6 : ℝ) * sqNorm y := by rw [hr_sq]; ring
          rw [heq] at h
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal h
        calc gaussianReal 0 1 {x : ℝ | sqNorm y < 3 * x ^ 2}
            ≤ gaussianReal 0 1 (Set.Ioi r) + gaussianReal 0 1 (Set.Ioi r) := h1
          _ ≤ ENNReal.ofReal (Real.exp (-(1 / 6 : ℝ) * sqNorm y)) +
              ENNReal.ofReal (Real.exp (-(1 / 6 : ℝ) * sqNorm y)) := add_le_add htail htail
          _ = ENNReal.ofReal (2 * Real.exp (-(1 / 6 : ℝ) * sqNorm y)) := by
              rw [← ENNReal.ofReal_add (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))]
              congr 1; ring
      have hmgf := gauss_vec_sq_mgf m (s := -(1 / 6 : ℝ)) (by norm_num)
      have hle_lint : ∫⁻ y : Fin m → ℝ, gaussianReal 0 1 {x : ℝ | sqNorm y < 3 * x ^ 2} ∂(stdVecMeasure m) ≤
          ∫⁻ y : Fin m → ℝ, ENNReal.ofReal (2 * Real.exp (-(1 / 6 : ℝ) * sqNorm y)) ∂(stdVecMeasure m) :=
        lintegral_mono hslice
      have hlint_eq : ∫⁻ y : Fin m → ℝ, ENNReal.ofReal (2 * Real.exp (-(1 / 6 : ℝ) * sqNorm y)) ∂(stdVecMeasure m) =
          ENNReal.ofReal (∫ y : Fin m → ℝ, 2 * Real.exp (-(1 / 6 : ℝ) * sqNorm y) ∂(stdVecMeasure m)) :=
        (ofReal_integral_eq_lintegral_ofReal (hmgf.1.const_mul 2)
          (Filter.Eventually.of_forall fun _ => by positivity)).symm
      rw [hlint_eq, integral_const_mul, hmgf.2] at hle_lint
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_lint
      rw [ENNReal.toReal_ofReal (by positivity)] at hto
      refine le_trans hto (le_of_eq ?_)
      have hbase : (1 - 2 * -(1 / 6 : ℝ)) = ((3 / 4 : ℝ))⁻¹ := by norm_num
      have hexp_eq : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
      rw [hbase, hexp_eq, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3 / 4),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      congr 2; ring

/-! ### Part D: Proposition 3.3 — Log-Linearization & Inverse Volume-to-Norm Statistic -/

theorem prop_inverse_reduction : propInverseReductionStmt := by
  constructor
  · -- (1) `|log(1 + x)| ≤ 2 |x|` for `|x| ≤ 1/2`
    intro x hx
    have hlo : -(1 / 2 : ℝ) ≤ x := (abs_le.mp hx).1
    have hhi : x ≤ 1 / 2 := (abs_le.mp hx).2
    have hpos : 0 < 1 + x := by linarith
    rw [abs_le]
    constructor
    · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hlog
      have hfrac : (1 + x)⁻¹ - 1 = -x / (1 + x) := by field_simp [ne_of_gt hpos]; ring
      rw [hfrac] at hlog
      have hbound : -x / (1 + x) ≤ 2 * |x| := by
        rw [div_le_iff₀ hpos]
        rcases le_total 0 x with h | h
        · rw [abs_of_nonneg h]; nlinarith
        · rw [abs_of_nonpos h]; nlinarith
      linarith
    · have hlog := Real.log_le_sub_one_of_pos hpos
      have hxabs : x ≤ |x| := le_abs_self x
      linarith [abs_nonneg x]
  · -- (2) Monotone inversion stability for `volumeToNormStat`
    intro n eps alpha R V Vhat f hn heps heps_le hα hcont hderiv hR hV hVhat hVrel hVhatrel
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    let L : ℝ := 64 * eps / Real.sqrt (n : ℝ)
    have hL_pos : 0 < L := by dsimp only [L]; positivity
    -- MVT slope lower bound: `∀ a b ∈ [0, 16n], a ≤ b → L * (b - a) ≤ f b - f a`
    have hmvt : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) (16 * (n : ℝ)) →
        b ∈ Set.Icc (0 : ℝ) (16 * (n : ℝ)) → a ≤ b → L * (b - a) ≤ f b - f a := by
      intro a b ha hb hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hcont_ab : ContinuousOn f (Set.Icc a b) :=
          hcont.mono fun z hz => ⟨le_trans ha.1 hz.1, le_trans hz.2 hb.2⟩
        have hdiff_ab : DifferentiableOn ℝ f (Set.Ioo a b) := fun z hz => by
          have hz' : z ∈ Set.Ioo (0 : ℝ) (16 * (n : ℝ)) :=
            ⟨lt_of_le_of_lt ha.1 hz.1, lt_of_lt_of_le hz.2 hb.2⟩
          rcases hderiv z hz' with ⟨d, hd, _⟩
          exact hd.differentiableAt.differentiableWithinAt
        rcases exists_deriv_eq_slope f hlt hcont_ab hdiff_ab with ⟨c, hc, hslope⟩
        have hc' : c ∈ Set.Ioo (0 : ℝ) (16 * (n : ℝ)) :=
          ⟨lt_of_le_of_lt ha.1 hc.1, lt_of_lt_of_le hc.2 hb.2⟩
        rcases hderiv c hc' with ⟨d, hd, hdL⟩
        have hd_eq : deriv f c = d := hd.deriv
        rw [hd_eq, eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
        have : L * (b - a) ≤ d * (b - a) := mul_le_mul_of_nonneg_right hdL (by linarith)
        linarith
    have hf0_le_f16 : f 0 ≤ f (16 * (n : ℝ)) := by
      have h := hmvt 0 (16 * (n : ℝ)) ⟨le_refl 0, by positivity⟩ ⟨by positivity, le_refl _⟩ (by positivity)
      have : 0 ≤ L * (16 * (n : ℝ) - 0) := mul_nonneg (le_of_lt hL_pos) (by linarith [hn_pos])
      linarith
    -- Projection `y ∈ [f 0, f (16n)]` has a preimage `Rhat ∈ [0, 16n]` by IVT
    let y : ℝ := max (f 0) (min (f (16 * (n : ℝ))) (Real.log (Vhat / alpha)))
    have hy_mem : y ∈ Set.Icc (f 0) (f (16 * (n : ℝ))) := by
      refine ⟨le_max_left _ _, max_le hf0_le_f16 (min_le_left _ _)⟩
    have hex : ∃ z ∈ Set.Icc (0 : ℝ) (16 * (n : ℝ)), f z = y :=
      intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 16 * (n : ℝ)) hcont hy_mem
    have hstat_eq : volumeToNormStat n alpha f Vhat = Classical.choose hex := by
      unfold volumeToNormStat
      simp only [hVhat, ↓reduceIte]
      split
      · rfl
      · next h => exact absurd hex h
    let Rhat := Classical.choose hex
    have hRhat_mem : Rhat ∈ Set.Icc (0 : ℝ) (16 * (n : ℝ)) := (Classical.choose_spec hex).1
    have hfRhat : f Rhat = y := (Classical.choose_spec hex).2
    -- `f R ∈ [f 0, f (16n)]`
    have hfR_mem : f R ∈ Set.Icc (f 0) (f (16 * (n : ℝ))) := by
      constructor
      · have h := hmvt 0 R ⟨le_refl 0, by positivity⟩ hR hR.1
        have : 0 ≤ L * (R - 0) := mul_nonneg (le_of_lt hL_pos) (by linarith [hR.1])
        linarith
      · have h := hmvt R (16 * (n : ℝ)) hR ⟨by positivity, le_refl _⟩ hR.2
        have : 0 ≤ L * (16 * (n : ℝ) - R) := mul_nonneg (le_of_lt hL_pos) (by linarith [hR.2])
        linarith
    -- 1-Lipschitz projection: `|y - f R| ≤ |log (Vhat / alpha) - f R|`
    have hproj : |y - f R| ≤ |Real.log (Vhat / alpha) - f R| := by
      dsimp only [y]
      rw [abs_le]
      have habs := abs_le.mp (le_refl |Real.log (Vhat / alpha) - f R|)
      constructor
      · have h1 : f R - |Real.log (Vhat / alpha) - f R| ≤ Real.log (Vhat / alpha) := by linarith
        have h2 : f R - |Real.log (Vhat / alpha) - f R| ≤ f (16 * (n : ℝ)) := by
          linarith [hfR_mem.2, abs_nonneg (Real.log (Vhat / alpha) - f R)]
        have h3 : f R - |Real.log (Vhat / alpha) - f R| ≤
            min (f (16 * (n : ℝ))) (Real.log (Vhat / alpha)) := le_min h2 h1
        linarith [le_max_right (f 0) (min (f (16 * (n : ℝ))) (Real.log (Vhat / alpha)))]
      · have h1 : min (f (16 * (n : ℝ))) (Real.log (Vhat / alpha)) ≤ Real.log (Vhat / alpha) :=
          min_le_right _ _
        have h2 : f 0 ≤ f R + |Real.log (Vhat / alpha) - f R| := by
          linarith [hfR_mem.1, abs_nonneg (Real.log (Vhat / alpha) - f R)]
        have h3 : max (f 0) (min (f (16 * (n : ℝ))) (Real.log (Vhat / alpha))) ≤
            f R + |Real.log (Vhat / alpha) - f R| := max_le h2 (by linarith)
        linarith
    -- Bound `|log (Vhat / alpha) - f R| ≤ 3 * eps` via Part 1!
    have hlog_err : |Real.log (Vhat / alpha) - f R| ≤ 3 * eps := by
      have hdecomp : Real.log (Vhat / alpha) - f R =
          Real.log (1 + (Vhat / V - 1)) + Real.log (1 + (V / (alpha * Real.exp (f R)) - 1)) := by
        have h1 : 1 + (Vhat / V - 1) = Vhat / V := by ring
        have h2 : 1 + (V / (alpha * Real.exp (f R)) - 1) = V / (alpha * Real.exp (f R)) := by ring
        rw [h1, h2, ← Real.log_mul (ne_of_gt (div_pos hVhat hV))
          (ne_of_gt (div_pos hV (mul_pos hα (Real.exp_pos _))))]
        have h3 : (Vhat / V) * (V / (alpha * Real.exp (f R))) = (Vhat / alpha) / Real.exp (f R) := by
          field_simp [ne_of_gt hV, ne_of_gt hα, ne_of_gt (Real.exp_pos (f R))]
        rw [h3, Real.log_div (ne_of_gt (div_pos hVhat hα)) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
      have hlin : ∀ x : ℝ, |x| ≤ 1 / 2 → |Real.log (1 + x)| ≤ 2 * |x| := by
        intro x hx
        have hpos : 0 < 1 + x := by linarith [(abs_le.mp hx).1]
        rw [abs_le]
        constructor
        · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
          rw [Real.log_inv] at hlog
          have hfrac : (1 + x)⁻¹ - 1 = -x / (1 + x) := by field_simp [ne_of_gt hpos]; ring
          rw [hfrac] at hlog
          have hbound : -x / (1 + x) ≤ 2 * |x| := by
            rw [div_le_iff₀ hpos]
            rcases le_total 0 x with h | h
            · rw [abs_of_nonneg h]; nlinarith [(abs_le.mp hx).1]
            · rw [abs_of_nonpos h]; nlinarith [(abs_le.mp hx).1]
          linarith
        · linarith [Real.log_le_sub_one_of_pos hpos, le_abs_self x, abs_nonneg x]
      rw [hdecomp]
      have hb1 := hlin (Vhat / V - 1) (le_trans hVhatrel heps_le)
      have hb2 := hlin (V / (alpha * Real.exp (f R)) - 1) (by linarith)
      calc |Real.log (1 + (Vhat / V - 1)) + Real.log (1 + (V / (alpha * Real.exp (f R)) - 1))|
          ≤ |Real.log (1 + (Vhat / V - 1))| + |Real.log (1 + (V / (alpha * Real.exp (f R)) - 1))| :=
            abs_add_le _ _
        _ ≤ 2 * |Vhat / V - 1| + 2 * |V / (alpha * Real.exp (f R)) - 1| := add_le_add hb1 hb2
        _ ≤ 2 * eps + 2 * (eps / 2) := by linarith
        _ = 3 * eps := by ring
    -- Invert MVT: `L * |Rhat - R| ≤ |f Rhat - f R| ≤ 3 * eps`
    have hL_abs : L * |Rhat - R| ≤ |f Rhat - f R| := by
      rcases le_total R Rhat with h | h
      · have h1 := hmvt R Rhat hR hRhat_mem h
        rw [abs_of_nonneg (sub_nonneg.mpr h),
            abs_of_nonneg (le_trans (mul_nonneg (le_of_lt hL_pos) (sub_nonneg.mpr h)) h1)]
        exact h1
      · have h1 := hmvt Rhat R hRhat_mem hR h
        rw [abs_sub_comm Rhat R, abs_sub_comm (f Rhat) (f R),
            abs_of_nonneg (sub_nonneg.mpr h),
            abs_of_nonneg (le_trans (mul_nonneg (le_of_lt hL_pos) (sub_nonneg.mpr h)) h1)]
        exact h1
    have hfinal : |Rhat - R| ≤ (3 / 64 : ℝ) * Real.sqrt (n : ℝ) := by
      have h1 : L * |Rhat - R| ≤ 3 * eps := by rw [hfRhat] at hL_abs; linarith
      have h2 : |Rhat - R| ≤ (3 * eps) / L := (le_div_iff₀' hL_pos).mpr h1
      have h3 : (3 * eps) / L = (3 / 64 : ℝ) * Real.sqrt (n : ℝ) := by
        dsimp only [L]; field_simp [ne_of_gt heps, ne_of_gt hsqn_pos]
      rwa [h3] at h2
    rw [hstat_eq]
    exact ⟨hfinal, by linarith⟩

end SuperquadVolLB
