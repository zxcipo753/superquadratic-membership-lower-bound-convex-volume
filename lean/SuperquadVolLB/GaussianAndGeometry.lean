module

public import SuperquadVolLB.Defs
public import SuperquadVolLB.SpecDefs
public import SuperquadVolLB.OracleModel
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

/-!
# SuperquadVolLB.GaussianAndGeometry

Section 2 of `M2_21 v1.1.0`:
- **Lemma 2.1 (`lem:gauss-basic`)**: Standard Gaussian tail upper/lower bounds, quadratic
  MGF `E[e^{s‖Γ‖²}] = (1 - 2s)^{-n/2}`, norm tail `Pr(‖Γ‖ > 2√n) ≤ exp(-(1 - (1/2) log 2) n)`,
  vector MGF `E[e^{v ⬝ᵥ Z}] = e^{‖v‖²/2}`, exact 1D moments `E[Z]=0, E[Z²]=1, E[Z³]=0, E[Z⁴]=3`,
  and exact independent inner-product 4th moment `E[(G ⬝ᵥ H)⁴] = 3 n (n + 2)`.
- **Lemma 2.2 (`lem:promise`)**: Deterministic two-block and single-block geometric sandwiching
  inclusions on `EventNorm ∩ EventSup` / `EventRnd`, plus the unconditioned `E_norm^c` union bound.
- **Lemma 2.3 (`lem:extra-coord`)**: Exact Lebesgue-measure two-block volume identity
  `volume (twoBlockBodyOfSupport hX hY) = (2 / (n + 1)) * volume (gaugeBall ((hX + hY) / 2))`.
-/

namespace SuperquadVolLB

open scoped BigOperators Matrix Pointwise
open MeasureTheory ProbabilityTheory SuperquadVolLB.SpecDefs

/-! ### Elementary Euclidean Helpers -/

lemma sqNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma eucNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ eucNorm x :=
  Real.sqrt_nonneg _

lemma eucNorm_sq {n : ℕ} (x : Fin n → ℝ) : (eucNorm x) ^ 2 = sqNorm x :=
  Real.sq_sqrt (sqNorm_nonneg x)

lemma sqNorm_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    sqNorm (c • x) = c ^ 2 * sqNorm x := by
  unfold sqNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma eucNorm_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    eucNorm (c • x) = |c| * eucNorm x := by
  unfold eucNorm
  rw [sqNorm_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma dotProduct_le_eucNorm_mul {n : ℕ} (x y : Fin n → ℝ) :
    |dotProduct x y| ≤ eucNorm x * eucNorm y := by
  have hcs : (dotProduct x y) ^ 2 ≤ sqNorm x * sqNorm y := by
    unfold dotProduct sqNorm
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have h1 : Real.sqrt ((dotProduct x y) ^ 2) ≤ Real.sqrt (sqNorm x * sqNorm y) :=
    Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sqNorm_nonneg x)] at h1
  exact h1

lemma eucNorm_add_le {n : ℕ} (x y : Fin n → ℝ) :
    eucNorm (x + y) ≤ eucNorm x + eucNorm y := by
  have hsq : sqNorm (x + y) ≤ (eucNorm x + eucNorm y) ^ 2 := by
    have hexp : sqNorm (x + y) = sqNorm x + 2 * dotProduct x y + sqNorm y := by
      unfold sqNorm dotProduct
      simp only [Pi.add_apply]
      calc ∑ i : Fin n, (x i + y i) ^ 2
          = ∑ i : Fin n, ((x i) ^ 2 + 2 * (x i * y i) + (y i) ^ 2) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i, (x i) ^ 2) + 2 * (∑ i, x i * y i) + ∑ i, (y i) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have hdot : dotProduct x y ≤ eucNorm x * eucNorm y :=
      le_trans (le_abs_self _) (dotProduct_le_eucNorm_mul x y)
    rw [hexp, add_sq, eucNorm_sq, eucNorm_sq]
    linarith
  calc eucNorm (x + y) = Real.sqrt (sqNorm (x + y)) := rfl
    _ ≤ Real.sqrt ((eucNorm x + eucNorm y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = eucNorm x + eucNorm y := Real.sqrt_sq (add_nonneg (eucNorm_nonneg x) (eucNorm_nonneg y))

lemma eucNorm_sub_le {n : ℕ} (x y : Fin n → ℝ) :
    eucNorm (x - y) ≤ eucNorm x + eucNorm y := by
  have hneg : eucNorm (-y) = eucNorm y := by
    unfold eucNorm sqNorm; congr 1; exact Finset.sum_congr rfl fun i _ => by simp
  rw [sub_eq_add_neg, ← hneg]
  exact eucNorm_add_le x (-y)

lemma eucNorm_zero {n : ℕ} : eucNorm (0 : Fin n → ℝ) = 0 := by
  simp [eucNorm, sqNorm]

lemma eucNorm_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) : eucNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsq : sqNorm x = 0 := by rw [← eucNorm_sq, h]; ring
    funext i
    have h0 : (x i) ^ 2 = 0 := by
      have hle := Finset.single_le_sum (f := fun j => (x j) ^ 2)
        (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      unfold sqNorm at hsq
      linarith [sq_nonneg (x i)]
    exact sq_eq_zero_iff.mp h0
  · intro h; subst h; exact eucNorm_zero

/-! ### Lemma 2.1 (`lem:gauss-basic`): Standard Gaussian Tails, MGFs & Moments -/

lemma gaussianReal_zero_one_apply (s : Set ℝ) :
    (gaussianReal 0 1 s).toReal = ∫ t in s, gaussianPDFReal 0 1 t := by
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero s]
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussianPDFReal_nonneg 0 1 _)]

/-- Lemma 2.1(1): For all `z ≥ 0`, `Pr(Z > z) ≤ exp(-z² / 2)`. -/
theorem gauss_tail_upper (z : ℝ) (hz : 0 ≤ z) :
    (gaussianReal 0 1 (Set.Ioi z)).toReal ≤ Real.exp (-(z ^ 2) / 2) := by
  have hmgf : ∫ x, Real.exp (z * x) ∂(gaussianReal 0 1) = Real.exp (z ^ 2 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))) z
    simpa [mgf] using h
  have hint : Integrable (fun x : ℝ => Real.exp (z * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal z
  have hmarkov : Real.exp (z ^ 2) * (gaussianReal 0 1 (Set.Ioi z)).toReal ≤
      ∫ x, Real.exp (z * x) ∂(gaussianReal 0 1) := by
    have h1 : Real.exp (z ^ 2) * (gaussianReal 0 1 (Set.Ioi z)).toReal =
        ∫ _ in Set.Ioi z, Real.exp (z ^ 2) ∂(gaussianReal 0 1) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    rw [h1]
    calc ∫ _ in Set.Ioi z, Real.exp (z ^ 2) ∂(gaussianReal 0 1)
        ≤ ∫ x in Set.Ioi z, Real.exp (z * x) ∂(gaussianReal 0 1) := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
            measurableSet_Ioi fun x hx => ?_
          apply Real.exp_le_exp.mpr
          have hxgt : z < x := hx
          nlinarith
      _ ≤ ∫ x, Real.exp (z * x) ∂(gaussianReal 0 1) :=
          setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ => le_of_lt (Real.exp_pos _))
  rw [hmgf] at hmarkov
  have hpos : 0 < Real.exp (z ^ 2) := Real.exp_pos _
  have hdiv : (gaussianReal 0 1 (Set.Ioi z)).toReal ≤ Real.exp (z ^ 2 / 2) / Real.exp (z ^ 2) :=
    (le_div_iff₀' hpos).mpr hmarkov
  rw [← Real.exp_sub] at hdiv
  convert hdiv using 2
  ring

/-- Lemma 2.1(2): For all `z ≥ 1`, `Pr(Z > z) ≥ (exp(-3/2) / √(2π)) * z⁻¹ * exp(-z²/2)`. -/
theorem gauss_tail_lower (z : ℝ) (hz : 1 ≤ z) :
    Real.exp (-(3 / 2 : ℝ)) / Real.sqrt (2 * Real.pi) * z⁻¹ * Real.exp (-(z ^ 2) / 2) ≤
      (gaussianReal 0 1 (Set.Ioi z)).toReal := by
  rw [gaussianReal_zero_one_apply]
  have hzpos : 0 < z := by linarith
  have hsub : Set.Ioc z (z + z⁻¹) ⊆ Set.Ioi z := fun x hx => hx.1
  have hle_set : ∫ t in Set.Ioc z (z + z⁻¹), gaussianPDFReal 0 1 t ≤
      ∫ t in Set.Ioi z, gaussianPDFReal 0 1 t :=
    setIntegral_mono_set (integrable_gaussianPDFReal 0 1).integrableOn
      (Filter.Eventually.of_forall fun _ => gaussianPDFReal_nonneg 0 1 _)
      (Filter.Eventually.of_forall hsub)
  have hconst_le : ∀ t ∈ Set.Ioc z (z + z⁻¹),
      gaussianPDFReal 0 1 (z + z⁻¹) ≤ gaussianPDFReal 0 1 t := by
    intro t ht
    simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have ht1 : z < t := ht.1
    have ht2 : t ≤ z + z⁻¹ := ht.2
    have hsq : t ^ 2 ≤ (z + z⁻¹) ^ 2 := by nlinarith
    linarith
  have hmono : ∫ _ in Set.Ioc z (z + z⁻¹), gaussianPDFReal 0 1 (z + z⁻¹) ≤
      ∫ t in Set.Ioc z (z + z⁻¹), gaussianPDFReal 0 1 t :=
    setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc hconst_le
  have hval : ∫ _ in Set.Ioc z (z + z⁻¹), gaussianPDFReal 0 1 (z + z⁻¹) =
      z⁻¹ * gaussianPDFReal 0 1 (z + z⁻¹) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith [inv_nonneg.mpr (le_of_lt hzpos)])]
    ring
  have hpt : Real.exp (-(3 / 2 : ℝ)) / Real.sqrt (2 * Real.pi) * z⁻¹ * Real.exp (-(z ^ 2) / 2) ≤
      z⁻¹ * gaussianPDFReal 0 1 (z + z⁻¹) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
    have hsq_exp : (z + z⁻¹) ^ 2 = z ^ 2 + 2 + (z⁻¹) ^ 2 := by
      field_simp [ne_of_gt hzpos]; ring
    have hinv_le : (z⁻¹) ^ 2 ≤ 1 := by
      have : z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz
      nlinarith [inv_nonneg.mpr (le_of_lt hzpos)]
    have hexp_le : Real.exp (-(3 / 2 : ℝ)) * Real.exp (-(z ^ 2) / 2) ≤
        Real.exp (-((z + z⁻¹) ^ 2) / 2) := by
      rw [← Real.exp_add, hsq_exp]
      apply Real.exp_le_exp.mpr
      linarith
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    calc Real.exp (-(3 / 2 : ℝ)) / Real.sqrt (2 * Real.pi) * z⁻¹ * Real.exp (-(z ^ 2) / 2)
        = z⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(3 / 2 : ℝ)) * Real.exp (-(z ^ 2) / 2))) := by
          ring
      _ ≤ z⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((z + z⁻¹) ^ 2) / 2)) := by
          gcongr
  linarith

/-- 1D quadratic Gaussian MGF: `∫ x, exp(s * x²) ∂(gaussianReal 0 1) = (1 - 2s)^{-1/2}` for `s < 1/2`. -/
lemma gauss_1d_sq_mgf {s : ℝ} (hs : s < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (s * x ^ 2)) (gaussianReal 0 1) ∧
    ∫ x, Real.exp (s * x ^ 2) ∂(gaussianReal 0 1) = (1 - 2 * s) ^ (-(1 / 2 : ℝ)) := by
  have hb : 0 < (1 - 2 * s) / 2 := by linarith
  have hpdf : ∀ x : ℝ, gaussianPDFReal 0 1 x * Real.exp (s * x ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * s) / 2) * x ^ 2) := by
    intro x
    simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hint_vol : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * Real.exp (s * x ^ 2)) volume := by
    have h1 : Integrable (fun x : ℝ => Real.exp (-((1 - 2 * s) / 2) * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq hb
    have h2 := h1.const_mul (Real.sqrt (2 * Real.pi))⁻¹
    exact h2.congr (Filter.Eventually.of_forall fun x => (hpdf x).symm)
  have hint : Integrable (fun x : ℝ => Real.exp (s * x ^ 2)) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
      (measurable_gaussianPDF 0 1) (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    simpa [toReal_gaussianPDF, mul_comm] using hint_vol
  refine ⟨hint, ?_⟩
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussianPDF 0 1) (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul, hpdf]
  rw [integral_const_mul, integral_gaussian ((1 - 2 * s) / 2)]
  have h1s : 0 < 1 - 2 * s := by linarith
  have hdiv : Real.pi / ((1 - 2 * s) / 2) = (2 * Real.pi) / (1 - 2 * s) := by
    field_simp [ne_of_gt h1s]
  rw [hdiv, Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    ← mul_div_assoc, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by positivity))), one_div,
    ← Real.rpow_neg_one, Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt h1s)]
  congr 1; ring

/-- Lemma 2.1(3a): `n`-dimensional quadratic Gaussian MGF `E[e^{s‖Γ‖²}] = (1 - 2s)^{-n/2}`
for all `s < 1/2`. -/
theorem gauss_vec_sq_mgf (n : ℕ) {s : ℝ} (hs : s < 1 / 2) :
    Integrable (fun x : Fin n → ℝ => Real.exp (s * sqNorm x)) (stdVecMeasure n) ∧
    ∫ x, Real.exp (s * sqNorm x) ∂(stdVecMeasure n) = (1 - 2 * s) ^ (-(n : ℝ) / 2) := by
  have h1d := gauss_1d_sq_mgf hs
  have hfac : ∀ x : Fin n → ℝ, Real.exp (s * sqNorm x) = ∏ i : Fin n, Real.exp (s * (x i) ^ 2) := by
    intro x; unfold sqNorm; rw [Finset.mul_sum, Real.exp_sum]
  have hint_prod : Integrable (fun x : Fin n → ℝ => ∏ i : Fin n, Real.exp (s * (x i) ^ 2))
      (stdVecMeasure n) := by
    unfold stdVecMeasure
    exact Integrable.fintype_prod (f := fun (_ : Fin n) (t : ℝ) => Real.exp (s * t ^ 2))
      (fun _ => h1d.1)
  have hint : Integrable (fun x : Fin n → ℝ => Real.exp (s * sqNorm x)) (stdVecMeasure n) :=
    hint_prod.congr (Filter.Eventually.of_forall fun x => (hfac x).symm)
  refine ⟨hint, ?_⟩
  rw [show (fun x : Fin n → ℝ => Real.exp (s * sqNorm x)) =
      fun x => ∏ i : Fin n, Real.exp (s * (x i) ^ 2) from funext hfac]
  unfold stdVecMeasure
  rw [integral_fintype_prod_eq_pow (f := fun t : ℝ => Real.exp (s * t ^ 2))]
  simp only [h1d.2, Fintype.card_fin]
  have h1s : 0 < 1 - 2 * s := by linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h1s)]
  congr 1; ring

/-- Lemma 2.1(3b): `Pr(‖Γ‖ > 2√n) ≤ exp(-(1 - (1/2) log 2) n)`. -/
theorem gauss_vec_norm_tail (n : ℕ) :
    (stdVecMeasure n {x | 2 * Real.sqrt (n : ℝ) < eucNorm x}).toReal ≤
      Real.exp (-(1 - (1 / 2 : ℝ) * Real.log 2) * (n : ℝ)) := by
  have hmgf := gauss_vec_sq_mgf n (s := (1 / 4 : ℝ)) (by norm_num)
  have hset_meas : MeasurableSet {x : Fin n → ℝ | 2 * Real.sqrt (n : ℝ) < eucNorm x} := by
    have hcont : Continuous (eucNorm (n := n)) := by
      unfold eucNorm sqNorm
      exact Continuous.sqrt (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
    exact measurableSet_lt measurable_const hcont.measurable
  have hmarkov : Real.exp (n : ℝ) *
      (stdVecMeasure n {x | 2 * Real.sqrt (n : ℝ) < eucNorm x}).toReal ≤
      ∫ x, Real.exp ((1 / 4 : ℝ) * sqNorm x) ∂(stdVecMeasure n) := by
    have h1 : Real.exp (n : ℝ) *
        (stdVecMeasure n {x | 2 * Real.sqrt (n : ℝ) < eucNorm x}).toReal =
        ∫ _ in {x | 2 * Real.sqrt (n : ℝ) < eucNorm x}, Real.exp (n : ℝ) ∂(stdVecMeasure n) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    rw [h1]
    calc ∫ _ in {x | 2 * Real.sqrt (n : ℝ) < eucNorm x}, Real.exp (n : ℝ) ∂(stdVecMeasure n)
        ≤ ∫ x in {x | 2 * Real.sqrt (n : ℝ) < eucNorm x},
            Real.exp ((1 / 4 : ℝ) * sqNorm x) ∂(stdVecMeasure n) := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) hmgf.1.integrableOn
            hset_meas fun x hx => ?_
          apply Real.exp_le_exp.mpr
          have hlt : 2 * Real.sqrt (n : ℝ) < eucNorm x := hx
          have hsq : (2 * Real.sqrt (n : ℝ)) ^ 2 ≤ (eucNorm x) ^ 2 := by
            nlinarith [Real.sqrt_nonneg (n : ℝ), eucNorm_nonneg x]
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), eucNorm_sq] at hsq
          linarith
      _ ≤ ∫ x, Real.exp ((1 / 4 : ℝ) * sqNorm x) ∂(stdVecMeasure n) :=
          setIntegral_le_integral hmgf.1 (Filter.Eventually.of_forall fun _ => le_of_lt (Real.exp_pos _))
  rw [hmgf.2] at hmarkov
  have hval : (1 - 2 * (1 / 4 : ℝ)) ^ (-(n : ℝ) / 2) = Real.exp ((1 / 2 : ℝ) * Real.log 2 * (n : ℝ)) := by
    rw [show (1 - 2 * (1 / 4 : ℝ) : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rw [hval] at hmarkov
  have hpos : 0 < Real.exp (n : ℝ) := Real.exp_pos _
  have hdiv := (le_div_iff₀' hpos).mpr hmarkov
  rw [← Real.exp_sub] at hdiv
  convert hdiv using 2
  ring

/-- Vector MGF of standard multivariate Gaussian: `E[exp(v ⬝ᵥ x)] = exp(‖v‖² / 2)`. -/
lemma gauss_vec_mgf {n : ℕ} (v : Fin n → ℝ) :
    Integrable (fun x : Fin n → ℝ => Real.exp (dotProduct v x)) (stdVecMeasure n) ∧
    ∫ x, Real.exp (dotProduct v x) ∂(stdVecMeasure n) = Real.exp (sqNorm v / 2) := by
  have hfac : ∀ x : Fin n → ℝ, Real.exp (dotProduct v x) = ∏ i : Fin n, Real.exp (v i * x i) := by
    intro x; unfold dotProduct; exact Real.exp_sum Finset.univ _
  have hint_prod : Integrable (fun x : Fin n → ℝ => ∏ i : Fin n, Real.exp (v i * x i))
      (stdVecMeasure n) := by
    unfold stdVecMeasure
    exact Integrable.fintype_prod (f := fun (i : Fin n) (t : ℝ) => Real.exp (v i * t))
      (fun i => integrable_exp_mul_gaussianReal (v i))
  have hint : Integrable (fun x : Fin n → ℝ => Real.exp (dotProduct v x)) (stdVecMeasure n) :=
    hint_prod.congr (Filter.Eventually.of_forall fun x => (hfac x).symm)
  refine ⟨hint, ?_⟩
  rw [show (fun x : Fin n → ℝ => Real.exp (dotProduct v x)) =
      fun x => ∏ i : Fin n, Real.exp (v i * x i) from funext hfac]
  unfold stdVecMeasure
  rw [integral_fintype_prod_eq_prod (E := fun _ : Fin n => ℝ) (f := fun i t => Real.exp (v i * t))]
  have h1d : ∀ i : Fin n, ∫ t, Real.exp (v i * t) ∂(gaussianReal 0 1) = Real.exp ((v i) ^ 2 / 2) := by
    intro i
    have h := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))) (v i)
    simpa [mgf] using h
  simp only [h1d, ← Real.exp_sum, ← Finset.sum_div]
  rfl

/-! ### Exact 1D & Multivariate Gaussian Polynomial Moments -/

lemma gauss_1d_pow_integrable (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  have hmem : MemLp (id : ℝ → ℝ) (k : NNReal) (gaussianReal 0 1) := memLp_id_gaussianReal k
  by_cases hk : k = 0
  · subst hk; simp
  · have h1 := hmem.integrable_norm_rpow (by positivity) (by simp)
    have hle : ∀ x : ℝ, ‖x ^ k‖ ≤ ‖(id x)‖ ^ (k : ℝ) := by
      intro x; simp [Real.rpow_natCast]
    exact h1.mono' (aestronglyMeasurable_id.pow k) (Filter.Eventually.of_forall hle)

lemma gauss_1d_mean : ∫ x : ℝ, x ∂(gaussianReal 0 1) = 0 :=
  integral_id_gaussianReal

lemma gauss_1d_second_moment : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))
  rw [variance_eq_integral (X := fun x : ℝ => x) aemeasurable_id] at hv
  simpa [integral_id_gaussianReal] using hv

lemma gauss_1d_odd_moment (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k + 1) ∂(gaussianReal 0 1) = 0 := by
  have hsym : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : NNReal))
  have h1 : ∫ x : ℝ, x ^ (2 * k + 1) ∂(gaussianReal 0 1) =
      ∫ x : ℝ, (-x) ^ (2 * k + 1) ∂(gaussianReal 0 1) := by
    conv_lhs => rw [← hsym]
    rw [integral_map (f := fun x : ℝ => x ^ (2 * k + 1))
      measurable_neg.aemeasurable ((measurable_id.pow_const _).aestronglyMeasurable)]
  have hneg : (fun x : ℝ => (-x) ^ (2 * k + 1)) = fun x => -(x ^ (2 * k + 1)) := by
    funext x; rw [Odd.neg_pow ⟨k, rfl⟩]
  rw [hneg, integral_neg] at h1
  linarith

lemma gauss_1d_fourth_moment : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  -- Integration by parts on `f(x) = -x^3 * gaussianPDFReal 0 1 x`:
  -- `f'(x) = (x^4 - 3 x^2) * gaussianPDFReal 0 1 x`, and `f(±R) → 0` as `R → ∞`.
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => -t ^ 3 * gaussianPDFReal 0 1 t)
        ((x ^ 4 - 3 * x ^ 2) * gaussianPDFReal 0 1 x) x := by
    intro x
    have hpdf : HasDerivAt (fun t : ℝ => gaussianPDFReal 0 1 t)
        (-x * gaussianPDFReal 0 1 x) x := by
      have hdef : (fun t : ℝ => gaussianPDFReal 0 1 t) =
          fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
        funext t; simp [gaussianPDFReal_def]
      rw [hdef]
      have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
        convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1; ring
      have h2 := ((Real.hasDerivAt_exp _).comp x h1).const_mul (Real.sqrt (2 * Real.pi))⁻¹
      have h2' : HasDerivAt (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2))
          ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(x ^ 2) / 2) * -x)) x := h2
      convert h2' using 1
      simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]; ring
    have hpow : HasDerivAt (fun t : ℝ => -t ^ 3) (-3 * x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).neg using 1; ring
    have hmul := hpow.mul hpdf
    convert hmul using 1; ring
  have hint_diff : Integrable (fun x : ℝ => (x ^ 4 - 3 * x ^ 2) * gaussianPDFReal 0 1 x) volume := by
    have h4 := gauss_1d_pow_integrable 4
    have h2 := (gauss_1d_pow_integrable 2).const_mul 3
    have hsub := h4.sub h2
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
      (measurable_gaussianPDF 0 1) (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)] at hsub
    simpa [toReal_gaussianPDF, mul_comm] using hsub
  have hlim_pos : Filter.Tendsto (fun t : ℝ => -t ^ 3 * gaussianPDFReal 0 1 t) Filter.atTop (nhds 0) := by
    have hdef : (fun t : ℝ => -t ^ 3 * gaussianPDFReal 0 1 t) =
        fun t => -((Real.sqrt (2 * Real.pi))⁻¹ * (t ^ 3 * Real.exp (-(t ^ 2) / 2))) := by
      funext t; simp [gaussianPDFReal_def]; ring
    rw [hdef]
    have h0 : Filter.Tendsto (fun t : ℝ => t ^ 3 * Real.exp (-(t ^ 2) / 2)) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun t => 24 * t⁻¹) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
        have hexp : (t ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by
          have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at hsum
          nlinarith
        have hpos : 0 < Real.exp (t ^ 2 / 2) := Real.exp_pos _
        rw [show -(t ^ 2) / 2 = -(t ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_iff₀ hpos]
        have h1 : t ^ 3 ≤ 24 * t⁻¹ * ((t ^ 2 / 2) ^ 2 / 2) := by
          field_simp [ne_of_gt (by linarith : 0 < t)]; nlinarith
        exact le_trans h1 (mul_le_mul_of_nonneg_left hexp (by positivity))
      · simpa using (tendsto_inv_atTop_zero.const_mul (24 : ℝ))
    simpa using (h0.const_mul (Real.sqrt (2 * Real.pi))⁻¹).neg
  have hlim_neg : Filter.Tendsto (fun t : ℝ => -t ^ 3 * gaussianPDFReal 0 1 t) Filter.atBot (nhds 0) := by
    have hsym : (fun t : ℝ => -t ^ 3 * gaussianPDFReal 0 1 t) =
        fun t => -((-(-t) ^ 3) * gaussianPDFReal 0 1 (-t)) := by
      funext t
      simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one, neg_sq]
      ring
    rw [hsym]
    simpa using (hlim_pos.comp Filter.tendsto_neg_atBot_atTop).neg
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv hint_diff hlim_neg hlim_pos
  rw [sub_self] at hzero
  have hrew : ∫ x : ℝ, (x ^ 4 - 3 * x ^ 2) * gaussianPDFReal 0 1 x =
      ∫ x : ℝ, (x ^ 4 - 3 * x ^ 2) ∂(gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDF 0 1) (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    simp [toReal_gaussianPDF, mul_comm]
  rw [hrew, integral_sub (gauss_1d_pow_integrable 4) ((gauss_1d_pow_integrable 2).const_mul 3),
    integral_const_mul, gauss_1d_second_moment] at hzero
  linarith

/-- Coordinate-product integrability on `stdVecMeasure n`. -/
lemma stdVec_coord_pow_integrable {n : ℕ} (p : Fin n → ℕ) :
    Integrable (fun x : Fin n → ℝ => ∏ i : Fin n, (x i) ^ (p i)) (stdVecMeasure n) := by
  unfold stdVecMeasure
  exact Integrable.fintype_prod (f := fun (i : Fin n) (t : ℝ) => t ^ (p i))
    (fun i => gauss_1d_pow_integrable (p i))

/-- Exact fourth moment of inner product of two independent standard Gaussian vectors:
`E[(G ⬝ᵥ H)⁴] = 3 n (n + 2)` (used in Lemma 4.4). -/
theorem gauss_inner_fourth_moment (n : ℕ) :
    ∫ p : (Fin n → ℝ) × (Fin n → ℝ), (dotProduct p.1 p.2) ^ 4
      ∂((stdVecMeasure n).prod (stdVecMeasure n)) = 3 * (n : ℝ) * ((n : ℝ) + 2) := by
  -- Expand `(∑ i, g_i h_i)^4 = ∑ a b c d, (g_a g_b g_c g_d) * (h_a h_b h_c h_d)`
  have h1_int : ∀ a b c d : Fin n,
      Integrable (fun g : Fin n → ℝ => g a * g b * g c * g d) (stdVecMeasure n) := by
    intro a b c d
    let deg : Fin n → ℕ := fun i =>
      (if i = a then 1 else 0) + (if i = b then 1 else 0) +
      (if i = c then 1 else 0) + (if i = d then 1 else 0)
    have hEq : (fun g : Fin n → ℝ => g a * g b * g c * g d) =
        fun g => ∏ i : Fin n, (g i) ^ (deg i) := by
      funext g
      simp only [deg, pow_add, Finset.prod_mul_distrib]
      have hsingle : ∀ k : Fin n, ∏ i : Fin n, (g i) ^ (if i = k then 1 else 0) = g k := by
        intro k
        rw [Finset.prod_eq_single k]
        · simp
        · intro i _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hsingle a, hsingle b, hsingle c, hsingle d]
    rw [hEq]
    exact stdVec_coord_pow_integrable deg
  have h1_val : ∀ a b c d : Fin n,
      ∫ g : Fin n → ℝ, g a * g b * g c * g d ∂(stdVecMeasure n) =
        (if a = b ∧ c = d then 1 else 0) +
        (if a = c ∧ b = d then 1 else 0) +
        (if a = d ∧ b = c then 1 else 0) := by
    intro a b c d
    let deg : Fin n → ℕ := fun i =>
      (if i = a then 1 else 0) + (if i = b then 1 else 0) +
      (if i = c then 1 else 0) + (if i = d then 1 else 0)
    have hEq : (fun g : Fin n → ℝ => g a * g b * g c * g d) =
        fun g => ∏ i : Fin n, (g i) ^ (deg i) := by
      funext g
      simp only [deg, pow_add, Finset.prod_mul_distrib]
      have hsingle : ∀ k : Fin n, ∏ i : Fin n, (g i) ^ (if i = k then 1 else 0) = g k := by
        intro k; rw [Finset.prod_eq_single k] <;> simp_all
      rw [hsingle a, hsingle b, hsingle c, hsingle d]
    rw [hEq]
    unfold stdVecMeasure
    rw [integral_fintype_prod_eq_prod (E := fun _ : Fin n => ℝ) (f := fun i t => t ^ (deg i))]
    have hmom : ∀ m : ℕ, m ≤ 4 →
        ∫ x : ℝ, x ^ m ∂(gaussianReal 0 1) =
          if m = 0 then 1 else if m = 2 then 1 else if m = 4 then 3 else 0 := by
      intro m hm
      match m with
      | 0 => simp
      | 1 => simp
      | 2 => exact gauss_1d_second_moment
      | 3 => exact gauss_1d_odd_moment 1
      | 4 => exact gauss_1d_fourth_moment
    have hprod_eval : ∀ i : Fin n,
        ∫ x : ℝ, x ^ (deg i) ∂(gaussianReal 0 1) =
          if deg i = 0 then 1 else if deg i = 2 then 1 else if deg i = 4 then 3 else 0 :=
      fun i => hmom (deg i) (by dsimp only [deg]; split_ifs <;> omega)
    simp only [hprod_eval]
    -- Case split on equalities among a, b, c, d!
    by_cases hab : a = b
    · subst hab
      by_cases hcd : c = d
      · subst hcd
        by_cases hac : a = c
        · subst hac
          rw [Finset.prod_eq_single a]
          · simp [deg]; norm_num
          · intro i _ hne; simp [deg, hne]
          · intro h; exact absurd (Finset.mem_univ a) h
        · have h1 : ∏ i : Fin n,
              (if deg i = 0 then (1 : ℝ) else if deg i = 2 then 1 else if deg i = 4 then 3 else 0) =
              1 := by
            refine Finset.prod_eq_one fun i _ => ?_
            by_cases hia : i = a
            · subst hia; simp [deg, hac]
            · by_cases hic : i = c
              · subst hic; simp [deg, Ne.symm hac]
              · simp [deg, hia, hic]
          rw [h1]; simp [hac]
      · have hzero : ∃ i : Fin n, deg i = 1 ∨ deg i = 3 := by
          by_cases hac : a = c
          · refine ⟨d, Or.inl ?_⟩
            subst hac; simp [deg, Ne.symm hcd]
          · refine ⟨c, Or.inl ?_⟩
            simp [deg, Ne.symm hac, hcd]
        rcases hzero with ⟨i0, hi0⟩
        have h0 : ∏ i : Fin n,
            (if deg i = 0 then (1 : ℝ) else if deg i = 2 then 1 else if deg i = 4 then 3 else 0) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
          rcases hi0 with h | h <;> simp [h]
        rw [h0]
        have h1 : ¬ (a = c ∧ a = d) := fun h => hcd (h.1.symm.trans h.2)
        have h2 : ¬ (a = d ∧ a = c) := fun h => hcd (h.2.symm.trans h.1)
        simp [hcd, h1, h2]
    · by_cases hac : a = c
      · subst hac
        by_cases hbd : b = d
        · subst hbd
          have h1 : ∏ i : Fin n,
              (if deg i = 0 then (1 : ℝ) else if deg i = 2 then 1 else if deg i = 4 then 3 else 0) = 1 := by
            refine Finset.prod_eq_one fun i _ => ?_
            by_cases hia : i = a
            · subst hia; simp [deg, hab]
            · by_cases hib : i = b
              · subst hib; simp [deg, Ne.symm hab]
              · simp [deg, hia, hib]
          rw [h1]; simp [hab]
        · have hzero : ∃ i : Fin n, deg i = 1 ∨ deg i = 3 := by
            by_cases had : a = d
            · refine ⟨b, Or.inl ?_⟩; subst had; simp [deg, Ne.symm hab]
            · refine ⟨d, Or.inl ?_⟩; simp [deg, Ne.symm had, Ne.symm hbd]
          rcases hzero with ⟨i0, hi0⟩
          have h0 : ∏ i : Fin n,
              (if deg i = 0 then (1 : ℝ) else if deg i = 2 then 1 else if deg i = 4 then 3 else 0) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
            rcases hi0 with h | h <;> simp [h]
          rw [h0]; simp [hab, hbd, Ne.symm hab]
      · by_cases had : a = d
        · subst had
          by_cases hbc : b = c
          · subst hbc
            have h1 : ∏ i : Fin n,
                (if deg i = 0 then (1 : ℝ) else if deg i = 2 then 1 else if deg i = 4 then 3 else 0) = 1 := by
              refine Finset.prod_eq_one fun i _ => ?_
              by_cases hia : i = a
              · subst hia; simp [deg, hab]
              · by_cases hib : i = b
                · subst hib; simp [deg, Ne.symm hab]
                · simp [deg, hia, hib]
            rw [h1]; simp [hab]
          · have hzero : ∃ i : Fin n, deg i = 1 ∨ deg i = 3 := ⟨b, Or.inl (by simp [deg, Ne.symm hab, hbc])⟩
            rcases hzero with ⟨i0, hi0⟩
            have h0 : ∏ i : Fin n,
                (if deg i = 0 then (1 : ℝ) else if deg i = 2 then 1 else if deg i = 4 then 3 else 0) = 0 := by
              refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
              rcases hi0 with h | h <;> simp [h]
            rw [h0]; simp [hab, hac, hbc]
        · have hzero : deg a = 1 := by simp [deg, hab, hac, had]
          have h0 : ∏ i : Fin n,
              (if deg i = 0 then (1 : ℝ) else if deg i = 2 then 1 else if deg i = 4 then 3 else 0) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
            simp [hzero]
          rw [h0]; simp [hab, hac, had]
  -- Expand `(dotProduct p.1 p.2)^4` into a 4-fold finite sum and integrate term-by-term!
  have hexp : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
      (dotProduct p.1 p.2) ^ 4 =
        ∑ q : Fin n × Fin n × Fin n × Fin n,
          (p.1 q.1 * p.1 q.2.1 * p.1 q.2.2.1 * p.1 q.2.2.2) *
          (p.2 q.1 * p.2 q.2.1 * p.2 q.2.2.1 * p.2 q.2.2.2) := by
    intro p
    unfold dotProduct
    rw [pow_succ, pow_succ, pow_succ, pow_one]
    simp only [Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [show (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (dotProduct p.1 p.2) ^ 4) =
      fun p => ∑ q : Fin n × Fin n × Fin n × Fin n,
        (p.1 q.1 * p.1 q.2.1 * p.1 q.2.2.1 * p.1 q.2.2.2) *
        (p.2 q.1 * p.2 q.2.1 * p.2 q.2.2.1 * p.2 q.2.2.2) from funext hexp]
  rw [integral_finsetSum _ fun q _ => (h1_int q.1 q.2.1 q.2.2.1 q.2.2.2).mul_prod
    (h1_int q.1 q.2.1 q.2.2.1 q.2.2.2)]
  have hterm : ∀ q : Fin n × Fin n × Fin n × Fin n,
      ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
        (p.1 q.1 * p.1 q.2.1 * p.1 q.2.2.1 * p.1 q.2.2.2) *
        (p.2 q.1 * p.2 q.2.1 * p.2 q.2.2.1 * p.2 q.2.2.2)
        ∂((stdVecMeasure n).prod (stdVecMeasure n)) =
      ((if q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2 then (1 : ℝ) else 0) +
       (if q.1 = q.2.2.1 ∧ q.2.1 = q.2.2.2 then 1 else 0) +
       (if q.1 = q.2.2.2 ∧ q.2.1 = q.2.2.1 then 1 else 0)) ^ 2 := by
    intro q
    rw [integral_prod_mul (f := fun g : Fin n → ℝ => g q.1 * g q.2.1 * g q.2.2.1 * g q.2.2.2)
      (g := fun h : Fin n → ℝ => h q.1 * h q.2.1 * h q.2.2.1 * h q.2.2.2)]
    rw [h1_val, sq]
  simp only [hterm, Fintype.sum_prod_type]
  -- Evaluate the finite pairing sum explicitly: equals `3 n^2 + 6 n = 3 n (n + 2)`!
  have hinner : ∀ a : Fin n,
      ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        ((if a = b ∧ c = d then (1 : ℝ) else 0) +
         (if a = c ∧ b = d then 1 else 0) +
         (if a = d ∧ b = c then 1 else 0)) ^ 2 = 3 * (n : ℝ) + 6 := by
    intro a
    have hsq : ∀ b c d : Fin n,
        ((if a = b ∧ c = d then (1 : ℝ) else 0) +
         (if a = c ∧ b = d then 1 else 0) +
         (if a = d ∧ b = c then 1 else 0)) ^ 2 =
        (if a = b ∧ c = d then 1 else 0) +
        (if a = c ∧ b = d then 1 else 0) +
        (if a = d ∧ b = c then 1 else 0) +
        6 * (if b = a ∧ c = a ∧ d = a then 1 else 0) := by
      intro b c d
      have hind_sq : ∀ p q r : Prop, [Decidable p] → [Decidable q] → [Decidable r] →
          ((if p then (1 : ℝ) else 0) + (if q then 1 else 0) + (if r then 1 else 0)) ^ 2 =
          (if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0) +
          2 * (if p ∧ q then 1 else 0) + 2 * (if p ∧ r then 1 else 0) + 2 * (if q ∧ r then 1 else 0) := by
        intro p q r _ _ _; by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;>
          simp [hp, hq, hr] <;> norm_num
      rw [hind_sq]
      have hpq : (a = b ∧ c = d) ∧ (a = c ∧ b = d) ↔ b = a ∧ c = a ∧ d = a :=
        ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨h1.symm, h3.symm, h4.symm.trans h1.symm⟩,
         fun ⟨h1, h2, h3⟩ => ⟨⟨h1.symm, h2.trans h3.symm⟩, ⟨h2.symm, h1.trans h3.symm⟩⟩⟩
      have hpr : (a = b ∧ c = d) ∧ (a = d ∧ b = c) ↔ b = a ∧ c = a ∧ d = a :=
        ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨h1.symm, h4.symm.trans h1.symm, h3.symm⟩,
         fun ⟨h1, h2, h3⟩ => ⟨⟨h1.symm, h2.trans h3.symm⟩, ⟨h3.symm, h1.trans h2.symm⟩⟩⟩
      have hqr : (a = c ∧ b = d) ∧ (a = d ∧ b = c) ↔ b = a ∧ c = a ∧ d = a :=
        ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨h2.trans h3.symm, h1.symm, h3.symm⟩,
         fun ⟨h1, h2, h3⟩ => ⟨⟨h2.symm, h1.trans h3.symm⟩, ⟨h3.symm, h1.trans h2.symm⟩⟩⟩
      simp only [hpq, hpr, hqr]
      ring
    simp_rw [hsq, Finset.sum_add_distrib]
    have s1 : ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, (if a = b ∧ c = d then (1 : ℝ) else 0) = n := by
      have hite : ∀ b c d : Fin n, (if a = b ∧ c = d then (1 : ℝ) else 0) =
          (if b = a then 1 else 0) * (if d = c then 1 else 0) := by
        intro b c d; by_cases h1 : a = b <;> by_cases h2 : c = d <;> simp [h1, h2, eq_comm]
      simp only [hite, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have s2 : ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, (if a = c ∧ b = d then (1 : ℝ) else 0) = n := by
      have hite : ∀ b c d : Fin n, (if a = c ∧ b = d then (1 : ℝ) else 0) =
          (if c = a then 1 else 0) * (if d = b then 1 else 0) := by
        intro b c d; by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2, eq_comm]
      simp only [hite, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have s3 : ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, (if a = d ∧ b = c then (1 : ℝ) else 0) = n := by
      have hite : ∀ b c d : Fin n, (if a = d ∧ b = c then (1 : ℝ) else 0) =
          (if c = b then 1 else 0) * (if d = a then 1 else 0) := by
        intro b c d; by_cases h1 : a = d <;> by_cases h2 : b = c <;> simp [h1, h2, eq_comm]
      simp only [hite, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have s4 : ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, (6 : ℝ) * (if b = a ∧ c = a ∧ d = a then 1 else 0) = 6 := by
      have hite : ∀ b c d : Fin n, (if b = a ∧ c = a ∧ d = a then (1 : ℝ) else 0) =
          (if b = a then 1 else 0) * ((if c = a then 1 else 0) * (if d = a then 1 else 0)) := by
        intro b c d; by_cases h1 : b = a <;> by_cases h2 : c = a <;> by_cases h3 : d = a <;> simp [h1, h2, h3]
      simp only [hite, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
    rw [s1, s2, s3, s4]; ring
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### Lemma 2.2 (`lem:promise`): Geometric Promise Sandwiching & Norm Union Bound -/

theorem lem_promise_two_block {n N : ℕ} (hN : 0 < N) {a lam : ℝ}
    (hn : 1 ≤ n) (ha : 2 ≤ a) (hlam : 0 ≤ lam)
    (hshift_a : 2 * lam * Real.sqrt (n : ℝ) ≤ a / 2)
    (hshift_n : 2 * lam * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) / 2)
    (st : TwoBlockState n N) (hnorm : EventNorm st) (hsup : EventSup hN a st) :
    let X := shiftedRows lam st.1
    let Y := shiftedRows lam st.2
    (∀ x : Fin n → ℝ, (a / 2) * eucNorm x ≤ supportMax hN X x) ∧
    (∀ x : Fin n → ℝ, (a / 2) * eucNorm x ≤ supportMax hN Y x) ∧
    eucBallProd n (1 / (4 * Real.sqrt (n : ℝ))) ⊆ twoBlockPolytope X Y ∧
    twoBlockPolytope X Y ⊆ eucBallProd n 2 := by
  intro X Y
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hshift_G : eucNorm (lam • st.1.1) ≤ 2 * lam * Real.sqrt (n : ℝ) := by
    rw [eucNorm_smul, abs_of_nonneg hlam]; nlinarith [hnorm.1]
  have hshift_H : eucNorm (lam • st.2.1) ≤ 2 * lam * Real.sqrt (n : ℝ) := by
    rw [eucNorm_smul, abs_of_nonneg hlam]; nlinarith [hnorm.2.1]
  have hsup_block : ∀ (G : Fin n → ℝ) (Z : Fin N → Fin n → ℝ),
      eucNorm (lam • G) ≤ a / 2 →
      (∀ u : Fin n → ℝ, eucNorm u = 1 → a ≤ supportMax hN Z u) →
      ∀ x : Fin n → ℝ, (a / 2) * eucNorm x ≤ supportMax hN (fun i => Z i + lam • G) x := by
    intro G Z hG hZ x
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : supportMax hN (fun i => Z i + lam • G) 0 = 0 := by
        unfold supportMax
        apply le_antisymm
        · exact Finset.sup'_le _ _ fun i _ => by simp
        · exact le_trans (by simp) (Finset.le_sup' (f := fun i : Fin N => dotProduct (Z i + lam • G) 0)
            (Finset.mem_univ ⟨0, hN⟩))
      rw [h0, eucNorm_zero, mul_zero]
    · have hnx : 0 < eucNorm x := lt_of_le_of_ne (eucNorm_nonneg x) (Ne.symm (mt (eucNorm_eq_zero_iff x).mp hx0))
      let u : Fin n → ℝ := (eucNorm x)⁻¹ • x
      have hu1 : eucNorm u = 1 := by
        dsimp only [u]; rw [eucNorm_smul, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ (ne_of_gt hnx)]
      have hZu : a ≤ supportMax hN Z u := hZ u hu1
      -- Pick the row attaining `supportMax hN Z u`
      rcases Finset.exists_mem_eq_sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i => dotProduct (Z i) u) with
        ⟨i0, _, hi0⟩
      have hi0_ge : a ≤ dotProduct (Z i0) u := by rwa [← hi0]
      have hdot_x : dotProduct (Z i0) x = eucNorm x * dotProduct (Z i0) u := by
        dsimp only [u]; rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hnx), one_mul]
      have hGdot : -(eucNorm (lam • G) * eucNorm x) ≤ dotProduct (lam • G) x := by
        have := (abs_le.mp (dotProduct_le_eucNorm_mul (lam • G) x)).1; linarith
      have hrow_le : dotProduct (Z i0 + lam • G) x ≤ supportMax hN (fun i => Z i + lam • G) x :=
        Finset.le_sup' (f := fun i => dotProduct (Z i + lam • G) x) (Finset.mem_univ i0)
      rw [add_dotProduct, hdot_x] at hrow_le
      nlinarith
  have hXsup : ∀ x, (a / 2) * eucNorm x ≤ supportMax hN X x :=
    hsup_block st.1.1 st.1.2 (le_trans hshift_G hshift_a) hsup.1
  have hYsup : ∀ x, (a / 2) * eucNorm x ≤ supportMax hN Y x :=
    hsup_block st.2.1 st.2.2 (le_trans hshift_H hshift_a) hsup.2
  refine ⟨hXsup, hYsup, ?_, ?_⟩
  · -- Inner ball `(1 / (4 √n)) B_2^{n+1} ⊆ twoBlockPolytope X Y`
    intro p hp
    simp only [eucBallProd, Set.mem_ofPred_eq] at hp
    have hrad : Real.sqrt (sqNorm p.1 + p.2 ^ 2) ≤ 1 / (4 * Real.sqrt (n : ℝ)) := hp
    have hp_sq : sqNorm p.1 + p.2 ^ 2 ≤ (1 / (4 * Real.sqrt (n : ℝ))) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrad 2
      rwa [Real.sq_sqrt (add_nonneg (sqNorm_nonneg p.1) (sq_nonneg p.2))] at this
    have hrow_bound : ∀ v : Fin n → ℝ, eucNorm v ≤ (5 / 2 : ℝ) * Real.sqrt (n : ℝ) →
        ∀ s : ℝ, |s| = 1 → dotProduct v p.1 + s * p.2 ≤ 1 := by
      intro v hv s hs
      have hcs : |dotProduct v p.1 + s * p.2| ≤
          Real.sqrt (sqNorm v + s ^ 2) * Real.sqrt (sqNorm p.1 + p.2 ^ 2) := by
        have h1 : (dotProduct v p.1 + s * p.2) ^ 2 ≤ (sqNorm v + s ^ 2) * (sqNorm p.1 + p.2 ^ 2) := by
          have hdot := dotProduct_le_eucNorm_mul v p.1
          have h2 : (dotProduct v p.1) ^ 2 ≤ sqNorm v * sqNorm p.1 := by
            have := pow_le_pow_left₀ (abs_nonneg _) hdot 2
            rwa [sq_abs, mul_pow, eucNorm_sq, eucNorm_sq] at this
          have h3 : 2 * (dotProduct v p.1) * (s * p.2) ≤
              sqNorm v * p.2 ^ 2 + s ^ 2 * sqNorm p.1 := by
            have h4 : |dotProduct v p.1 * (s * p.2)| ≤ eucNorm v * eucNorm p.1 * (|s| * |p.2|) := by
              rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right hdot (by positivity)
            have h5 : 2 * (eucNorm v * |p.2|) * (|s| * eucNorm p.1) ≤
                (eucNorm v * |p.2|) ^ 2 + (|s| * eucNorm p.1) ^ 2 := by nlinarith [sq_nonneg (eucNorm v * |p.2| - |s| * eucNorm p.1)]
            have h6 := le_trans (le_abs_self _) h4
            rw [mul_pow, mul_pow, eucNorm_sq, eucNorm_sq, sq_abs, sq_abs] at h5
            nlinarith
          nlinarith
        have hsq := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (add_nonneg (sqNorm_nonneg v) (sq_nonneg s))] at hsq
        exact hsq
      have hv_sq : sqNorm v + s ^ 2 ≤ 16 * (n : ℝ) := by
        have hsqv : sqNorm v ≤ ((5 / 2 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
          rw [← eucNorm_sq]; exact pow_le_pow_left₀ (eucNorm_nonneg v) hv 2
        rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)] at hsqv
        have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs]; ring
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      have hroot_le : Real.sqrt (sqNorm v + s ^ 2) ≤ 4 * Real.sqrt (n : ℝ) := by
        calc Real.sqrt (sqNorm v + s ^ 2)
            ≤ Real.sqrt (16 * (n : ℝ)) := Real.sqrt_le_sqrt hv_sq
          _ = 4 * Real.sqrt (n : ℝ) := by
              rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
                show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hmul : Real.sqrt (sqNorm v + s ^ 2) * Real.sqrt (sqNorm p.1 + p.2 ^ 2) ≤ 1 := by
        calc Real.sqrt (sqNorm v + s ^ 2) * Real.sqrt (sqNorm p.1 + p.2 ^ 2)
            ≤ (4 * Real.sqrt (n : ℝ)) * (1 / (4 * Real.sqrt (n : ℝ))) :=
              mul_le_mul hroot_le hrad (Real.sqrt_nonneg _) (by positivity)
          _ = 1 := mul_one_div_cancel (ne_of_gt (by positivity))
      exact le_trans (le_abs_self _) (le_trans hcs hmul)
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hXi : eucNorm (X i) ≤ (5 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
        calc eucNorm (X i) ≤ eucNorm (st.1.2 i) + eucNorm (lam • st.1.1) := eucNorm_add_le _ _
          _ ≤ 2 * Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ) / 2 := add_le_add (hnorm.2.2.1 i) (le_trans hshift_G hshift_n)
          _ = (5 / 2 : ℝ) * Real.sqrt (n : ℝ) := by ring
      have := hrow_bound (X i) hXi (-1) (by norm_num)
      linarith
    · have hYj : eucNorm (Y j) ≤ (5 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
        calc eucNorm (Y j) ≤ eucNorm (st.2.2 j) + eucNorm (lam • st.2.1) := eucNorm_add_le _ _
          _ ≤ 2 * Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ) / 2 := add_le_add (hnorm.2.2.2 j) (le_trans hshift_H hshift_n)
          _ = (5 / 2 : ℝ) * Real.sqrt (n : ℝ) := by ring
      have := hrow_bound (Y j) hYj 1 (by norm_num)
      linarith
  · -- Outer ball `twoBlockPolytope X Y ⊆ 2 B_2^{n+1}`
    intro p hp
    rcases hp with ⟨hXp, hYp⟩
    have hX_le : supportMax hN X p.1 ≤ 1 + p.2 := Finset.sup'_le _ _ fun i _ => hXp i
    have hY_le : supportMax hN Y p.1 ≤ 1 - p.2 := Finset.sup'_le _ _ fun j _ => hYp j
    have hX_nn : 0 ≤ supportMax hN X p.1 := le_trans (mul_nonneg (by linarith) (eucNorm_nonneg p.1)) (hXsup p.1)
    have hY_nn : 0 ≤ supportMax hN Y p.1 := le_trans (mul_nonneg (by linarith) (eucNorm_nonneg p.1)) (hYsup p.1)
    have ht_abs : |p.2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hx_le : eucNorm p.1 ≤ 1 := by
      have hsum : a * eucNorm p.1 ≤ 2 := by linarith [hXsup p.1, hYsup p.1]
      nlinarith [eucNorm_nonneg p.1]
    simp only [eucBallProd, Set.mem_ofPred_eq]
    have hsq : sqNorm p.1 + p.2 ^ 2 ≤ 4 := by
      have h1 : sqNorm p.1 ≤ 1 := by rw [← eucNorm_sq]; nlinarith [eucNorm_nonneg p.1]
      have h2 : p.2 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg p.2]
      linarith
    calc Real.sqrt (sqNorm p.1 + p.2 ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hsq
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem lem_promise_single_block {n N : ℕ} (hN : 0 < N) {a lam : ℝ}
    (hn : 1 ≤ n) (ha : 0 < a) (hlam : 0 ≤ lam)
    (hshift_a : (11 / 10 : ℝ) * lam * Real.sqrt (n : ℝ) ≤ a / 2)
    (hshift_n : (11 / 10 : ℝ) * lam * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ))
    (bs : BlockState n N) (hrnd : EventRnd hN a bs) :
    let X := shiftedRows lam bs
    eucBall n (1 / (4 * Real.sqrt (n : ℝ))) ⊆ singleBlockPolytope X ∧
    singleBlockPolytope X ⊆ eucBall n (2 / a) := by
  intro X
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hshift_G : eucNorm (lam • bs.1) ≤ (11 / 10 : ℝ) * lam * Real.sqrt (n : ℝ) := by
    rw [eucNorm_smul, abs_of_nonneg hlam]; nlinarith [hrnd.2.1]
  constructor
  · intro x hx i
    simp only [eucBall, Set.mem_ofPred_eq] at hx
    have hXi : eucNorm (X i) ≤ 3 * Real.sqrt (n : ℝ) := by
      calc eucNorm (X i) ≤ eucNorm (bs.2 i) + eucNorm (lam • bs.1) := eucNorm_add_le _ _
        _ ≤ 2 * Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ) := add_le_add (hrnd.2.2.1 i) (le_trans hshift_G hshift_n)
        _ = 3 * Real.sqrt (n : ℝ) := by ring
    calc dotProduct (X i) x ≤ eucNorm (X i) * eucNorm x := le_trans (le_abs_self _) (dotProduct_le_eucNorm_mul _ _)
      _ ≤ (3 * Real.sqrt (n : ℝ)) * (1 / (4 * Real.sqrt (n : ℝ))) :=
          mul_le_mul hXi hx (eucNorm_nonneg x) (by positivity)
      _ = 3 / 4 := by field_simp [ne_of_gt hsqn_pos]
      _ ≤ 1 := by norm_num
  · intro x hx
    simp only [eucBall, Set.mem_ofPred_eq]
    by_cases hx0 : x = 0
    · subst hx0; rw [eucNorm_zero]; positivity
    · have hnx : 0 < eucNorm x := lt_of_le_of_ne (eucNorm_nonneg x) (Ne.symm (mt (eucNorm_eq_zero_iff x).mp hx0))
      let u : Fin n → ℝ := (eucNorm x)⁻¹ • x
      have hu1 : eucNorm u = 1 := by
        dsimp only [u]; rw [eucNorm_smul, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ (ne_of_gt hnx)]
      rcases Finset.exists_mem_eq_sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i => dotProduct (bs.2 i) u) with
        ⟨i0, _, hi0⟩
      have hi0_ge : a ≤ dotProduct (bs.2 i0) u := by rw [← hi0]; exact hrnd.2.2.2 u hu1
      have hdot_x : dotProduct (bs.2 i0) x = eucNorm x * dotProduct (bs.2 i0) u := by
        dsimp only [u]; rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hnx), one_mul]
      have hGdot : -(eucNorm (lam • bs.1) * eucNorm x) ≤ dotProduct (lam • bs.1) x := by
        have := (abs_le.mp (dotProduct_le_eucNorm_mul (lam • bs.1) x)).1; linarith
      have hxi0 : dotProduct (X i0) x ≤ 1 := hx i0
      change dotProduct (bs.2 i0 + lam • bs.1) x ≤ 1 at hxi0
      rw [add_dotProduct, hdot_x] at hxi0
      have hbound : (a / 2) * eucNorm x ≤ 1 := by nlinarith [le_trans hshift_G hshift_a]
      rw [le_div_iff₀ ha]; linarith

/-- Lemma 2.2 union bound for `Pr(E_norm^c)`. -/
theorem lem_promise_norm_union_bound (n N : ℕ) :
    (twoBlockMeasure n N {st | ¬ EventNorm st}).toReal ≤
      (2 * (N : ℝ) + 2) * Real.exp (-(1 - (1 / 2 : ℝ) * Real.log 2) * (n : ℝ)) := by
  let B : Set (Fin n → ℝ) := {x | 2 * Real.sqrt (n : ℝ) < eucNorm x}
  have hB : (stdVecMeasure n B).toReal ≤ Real.exp (-(1 - (1 / 2 : ℝ) * Real.log 2) * (n : ℝ)) :=
    gauss_vec_norm_tail n
  have hsub : {st : TwoBlockState n N | ¬ EventNorm st} ⊆
      ({st | st.1.1 ∈ B} ∪ {st | st.2.1 ∈ B}) ∪
      ((⋃ i : Fin N, {st | st.1.2 i ∈ B}) ∪ (⋃ j : Fin N, {st | st.2.2 j ∈ B})) := by
    intro st hnot
    unfold EventNorm at hnot
    push Not at hnot
    by_cases h1 : 2 * Real.sqrt (n : ℝ) < eucNorm st.1.1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : 2 * Real.sqrt (n : ℝ) < eucNorm st.2.1
      · exact Or.inl (Or.inr h2)
      · push Not at h1 h2
        by_cases h3 : ∀ i : Fin N, eucNorm (st.1.2 i) ≤ 2 * Real.sqrt (n : ℝ)
        · rcases hnot h1 h2 h3 with ⟨j, hj⟩
          exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨j, hj⟩))
        · push Not at h3
          rcases h3 with ⟨i, hi⟩
          exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩))
  have hmG : twoBlockMeasure n N {st | st.1.1 ∈ B} = stdVecMeasure n B := by
    have heq : {st : TwoBlockState n N | st.1.1 ∈ B} = (B ×ˢ Set.univ) ×ˢ Set.univ := by
      ext st; simp
    rw [heq]; unfold twoBlockMeasure singleBlockMeasure
    rw [Measure.prod_prod, Measure.prod_prod]; simp
  have hmH : twoBlockMeasure n N {st | st.2.1 ∈ B} = stdVecMeasure n B := by
    have heq : {st : TwoBlockState n N | st.2.1 ∈ B} = Set.univ ×ˢ (B ×ˢ Set.univ) := by
      ext st; simp
    rw [heq]; unfold twoBlockMeasure singleBlockMeasure
    rw [Measure.prod_prod, Measure.prod_prod]; simp
  have hmZ : ∀ i : Fin N, twoBlockMeasure n N {st | st.1.2 i ∈ B} = stdVecMeasure n B := by
    intro i
    have heq : {st : TwoBlockState n N | st.1.2 i ∈ B} =
        (Set.univ ×ˢ (Set.univ.pi fun k : Fin N => if k = i then B else Set.univ)) ×ˢ Set.univ := by
      ext st; simp [Set.mem_pi]
    rw [heq]; unfold twoBlockMeasure singleBlockMeasure rowsMeasure
    rw [Measure.prod_prod, Measure.prod_prod, Measure.pi_pi]
    simp only [measure_univ, one_mul, mul_one, apply_ite (stdVecMeasure n), Finset.prod_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hmW : ∀ j : Fin N, twoBlockMeasure n N {st | st.2.2 j ∈ B} = stdVecMeasure n B := by
    intro j
    have heq : {st : TwoBlockState n N | st.2.2 j ∈ B} =
        Set.univ ×ˢ (Set.univ ×ˢ (Set.univ.pi fun k : Fin N => if k = j then B else Set.univ)) := by
      ext st; simp [Set.mem_pi]
    rw [heq]; unfold twoBlockMeasure singleBlockMeasure rowsMeasure
    rw [Measure.prod_prod, Measure.prod_prod, Measure.pi_pi]
    simp only [measure_univ, one_mul, apply_ite (stdVecMeasure n), Finset.prod_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hle_enn : twoBlockMeasure n N {st | ¬ EventNorm st} ≤
      (2 * N + 2 : ℕ) * stdVecMeasure n B := by
    calc twoBlockMeasure n N {st | ¬ EventNorm st}
        ≤ twoBlockMeasure n N (({st | st.1.1 ∈ B} ∪ {st | st.2.1 ∈ B}) ∪
            ((⋃ i : Fin N, {st | st.1.2 i ∈ B}) ∪ (⋃ j : Fin N, {st | st.2.2 j ∈ B}))) :=
          measure_mono hsub
      _ ≤ (twoBlockMeasure n N {st | st.1.1 ∈ B} + twoBlockMeasure n N {st | st.2.1 ∈ B}) +
          ((∑ i : Fin N, twoBlockMeasure n N {st | st.1.2 i ∈ B}) +
           (∑ j : Fin N, twoBlockMeasure n N {st | st.2.2 j ∈ B})) := by
          refine le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) ?_)
          exact le_trans (measure_union_le _ _) (add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _))
      _ = (2 * N + 2 : ℕ) * stdVecMeasure n B := by
          simp only [hmG, hmH, hmZ, hmW, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hfin : ((2 * N + 2 : ℕ) : ENNReal) * stdVecMeasure n B ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
  have hto := ENNReal.toReal_mono hfin hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hto
  have hcast : ((2 * N + 2 : ℕ) : ℝ) = 2 * (N : ℝ) + 2 := by push_cast; ring
  rw [hcast] at hto
  exact le_trans hto (mul_le_mul_of_nonneg_left hB (by positivity))

/-! ### Lemma 2.3 (`lem:extra-coord`): Exact Lebesgue Two-Block Volume Identity -/

/-- Lemma 2.3 (`lem:extra-coord`): For any measurable nonnegative positively `1`-homogeneous
support functions `hX, hY : (Fin n → ℝ) → ℝ` with average `h(x) = (hX x + hY x) / 2`,
`volume {(x, t) | hX x ≤ 1 + t ∧ hY x ≤ 1 - t} = (2 / (n + 1)) * volume {x | h x ≤ 1}`! -/
theorem lem_extra_coord_volume {n : ℕ} (hX hY : (Fin n → ℝ) → ℝ)
    (hmX : Measurable hX) (hmY : Measurable hY)
    (hnnX : ∀ x, 0 ≤ hX x) (hnnY : ∀ x, 0 ≤ hY x)
    (hhomX : ∀ (c : ℝ) (x : Fin n → ℝ), 0 ≤ c → hX (c • x) = c * hX x)
    (hhomY : ∀ (c : ℝ) (x : Fin n → ℝ), 0 ≤ c → hY (c • x) = c * hY x) :
    volume (twoBlockBodyOfSupport hX hY) =
      ENNReal.ofReal (2 / ((n : ℝ) + 1)) *
        volume (gaugeBall (fun x => (hX x + hY x) / 2)) := by
  let h : (Fin n → ℝ) → ℝ := fun x => (hX x + hY x) / 2
  have hmh : Measurable h := (hmX.add hmY).div_const 2
  have hbody_meas : MeasurableSet (twoBlockBodyOfSupport hX hY) := by
    unfold twoBlockBodyOfSupport
    exact (measurableSet_le (hmX.comp measurable_fst) (measurable_const.add measurable_snd)).inter
      (measurableSet_le (hmY.comp measurable_fst) (measurable_const.sub measurable_snd))
  -- Step 1: Fubini-Tonelli integrates out `t`: slice at `x` is `[hX x - 1, 1 - hY x]` of length `2 * max 0 (1 - h x)`!
  have hfub' : volume (twoBlockBodyOfSupport hX hY) =
      ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (2 * max 0 (1 - h x)) ∂volume := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hbody_meas]
    refine lintegral_congr fun x => ?_
    have hslice : Prod.mk x ⁻¹' twoBlockBodyOfSupport hX hY = Set.Icc (hX x - 1) (1 - hY x) := by
      ext t; simp only [Set.mem_preimage, twoBlockBodyOfSupport, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hslice, Real.volume_Icc]
    by_cases hle : hX x + hY x ≤ 2
    · congr 1; dsimp only [h]; rw [max_eq_right (by linarith)]; ring
    · rw [ENNReal.ofReal_eq_zero.mpr (by linarith), max_eq_left (by dsimp only [h]; linarith),
        mul_zero, ENNReal.ofReal_zero]
  -- Step 2: `ENNReal.ofReal (max 0 (1 - h x)) = ∫⁻ y in Ioc 0 1, indicator {h x ≤ y} 1` (since `h x ≥ 0`)!
  have hlayer : ∀ x : Fin n → ℝ,
      ENNReal.ofReal (max 0 (1 - h x)) =
        ∫⁻ y in Set.Ioc (0 : ℝ) 1, Set.indicator {y : ℝ | h x ≤ y} (fun _ => (1 : ENNReal)) y ∂volume := by
    intro x
    have hhx : 0 ≤ h x := by dsimp only [h]; linarith [hnnX x, hnnY x]
    have hmeas_s : MeasurableSet {y : ℝ | h x ≤ y} :=
      measurableSet_le measurable_const measurable_id
    rw [lintegral_indicator hmeas_s]
    simp only [lintegral_const, one_mul, Measure.restrict_apply_univ]
    rw [Measure.restrict_apply hmeas_s]
    have hinter : {y : ℝ | h x ≤ y} ∩ Set.Ioc 0 1 = Set.Icc (h x) 1 \ {0} := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_sdiff,
        Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, ne_of_gt h2⟩
      · rintro ⟨⟨h1, h3⟩, hne⟩; exact ⟨h1, lt_of_le_of_ne (le_trans hhx h1) (Ne.symm hne), h3⟩
    rw [hinter, measure_sdiff_null (measure_singleton 0), Real.volume_Icc]
    by_cases hle : h x ≤ 1
    · rw [max_eq_right (by linarith)]
    · rw [max_eq_left (by linarith), ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr (by linarith)]
  rw [hfub']
  have h2mul : (fun x : Fin n → ℝ => ENNReal.ofReal (2 * max 0 (1 - h x))) =
      fun x => ENNReal.ofReal 2 * ENNReal.ofReal (max 0 (1 - h x)) := by
    funext x; exact ENNReal.ofReal_mul (by norm_num)
  have hmeas_max : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (max 0 (1 - h x))) :=
    Measurable.ennreal_ofReal (measurable_const.max (measurable_const.sub hmh))
  rw [h2mul, lintegral_const_mul (ENNReal.ofReal 2) hmeas_max]
  simp_rw [hlayer]
  -- Step 3: Tonelli swaps `∫⁻ x` and `∫⁻ y in Ioc 0 1`!
  let F : (Fin n → ℝ) → ℝ → ENNReal := fun x y =>
    Set.indicator {q : (Fin n → ℝ) × ℝ | h q.1 ≤ q.2} (fun _ => (1 : ENNReal)) (x, y)
  have hmeas_ind : Measurable (Function.uncurry F) :=
    measurable_const.indicator (measurableSet_le (hmh.comp measurable_fst) measurable_snd)
  have hton := lintegral_lintegral_swap (μ := (volume : Measure (Fin n → ℝ)))
    (ν := (volume : Measure ℝ).restrict (Set.Ioc 0 1)) hmeas_ind.aemeasurable
  have hrewrite : (∫⁻ x : Fin n → ℝ,
        ∫⁻ y in Set.Ioc (0 : ℝ) 1,
          Set.indicator {y : ℝ | h x ≤ y} (fun _ => (1 : ENNReal)) y ∂volume ∂volume) =
      ∫⁻ y in Set.Ioc (0 : ℝ) 1, volume {x : Fin n → ℝ | h x ≤ y} ∂volume := by
    calc _ = ∫⁻ x : Fin n → ℝ,
              ∫⁻ y in Set.Ioc (0 : ℝ) 1,
                Set.indicator {q : (Fin n → ℝ) × ℝ | h q.1 ≤ q.2} (fun _ => (1 : ENNReal)) (x, y)
                ∂volume ∂volume := by
            refine lintegral_congr fun x => lintegral_congr fun y => ?_
            by_cases hxy : h x ≤ y <;> simp [Set.indicator, hxy]
      _ = ∫⁻ y in Set.Ioc (0 : ℝ) 1,
            ∫⁻ x : Fin n → ℝ,
              Set.indicator {q : (Fin n → ℝ) × ℝ | h q.1 ≤ q.2} (fun _ => (1 : ENNReal)) (x, y)
              ∂volume ∂volume := hton
      _ = ∫⁻ y in Set.Ioc (0 : ℝ) 1, volume {x : Fin n → ℝ | h x ≤ y} ∂volume := by
            refine lintegral_congr fun y => ?_
            have hind : (fun x : Fin n → ℝ =>
                Set.indicator {q : (Fin n → ℝ) × ℝ | h q.1 ≤ q.2} (fun _ => (1 : ENNReal)) (x, y)) =
                Set.indicator {x : Fin n → ℝ | h x ≤ y} (fun _ => (1 : ENNReal)) := by
              funext x; by_cases hxy : h x ≤ y <;> simp [Set.indicator, hxy]
            rw [hind, lintegral_indicator (measurableSet_le hmh measurable_const)]
            simp
  rw [hrewrite]
  -- Step 4: Homogeneity `{x | h x ≤ y} = y • gaugeBall h` ⇒ `volume {x | h x ≤ y} = y^n * volume (gaugeBall h)`!
  have hscale : ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      volume {x : Fin n → ℝ | h x ≤ y} = ENNReal.ofReal (y ^ n) * volume (gaugeBall h) := by
    intro y hy
    have hypos : 0 < y := hy.1
    have hset : {x : Fin n → ℝ | h x ≤ y} = y • gaugeBall h := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_smul_set, gaugeBall]
      constructor
      · intro hx
        refine ⟨y⁻¹ • x, ?_, smul_inv_smul₀ (ne_of_gt hypos) x⟩
        dsimp only [h]
        rw [hhomX y⁻¹ x (inv_nonneg.mpr (le_of_lt hypos)),
          hhomY y⁻¹ x (inv_nonneg.mpr (le_of_lt hypos))]
        have : (y⁻¹ * hX x + y⁻¹ * hY x) / 2 = y⁻¹ * h x := by dsimp only [h]; ring
        rw [this, inv_mul_le_iff₀ hypos, mul_one]
        exact hx
      · rintro ⟨z, hz, rfl⟩
        dsimp only [h]
        rw [hhomX y z (le_of_lt hypos), hhomY y z (le_of_lt hypos)]
        have : (y * hX z + y * hY z) / 2 = y * h z := by dsimp only [h]; ring
        rw [this]; nlinarith
    rw [hset, Measure.addHaar_smul volume y (gaugeBall h)]
    simp only [Module.finrank_pi, Fintype.card_fin, abs_of_pos (pow_pos hypos n)]
  rw [setLIntegral_congr_fun measurableSet_Ioc hscale,
    lintegral_mul_const (volume (gaugeBall h))
      (f := fun y : ℝ => ENNReal.ofReal (y ^ n))
      (Measurable.ennreal_ofReal (measurable_id.pow_const n))]
  -- Step 5: Evaluate `∫⁻ y in Ioc 0 1, ENNReal.ofReal (y ^ n) = ENNReal.ofReal (1 / (n + 1))`!
  have hint_pow : ∫⁻ y in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (y ^ n) ∂volume =
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow]
      simp
    · exact (continuous_pow n).integrableOn_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact pow_nonneg (le_of_lt hy.1) n
  rw [hint_pow, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  congr 2; ring

end SuperquadVolLB
