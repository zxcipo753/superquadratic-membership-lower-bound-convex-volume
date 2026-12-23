module

public import SuperquadVolLB.Defs
public import SuperquadVolLB.SpecDefs
public import SuperquadVolLB.SpecGate
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# SuperquadVolLB.AISAndKL

Section 6 components of `M2_21 v1.1.0` (Annealed Hit-and-Run Obstruction):
- **Pointwise sixth-moment drift (`lemF6FullChordDriftStmt`)**: Sixth-moment SOS identity
  `15x² + 6xs + s² = (s + 3x)² + 6x²`, orthogonalized fifth-power vector `orthFifthVec`,
  `0 ≤ F6 ≤ 512 n`, quadratic coefficient `≥ 3`, pointwise drift
  `F6(x + tu) - F6(x) ≥ (6/r2³)(w ⬝ᵥ u) t + (1/8) t²` under explicit per-displacement
  error tolerances, and unclipped positive energy-drop bound
  `max 0 (‖x‖² - ‖x + tu‖²) ≤ 2 |x ⬝ᵥ u| |t|`.
- **Rademacher & monotone covariance sublemmas (`lemRademacherAndClippedMonotoneStmt`)**:
  Rademacher 2nd & 4th moments `E[R²] = ∑ a_j²`, `E[R⁴] ≤ 3 (E[R²])²`, Paley–Zygmund
  `Pr(R² ≥ E[R²]/2) ≥ 1/12`, and single-variable Chebyshev monotone covariance
  `(∫ g(X))(∫ X) ≤ ∫ g(X) X` (two-sum Rademacher anti-concentration and heat-bath
  chord-bias freezing remain analytic in `main.tex`).
- **KL tools (`lemKLToolsStmt`)**:
  - Elementary Hellinger–KL pointwise bound `2(u - √u) ≤ u log u`
  - Finite positive-reference two-marginal KL decomposition `A + B = klProd + mi`, `mi ≥ 0`
  - Measure-theoretic one-sided antisymmetric Hellinger–KL bound on arbitrary measurable
    spaces `(E, ℰ)` using Mathlib's `InformationTheory.klDiv`:
    `∫ g dμ ≤ 4 √((∫ (max 0 g)² dμ) * (klDiv μ ρ).toReal)`.
- **Scalar overlap rearrangement & general weight inequalities (`thmAISAndCorollaryStmt`)**:
  Clause (1) assumes the restricted-mass split `α ≤ n^{-A} + α_F` and the combined scalar
  energy/entropy radical inequality (algebraically equivalent under positivity to the
  exponential bound on `α_F`) and derives the combined bound on `α`; clauses (2)–(4)
  independently prove three general probability lemmas mirroring Corollary 1(1)–(3)
  (AIS trajectory construction, stopped-drop concentration, continuous disintegration, and
  asymptotic step-count rates remain analytic in `main.tex`).
-/

namespace SuperquadVolLB

open scoped BigOperators
open MeasureTheory ProbabilityTheory InformationTheory
open SuperquadVolLB.SpecDefs SuperquadVolLB.SpecGate

/-! ### Part A: Sixth-Moment Potential & Pointwise Chord Drift Under Explicit Tolerances -/

lemma sq_norm_add_smul {n : ℕ} (x u : Fin n → ℝ) (t : ℝ) :
    sqNorm (x + t • u) = sqNorm x + 2 * dotProduct x u * t + t ^ 2 * sqNorm u := by
  unfold sqNorm dotProduct
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ i : Fin n, (x i + t * u i) ^ 2
      = ∑ i : Fin n, ((x i) ^ 2 + 2 * t * (x i * u i) + t ^ 2 * (u i) ^ 2) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = (∑ i, (x i) ^ 2) + 2 * t * (∑ i, x i * u i) + t ^ 2 * (∑ i, (u i) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = (∑ i, (x i) ^ 2) + 2 * (∑ i, x i * u i) * t + t ^ 2 * (∑ i, (u i) ^ 2) := by ring

theorem lem_f6_full_chord_drift : lemF6FullChordDriftStmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Exact SOS identity
    intro x s
    have h : 15 * x ^ 2 + 6 * x * s + s ^ 2 = (s + 3 * x) ^ 2 + 6 * x ^ 2 := by ring
    exact ⟨h, by rw [h]; positivity⟩
  · -- (2) `orthFifthVec` orthogonality and `ℓ_∞` bound `≤ 2`
    intro n x hn hsq
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hr2_pos : 0 < sqNorm x / (n : ℝ) := div_pos hsq hn_pos
    refine ⟨?_, ?_⟩
    · unfold orthFifthVec dotProduct
      have hsum : ∑ i : Fin n, ((x i) ^ 5 - (∑ j : Fin n, (x j) ^ 6) / (n : ℝ) / (sqNorm x / (n : ℝ)) * x i) * x i =
          (∑ i : Fin n, (x i) ^ 6) -
            ((∑ j : Fin n, (x j) ^ 6) / (n : ℝ) / (sqNorm x / (n : ℝ))) * sqNorm x := by
        calc ∑ i : Fin n, ((x i) ^ 5 - (∑ j : Fin n, (x j) ^ 6) / (n : ℝ) / (sqNorm x / (n : ℝ)) * x i) * x i
            = ∑ i : Fin n, ((x i) ^ 6 - ((∑ j : Fin n, (x j) ^ 6) / (n : ℝ) / (sqNorm x / (n : ℝ))) * (x i) ^ 2) :=
              Finset.sum_congr rfl fun i _ => by ring
          _ = (∑ i : Fin n, (x i) ^ 6) -
              ((∑ j : Fin n, (x j) ^ 6) / (n : ℝ) / (sqNorm x / (n : ℝ))) * (∑ i : Fin n, (x i) ^ 2) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = _ := rfl
      rw [hsum]
      field_simp [ne_of_gt hn_pos, ne_of_gt hsq]
      ring
    · intro hbox i
      unfold orthFifthVec
      have hle62 : ∑ j : Fin n, (x j) ^ 6 ≤ sqNorm x := by
        unfold sqNorm
        refine Finset.sum_le_sum fun j _ => ?_
        have hj : (x j) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [hbox j, abs_nonneg (x j)]
        have hj4 : (x j) ^ 4 ≤ 1 := by nlinarith [sq_nonneg (x j)]
        nlinarith [sq_nonneg (x j)]
      have hnn6 : 0 ≤ ∑ j : Fin n, (x j) ^ 6 := Finset.sum_nonneg fun j _ => by positivity
      have hrat_nn : 0 ≤ ((∑ j : Fin n, (x j) ^ 6) / (n : ℝ)) / (sqNorm x / (n : ℝ)) := by
        positivity
      have hrat_le : ((∑ j : Fin n, (x j) ^ 6) / (n : ℝ)) / (sqNorm x / (n : ℝ)) ≤ 1 := by
        rw [div_le_one hr2_pos]
        exact div_le_div_of_nonneg_right hle62 (le_of_lt hn_pos)
      have hxi : |x i| ≤ 1 := hbox i
      have h5 : |(x i) ^ 5| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) hxi
      have hprod : |((∑ j : Fin n, (x j) ^ 6) / (n : ℝ)) / (sqNorm x / (n : ℝ)) * x i| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hrat_nn]
        nlinarith [abs_nonneg (x i)]
      calc |(x i) ^ 5 - ((∑ j : Fin n, (x j) ^ 6) / (n : ℝ)) / (sqNorm x / (n : ℝ)) * x i|
          ≤ |(x i) ^ 5| + |((∑ j : Fin n, (x j) ^ 6) / (n : ℝ)) / (sqNorm x / (n : ℝ)) * x i| :=
            abs_sub _ _
        _ ≤ 1 + 1 := add_le_add h5 hprod
        _ = 2 := by norm_num
  · -- (3) `0 ≤ F6 x ≤ 512 n`
    intro n x hn hbox
    unfold F6
    have hden_ge : (1 / 8 : ℝ) ≤ max (1 / 8 : ℝ) (sqNorm x / (n : ℝ)) := le_max_left _ _
    have hden_pos : 0 < (max (1 / 8 : ℝ) (sqNorm x / (n : ℝ))) ^ 3 := by positivity
    have hnum_nn : 0 ≤ ∑ i : Fin n, (x i) ^ 6 := Finset.sum_nonneg fun i _ => by positivity
    refine ⟨div_nonneg hnum_nn (le_of_lt hden_pos), ?_⟩
    have hnum_le : ∑ i : Fin n, (x i) ^ 6 ≤ (n : ℝ) := by
      have h1 : ∀ i : Fin n, (x i) ^ 6 ≤ 1 := fun i => by
        have hxi : |x i| ≤ 1 := hbox i
        have h6 : |(x i) ^ 6| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hxi
        exact le_trans (le_abs_self _) h6
      calc ∑ i : Fin n, (x i) ^ 6
          ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => h1 i
        _ = (n : ℝ) := by simp
    have hden3 : (1 / 512 : ℝ) ≤ (max (1 / 8 : ℝ) (sqNorm x / (n : ℝ))) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) hden_ge 3
      norm_num at this; exact this
    rw [div_le_iff₀ hden_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · -- (4) Quadratic coefficient `≥ 3` for `1/4 ≤ r2 ≤ 1`, `r6 ≤ r4`, `r2^2 ≤ r4`
    intro r2 r4 r6 hr2 hr2_le hr6 hr4
    have hr2_pos : 0 < r2 := by linarith
    have hr2_3_pos : 0 < r2 ^ 3 := by positivity
    have h1 : 3 * r6 / r2 ≤ 3 * r4 / r2 := by
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hr2_pos)
    have h2 : 3 * r4 / r2 ≤ 12 * r4 := by
      rw [div_le_iff₀ hr2_pos]
      have hr4_nn : 0 ≤ r4 := le_trans (sq_nonneg r2) hr4
      nlinarith
    have h3 : 3 * r4 ≤ 15 * r4 - 3 * r6 / r2 := by linarith
    have h4 : 3 * r2 ^ 3 ≤ 3 * r4 := by nlinarith [sq_nonneg r2]
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hr2_3_pos]
    linarith
  · -- (5) Pointwise sixth-moment drift under four explicit displacement tolerances
    intro n x u t hn hbox hbox_t hu1 r2 r4 c dE hr2 hdE hS4 hS3 hcross
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hr2_pos : 0 < r2 := by linarith
    have hr2_le1 : r2 ≤ 1 := by
      dsimp only [r2]; rw [div_le_one hn_pos]
      unfold sqNorm
      calc ∑ i : Fin n, (x i) ^ 2
          ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]; nlinarith [hbox i, abs_nonneg (x i)]
        _ = (n : ℝ) := by simp
    have hdE_lo : -(1 / 1024 : ℝ) ≤ dE := (abs_le.mp hdE).1
    have hdE_hi : dE ≤ 1 / 1024 := (abs_le.mp hdE).2
    have hr2dE_ge : (1 / 8 : ℝ) < r2 + dE := by linarith
    have hr2dE_pos : 0 < r2 + dE := by linarith
    have hsq_t : sqNorm (x + t • u) / (n : ℝ) = r2 + dE := by
      rw [sq_norm_add_smul, hu1, mul_one]
      dsimp only [r2, c, dE]; ring
    have hF6_x : F6 x = (∑ i : Fin n, (x i) ^ 6) / r2 ^ 3 := by
      unfold F6; rw [max_eq_right (by linarith : (1 / 8 : ℝ) ≤ r2)]
    have hF6_xt : F6 (x + t • u) = (∑ i : Fin n, (x i + t * u i) ^ 6) / (r2 + dE) ^ 3 := by
      unfold F6
      rw [hsq_t, max_eq_right (le_of_lt hr2dE_ge)]
      rfl
    let r6 : ℝ := (∑ i : Fin n, (x i) ^ 6) / (n : ℝ)
    let S5 : ℝ := ∑ i : Fin n, (x i) ^ 5 * u i
    let S4 : ℝ := ∑ i : Fin n, (x i) ^ 4 * (u i) ^ 2
    let S3 : ℝ := ∑ i : Fin n, (x i) ^ 3 * (u i) ^ 3
    have hnr6 : ∑ i : Fin n, (x i) ^ 6 = (n : ℝ) * r6 := by
      dsimp only [r6]; field_simp [ne_of_gt hn_pos]
    have hr6_nn : 0 ≤ r6 := div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (le_of_lt hn_pos)
    have hr6_le_r4 : r6 ≤ r4 := by
      dsimp only [r6, r4]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (le_of_lt hn_pos)
      have hsq1 : (x i) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hbox i, abs_nonneg (x i)]
      nlinarith [sq_nonneg ((x i) ^ 2)]
    have hr2_sq_le_r4 : r2 ^ 2 ≤ r4 := by
      dsimp only [r2, r4]
      have hcs : (sqNorm x) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (x i) ^ 4 := by
        unfold sqNorm
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun _ => (1 : ℝ)) (fun i => (x i) ^ 2)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at h
        convert h using 2
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [div_pow, div_le_div_iff₀ (pow_pos hn_pos 2) hn_pos]
      nlinarith
    -- Binomial lower bound using the exact SOS remainder `≥ 0`
    have hnum_ge : (n : ℝ) * r6 + 6 * t * S5 + t ^ 2 * (15 * S4 + 20 * t * S3) ≤
        ∑ i : Fin n, (x i + t * u i) ^ 6 := by
      have hterm : ∀ i : Fin n,
          (x i) ^ 6 + 6 * t * ((x i) ^ 5 * u i) + 15 * t ^ 2 * ((x i) ^ 4 * (u i) ^ 2) +
            20 * t ^ 3 * ((x i) ^ 3 * (u i) ^ 3) ≤ (x i + t * u i) ^ 6 := by
        intro i
        have hdiff : (x i + t * u i) ^ 6 -
            ((x i) ^ 6 + 6 * t * ((x i) ^ 5 * u i) + 15 * t ^ 2 * ((x i) ^ 4 * (u i) ^ 2) +
              20 * t ^ 3 * ((x i) ^ 3 * (u i) ^ 3)) =
            (t * u i) ^ 4 * ((t * u i + 3 * x i) ^ 2 + 6 * (x i) ^ 2) := by ring
        have hnn : 0 ≤ (t * u i) ^ 4 * ((t * u i + 3 * x i) ^ 2 + 6 * (x i) ^ 2) := by positivity
        linarith
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      rw [hnr6] at hsum
      dsimp only [S5, S4, S3]
      linarith
    -- Convexity identity: `(r2 + dE)⁻¹^3 - r2⁻¹^3 ≥ -3 * dE / r2^4`!
    have hconv : ((r2 + dE) ^ 3)⁻¹ - (r2 ^ 3)⁻¹ ≥ -3 * dE / r2 ^ 4 := by
      have hnum_nn : 0 ≤ dE ^ 2 * (r2 ^ 2 + 2 * r2 * (r2 + dE) + 3 * (r2 + dE) ^ 2) := by
        have hpos1 : 0 ≤ r2 ^ 2 + 2 * r2 * (r2 + dE) + 3 * (r2 + dE) ^ 2 := by positivity
        exact mul_nonneg (sq_nonneg dE) hpos1
      have hid : ((r2 + dE) ^ 3)⁻¹ - (r2 ^ 3)⁻¹ + 3 * dE / r2 ^ 4 =
          dE ^ 2 * (r2 ^ 2 + 2 * r2 * (r2 + dE) + 3 * (r2 + dE) ^ 2) / (r2 ^ 4 * (r2 + dE) ^ 3) := by
        field_simp [ne_of_gt hr2_pos, ne_of_gt hr2dE_pos]; ring
      have hge0 : 0 ≤ ((r2 + dE) ^ 3)⁻¹ - (r2 ^ 3)⁻¹ + 3 * dE / r2 ^ 4 := by
        rw [hid]; exact div_nonneg hnum_nn (by positivity)
      have hneg_eq : -3 * dE / r2 ^ 4 = -(3 * dE / r2 ^ 4) := by ring
      rw [hneg_eq]; linarith
    -- Term A: `(n * r6) * ((r2 + dE)^{-3} - r2^{-3}) ≥ -3 r6 / r2^4 * (2 c t + t^2)`
    have hTermA : (n : ℝ) * r6 * (((r2 + dE) ^ 3)⁻¹ - (r2 ^ 3)⁻¹) ≥
        -(6 * r6 / r2 ^ 4) * c * t - (3 * r6 / r2 ^ 4) * t ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hconv (mul_nonneg (le_of_lt hn_pos) hr6_nn)
      have h2 : (n : ℝ) * r6 * (-3 * dE / r2 ^ 4) =
          -(6 * r6 / r2 ^ 4) * c * t - (3 * r6 / r2 ^ 4) * t ^ 2 := by
        dsimp only [dE]; field_simp [ne_of_gt hn_pos, ne_of_gt hr2_pos]; ring
      linarith
    -- Term B: `6 t S5 / (r2 + dE)^3 ≥ (6 / r2^3) S5 t - t^2 / 64`
    have hpow_neg3 : ∀ z : ℝ, 0 < z → z ^ (-(3 : ℝ)) = (z ^ 3)⁻¹ := by
      intro z hz
      rw [Real.rpow_neg (le_of_lt hz), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hTermB : 6 * t * S5 * ((r2 + dE) ^ 3)⁻¹ ≥ (6 / r2 ^ 3) * S5 * t - t ^ 2 / 64 := by
      have hcr := (abs_le.mp hcross).1
      rw [hpow_neg3 (r2 + dE) hr2dE_pos, hpow_neg3 r2 hr2_pos] at hcr
      have heq : 6 * t * S5 * ((r2 + dE) ^ 3)⁻¹ =
          (6 / r2 ^ 3) * S5 * t + 6 * t * S5 * (((r2 + dE) ^ 3)⁻¹ - (r2 ^ 3)⁻¹) := by
        field_simp [ne_of_gt hr2_pos, ne_of_gt hr2dE_pos]; ring
      linarith
    -- Term C: `(15 S4 + 20 t S3) / (r2 + dE)^3 - 3 r6 / r2^4 ≥ 1/4` (actually `> 2`!)
    have hTermC_coeff : (15 * S4 + 20 * t * S3) * ((r2 + dE) ^ 3)⁻¹ - 3 * r6 / r2 ^ 4 ≥ 1 / 4 := by
      have hS4_lo : r4 - 1 / 1024 ≤ S4 := by linarith [(abs_le.mp hS4).1]
      have hS3_lo : -(1 / 1024 : ℝ) ≤ 20 * t * S3 := (abs_le.mp hS3).1
      have hnumC : 15 * r4 - 1 / 64 ≤ 15 * S4 + 20 * t * S3 := by linarith
      have hr4_ge : (1 / 16 : ℝ) ≤ r4 := by nlinarith
      have hnumC_nn : 0 ≤ 15 * r4 - 1 / 64 := by linarith
      have hratio : r2 + dE ≤ (257 / 256 : ℝ) * r2 := by linarith
      have hcube : (r2 + dE) ^ 3 ≤ ((257 / 256 : ℝ) * r2) ^ 3 :=
        pow_le_pow_left₀ (le_of_lt hr2dE_pos) hratio 3
      have hinv' : (98 / 100 : ℝ) / r2 ^ 3 ≤ ((r2 + dE) ^ 3)⁻¹ := by
        rw [div_le_iff₀ (pow_pos hr2_pos 3), le_inv_mul_iff₀ (pow_pos hr2dE_pos 3)]
        have hnum_c : ((257 / 256 : ℝ) ^ 3) * (98 / 100 : ℝ) ≤ 1 := by norm_num
        calc (r2 + dE) ^ 3 * (98 / 100 : ℝ)
            ≤ ((257 / 256 : ℝ) * r2) ^ 3 * (98 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_right hcube (by norm_num)
          _ = (((257 / 256 : ℝ) ^ 3) * (98 / 100 : ℝ)) * r2 ^ 3 := by ring
          _ ≤ 1 * r2 ^ 3 := mul_le_mul_of_nonneg_right hnum_c (by positivity)
          _ = r2 ^ 3 := one_mul _
      have hprodC : (15 * r4 - 1 / 64) * ((98 / 100 : ℝ) / r2 ^ 3) ≤
          (15 * S4 + 20 * t * S3) * ((r2 + dE) ^ 3)⁻¹ :=
        mul_le_mul hnumC hinv' (by positivity) (by linarith)
      have h3r6 : 3 * r6 / r2 ^ 4 ≤ 12 * r4 / r2 ^ 3 := by
        have h1 : 3 * r6 / r2 ^ 4 ≤ 3 * r4 / r2 ^ 4 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have h2 : 3 * r4 / r2 ^ 4 ≤ 12 * r4 / r2 ^ 3 := by
          rw [div_le_div_iff₀ (pow_pos hr2_pos 4) (pow_pos hr2_pos 3)]
          have hr2_3_pos : 0 < r2 ^ 3 := pow_pos hr2_pos 3
          have h4r : r2 ^ 3 ≤ 4 * r2 ^ 4 := by
            have : r2 ^ 4 = r2 ^ 3 * r2 := by ring
            rw [this]; nlinarith only [hr2, hr2_3_pos]
          nlinarith only [h4r, hr4_ge]
        exact le_trans h1 h2
      have hdiffC : (1 / 4 : ℝ) ≤ (15 * r4 - 1 / 64) * ((98 / 100 : ℝ) / r2 ^ 3) - 12 * r4 / r2 ^ 3 := by
        have hrew : (15 * r4 - 1 / 64) * ((98 / 100 : ℝ) / r2 ^ 3) - 12 * r4 / r2 ^ 3 =
            ((27 / 10 : ℝ) * r4 - 49 / 3200) / r2 ^ 3 := by
          field_simp [ne_of_gt hr2_pos]; ring
        rw [hrew, le_div_iff₀ (pow_pos hr2_pos 3)]
        have hr2_3_le : r2 ^ 3 ≤ r4 := by
          have h1 : r2 ^ 3 ≤ r2 ^ 2 := by
            have : r2 ^ 3 = r2 ^ 2 * r2 := by ring
            rw [this]; nlinarith only [hr2_le1, sq_nonneg r2]
          exact le_trans h1 hr2_sq_le_r4
        nlinarith only [hr4_ge, hr2_3_le]
      linarith only [hprodC, h3r6, hdiffC]
    -- Combine Terms A, B, C!
    have horth_dot : dotProduct (orthFifthVec x) u = S5 - (r6 / r2) * c := by
      unfold orthFifthVec dotProduct
      simp only [sub_mul]
      rw [Finset.sum_sub_distrib]
      dsimp only [S5, r6, r2, c, dotProduct]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hF6_xt, hF6_x, hnr6, horth_dot]
    have hdiv_ge : ((n : ℝ) * r6 + 6 * t * S5 + t ^ 2 * (15 * S4 + 20 * t * S3)) * ((r2 + dE) ^ 3)⁻¹ ≤
        (∑ i : Fin n, (x i + t * u i) ^ 6) / (r2 + dE) ^ 3 := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hnum_ge (by positivity)
    have hsplit : ((n : ℝ) * r6 + 6 * t * S5 + t ^ 2 * (15 * S4 + 20 * t * S3)) * ((r2 + dE) ^ 3)⁻¹ -
        (n : ℝ) * r6 / r2 ^ 3 =
        (n : ℝ) * r6 * (((r2 + dE) ^ 3)⁻¹ - (r2 ^ 3)⁻¹) +
        6 * t * S5 * ((r2 + dE) ^ 3)⁻¹ +
        t ^ 2 * ((15 * S4 + 20 * t * S3) * ((r2 + dE) ^ 3)⁻¹) := by
      rw [div_eq_mul_inv]; ring
    have hC_mul := mul_le_mul_of_nonneg_left hTermC_coeff (sq_nonneg t)
    have hC_rew : t ^ 2 * ((15 * S4 + 20 * t * S3) * ((r2 + dE) ^ 3)⁻¹ - 3 * r6 / r2 ^ 4) =
        t ^ 2 * ((15 * S4 + 20 * t * S3) * ((r2 + dE) ^ 3)⁻¹) - (3 * r6 / r2 ^ 4) * t ^ 2 := by ring
    have hA_rew : -(6 * r6 / r2 ^ 4) * c * t = -(6 * r6 / r2 ^ 4 * c * t) := by ring
    have hlin_eq : (6 / r2 ^ 3) * (S5 - r6 / r2 * c) * t =
        (6 / r2 ^ 3) * S5 * t - 6 * r6 / r2 ^ 4 * c * t := by
      field_simp [ne_of_gt hr2_pos]
    rw [hC_rew] at hC_mul
    rw [hA_rew] at hTermA
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    linarith only [hdiv_ge, hsplit, hTermA, hTermB, hC_mul, hlin_eq, ht2]
  · -- (6) Positive energy-drop bound: `max 0 (‖x‖² - ‖x + tu‖²) ≤ 2 |x ⬝ᵥ u| |t|`
    intro n x u t hu1
    rw [sq_norm_add_smul, hu1, mul_one]
    apply max_le
    · positivity
    · have h1 : -(2 * dotProduct x u * t) ≤ 2 * |dotProduct x u| * |t| := by
        have habs : |2 * dotProduct x u * t| = 2 * |dotProduct x u| * |t| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [neg_abs_le (2 * dotProduct x u * t)]
      nlinarith [sq_nonneg t]

/-! ### Part B: Lemma 6.3 Core — Rademacher 4th Moment, Paley–Zygmund & Monotone Covariance -/

lemma rademacher_sum_sign {m : ℕ} (j : Fin m) :
    ∑ ε : Fin m → Bool, (if ε j then (1 : ℝ) else -1) = 0 := by
  let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun ε k => if k = j then !(ε j) else ε k
      invFun := fun ε k => if k = j then !(ε j) else ε k
      left_inv := fun ε => by funext k; by_cases h : k = j <;> simp [h]
      right_inv := fun ε => by funext k; by_cases h : k = j <;> simp [h] }
  have h1 : ∑ ε : Fin m → Bool, (if ε j then (1 : ℝ) else -1) =
      ∑ ε : Fin m → Bool, (if (flip ε) j then (1 : ℝ) else -1) :=
    (Equiv.sum_comp flip _).symm
  have h2 : ∀ ε : Fin m → Bool, (if (flip ε) j then (1 : ℝ) else -1) =
      -(if ε j then (1 : ℝ) else -1) := by
    intro ε; simp only [flip, Equiv.coe_fn_mk, ↓reduceIte]; cases ε j <;> norm_num
  simp_rw [h2, Finset.sum_neg_distrib] at h1
  linarith

lemma rademacher_sum_prod2 {m : ℕ} (i j : Fin m) :
    ∑ ε : Fin m → Bool,
      (if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1) =
      if i = j then ((2 ^ m : ℕ) : ℝ) else 0 := by
  by_cases hij : i = j
  · subst hij
    have hsq : ∀ ε : Fin m → Bool,
        (if ε i then (1 : ℝ) else -1) * (if ε i then (1 : ℝ) else -1) = 1 := by
      intro ε; cases ε i <;> norm_num
    simp [hsq, Fintype.card_fin]
  · simp only [hij, ↓reduceIte]
    let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun ε k => if k = i then !(ε i) else ε k
        invFun := fun ε k => if k = i then !(ε i) else ε k
        left_inv := fun ε => by funext k; by_cases h : k = i <;> simp [h]
        right_inv := fun ε => by funext k; by_cases h : k = i <;> simp [h] }
    have h1 := (Equiv.sum_comp flip (fun ε : Fin m → Bool =>
      (if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1))).symm
    have h2 : ∀ ε : Fin m → Bool,
        (if (flip ε) i then (1 : ℝ) else -1) * (if (flip ε) j then (1 : ℝ) else -1) =
        -((if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1)) := by
      intro ε; simp only [flip, Equiv.coe_fn_mk, ↓reduceIte, Ne.symm hij]; cases ε i <;> cases ε j <;> norm_num
    simp_rw [h2, Finset.sum_neg_distrib] at h1
    linarith

lemma rademacher_sum_prod4 {m : ℕ} (a b c d : Fin m) :
    ∑ ε : Fin m → Bool,
      (if ε a then (1 : ℝ) else -1) * (if ε b then (1 : ℝ) else -1) *
      (if ε c then (1 : ℝ) else -1) * (if ε d then (1 : ℝ) else -1) =
      if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then ((2 ^ m : ℕ) : ℝ) else 0 := by
  by_cases hpair : (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)
  · simp only [hpair, ↓reduceIte]
    have h1 : ∀ ε : Fin m → Bool,
        (if ε a then (1 : ℝ) else -1) * (if ε b then (1 : ℝ) else -1) *
        (if ε c then (1 : ℝ) else -1) * (if ε d then (1 : ℝ) else -1) = 1 := by
      intro ε
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases ε a <;> cases ε c <;> norm_num
      · cases ε a <;> cases ε b <;> norm_num
      · cases ε a <;> cases ε b <;> norm_num
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hpair, ↓reduceIte]
    -- There is at least one index occurring an odd number of times (1 or 3); flip it!
    have hodd : ∃ k : Fin m,
        ((if k = a then 1 else 0) + (if k = b then 1 else 0) +
         (if k = c then 1 else 0) + (if k = d then 1 else 0)) % 2 = 1 := by
      by_cases hab : a = b
      · subst hab
        have hcd : c ≠ d := fun h => hpair (Or.inl ⟨rfl, h⟩)
        by_cases hac : a = c
        · subst hac; refine ⟨d, ?_⟩; simp [Ne.symm hcd]
        · refine ⟨c, ?_⟩; simp [Ne.symm hac, hcd]
      · by_cases hac : a = c
        · subst hac
          have hbd : b ≠ d := fun h => hpair (Or.inr (Or.inl ⟨rfl, h⟩))
          by_cases had : a = d
          · subst had; refine ⟨b, ?_⟩; simp [Ne.symm hab]
          · refine ⟨d, ?_⟩; simp [Ne.symm had, Ne.symm hbd]
        · by_cases had : a = d
          · subst had
            have hbc : b ≠ c := fun h => hpair (Or.inr (Or.inr ⟨rfl, h⟩))
            refine ⟨b, ?_⟩; simp [Ne.symm hab, hbc]
          · refine ⟨a, ?_⟩; simp [hab, hac, had]
    rcases hodd with ⟨k, hk⟩
    let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun ε i => if i = k then !(ε k) else ε i
        invFun := fun ε i => if i = k then !(ε k) else ε i
        left_inv := fun ε => by funext i; by_cases h : i = k <;> simp [h]
        right_inv := fun ε => by funext i; by_cases h : i = k <;> simp [h] }
    have h1 := (Equiv.sum_comp flip (fun ε : Fin m → Bool =>
      (if ε a then (1 : ℝ) else -1) * (if ε b then (1 : ℝ) else -1) *
      (if ε c then (1 : ℝ) else -1) * (if ε d then (1 : ℝ) else -1))).symm
    have h2 : ∀ ε : Fin m → Bool,
        (if (flip ε) a then (1 : ℝ) else -1) * (if (flip ε) b then (1 : ℝ) else -1) *
        (if (flip ε) c then (1 : ℝ) else -1) * (if (flip ε) d then (1 : ℝ) else -1) =
        -((if ε a then (1 : ℝ) else -1) * (if ε b then (1 : ℝ) else -1) *
          (if ε c then (1 : ℝ) else -1) * (if ε d then (1 : ℝ) else -1)) := by
      intro ε
      have hflip_one : ∀ i : Fin m,
          (if (flip ε) i then (1 : ℝ) else -1) =
            (if k = i then (-1 : ℝ) else 1) * (if ε i then (1 : ℝ) else -1) := by
        intro i; simp only [flip, Equiv.coe_fn_mk]
        by_cases hik : i = k
        · subst hik; simp; cases ε i <;> norm_num
        · simp [hik, Ne.symm hik]
      rw [hflip_one a, hflip_one b, hflip_one c, hflip_one d]
      have hsign_gen : ∀ (p q r s : Prop) [Decidable p] [Decidable q] [Decidable r] [Decidable s],
          (((if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0) + (if s then 1 else 0)) % 2 = 1) →
          (if p then (-1 : ℝ) else 1) * (if q then -1 else 1) *
            (if r then -1 else 1) * (if s then -1 else 1) = -1 := by
        intro p q r s _ _ _ _ hodd
        by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;>
          simp_all
      have hsign : (if k = a then (-1 : ℝ) else 1) * (if k = b then (-1 : ℝ) else 1) *
          (if k = c then (-1 : ℝ) else 1) * (if k = d then (-1 : ℝ) else 1) = -1 :=
        hsign_gen (k = a) (k = b) (k = c) (k = d) hk
      calc ((if k = a then (-1 : ℝ) else 1) * (if ε a then 1 else -1)) *
            ((if k = b then (-1 : ℝ) else 1) * (if ε b then 1 else -1)) *
            ((if k = c then (-1 : ℝ) else 1) * (if ε c then 1 else -1)) *
            ((if k = d then (-1 : ℝ) else 1) * (if ε d then 1 else -1))
          = ((if k = a then (-1 : ℝ) else 1) * (if k = b then (-1 : ℝ) else 1) *
              (if k = c then (-1 : ℝ) else 1) * (if k = d then (-1 : ℝ) else 1)) *
            ((if ε a then 1 else -1) * (if ε b then 1 else -1) *
              (if ε c then 1 else -1) * (if ε d then 1 else -1)) := by ring
        _ = -1 * ((if ε a then 1 else -1) * (if ε b then 1 else -1) *
              (if ε c then 1 else -1) * (if ε d then 1 else -1)) := by rw [hsign]
        _ = -((if ε a then 1 else -1) * (if ε b then 1 else -1) *
              (if ε c then 1 else -1) * (if ε d then 1 else -1)) := by ring
    simp_rw [h2, Finset.sum_neg_distrib] at h1
    linarith

theorem lem_rademacher_and_clipped_monotone : lemRademacherAndClippedMonotoneStmt := by
  constructor
  · intro m a R N E2 E4
    have hNpos : (0 : ℝ) < N := by dsimp only [N]; positivity
    have hE2 : E2 = ∑ j : Fin m, (a j) ^ 2 := by
      dsimp only [E2, R]
      have hexp : ∑ ε : Fin m → Bool, (∑ j : Fin m, a j * (if ε j then (1 : ℝ) else -1)) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m, a i * a j *
            ∑ ε : Fin m → Bool, (if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1) := by
        simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact Finset.sum_congr rfl fun ε _ => by ring
      rw [hexp]
      simp_rw [rademacher_sum_prod2]
      have hdiag : ∑ i : Fin m, ∑ j : Fin m, a i * a j * (if i = j then N else 0) =
          N * ∑ i : Fin m, (a i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp [sq]; ring
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hdiag, mul_div_cancel_left₀ _ (ne_of_gt hNpos)]
    have hE4 : E4 ≤ 3 * E2 ^ 2 := by
      dsimp only [E4, R]
      have hexp : ∑ ε : Fin m → Bool, (∑ j : Fin m, a j * (if ε j then (1 : ℝ) else -1)) ^ 4 =
          ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m,
            a i₁ * a i₂ * a i₃ * a i₄ *
              ∑ ε : Fin m → Bool,
                (if ε i₁ then (1 : ℝ) else -1) * (if ε i₂ then (1 : ℝ) else -1) *
                (if ε i₃ then (1 : ℝ) else -1) * (if ε i₄ then (1 : ℝ) else -1) := by
        have hpow : ∀ ε : Fin m → Bool,
            (∑ j : Fin m, a j * (if ε j then (1 : ℝ) else -1)) ^ 4 =
              ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m,
                (a i₁ * a i₂ * a i₃ * a i₄) *
                  ((if ε i₁ then (1 : ℝ) else -1) * (if ε i₂ then (1 : ℝ) else -1) *
                   (if ε i₃ then (1 : ℝ) else -1) * (if ε i₄ then (1 : ℝ) else -1)) := by
          intro ε
          rw [pow_succ, pow_succ, pow_succ, pow_one]
          simp only [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
            Finset.sum_congr rfl fun i₃ _ => Finset.sum_congr rfl fun i₄ _ => by ring
        simp_rw [hpow]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₃ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₄ _ => ?_
        rw [Finset.mul_sum]
      rw [hexp]
      simp_rw [rademacher_sum_prod4]
      have hterm_le : ∀ i₁ i₂ i₃ i₄ : Fin m,
          a i₁ * a i₂ * a i₃ * a i₄ *
            (if (i₁ = i₂ ∧ i₃ = i₄) ∨ (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃) then N else 0) ≤
          N * ((if i₁ = i₂ ∧ i₃ = i₄ then (a i₁) ^ 2 * (a i₃) ^ 2 else 0) +
               (if i₁ = i₃ ∧ i₂ = i₄ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0) +
               (if i₁ = i₄ ∧ i₂ = i₃ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0)) := by
        intro i₁ i₂ i₃ i₄
        by_cases h1 : i₁ = i₂ ∧ i₃ = i₄
        · rcases h1 with ⟨rfl, rfl⟩
          have hnn : 0 ≤ (a i₁) ^ 2 * (a i₃) ^ 2 := by positivity
          have hrew : a i₁ * a i₁ * a i₃ * a i₃ = (a i₁) ^ 2 * (a i₃) ^ 2 := by ring
          simp only [true_and, true_or, ↓reduceIte, hrew]
          have h2nn : 0 ≤ if i₁ = i₃ ∧ i₁ = i₃ then (a i₁) ^ 2 * (a i₁) ^ 2 else 0 := by
            split_ifs <;> positivity
          have h3nn : 0 ≤ if i₁ = i₃ ∧ i₁ = i₃ then (a i₁) ^ 2 * (a i₁) ^ 2 else 0 := h2nn
          nlinarith
        · by_cases h2 : i₁ = i₃ ∧ i₂ = i₄
          · rcases h2 with ⟨rfl, rfl⟩
            have hnn : 0 ≤ (a i₁) ^ 2 * (a i₂) ^ 2 := by positivity
            have hrew : a i₁ * a i₂ * a i₁ * a i₂ = (a i₁) ^ 2 * (a i₂) ^ 2 := by ring
            simp only [h1, true_and, false_or, true_or, ↓reduceIte, hrew]
            have h3nn : 0 ≤ if i₁ = i₂ ∧ i₂ = i₁ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0 := by
              split_ifs <;> positivity
            nlinarith
          · by_cases h3 : i₁ = i₄ ∧ i₂ = i₃
            · rcases h3 with ⟨rfl, rfl⟩
              have hnn : 0 ≤ (a i₁) ^ 2 * (a i₂) ^ 2 := by positivity
              have hrew : a i₁ * a i₂ * a i₂ * a i₁ = (a i₁) ^ 2 * (a i₂) ^ 2 := by ring
              simp only [h1, true_and, false_or, ↓reduceIte, hrew]
              nlinarith
            · simp [h1, h2, h3]
      have hsum_le : ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m,
          a i₁ * a i₂ * a i₃ * a i₄ *
            (if (i₁ = i₂ ∧ i₃ = i₄) ∨ (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃) then N else 0) ≤
          N * (3 * (∑ j : Fin m, (a j) ^ 2) ^ 2) := by
        calc _ ≤ ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m,
                N * ((if i₁ = i₂ ∧ i₃ = i₄ then (a i₁) ^ 2 * (a i₃) ^ 2 else 0) +
                     (if i₁ = i₃ ∧ i₂ = i₄ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0) +
                     (if i₁ = i₄ ∧ i₂ = i₃ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0)) :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
                Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hterm_le _ _ _ _
          _ = N * ((∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, if i₁ = i₂ ∧ i₃ = i₄ then (a i₁) ^ 2 * (a i₃) ^ 2 else 0) +
                   (∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, if i₁ = i₃ ∧ i₂ = i₄ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0) +
                   (∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, if i₁ = i₄ ∧ i₂ = i₃ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0)) := by
              simp only [← Finset.mul_sum, Finset.sum_add_distrib]
          _ = N * (3 * (∑ j : Fin m, (a j) ^ 2) ^ 2) := by
              congr 1
              have s1 : (∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m,
                  if i₁ = i₂ ∧ i₃ = i₄ then (a i₁) ^ 2 * (a i₃) ^ 2 else 0) =
                  (∑ j : Fin m, (a j) ^ 2) ^ 2 := by
                have hite : ∀ i₁ i₂ i₃ i₄ : Fin m,
                    (if i₁ = i₂ ∧ i₃ = i₄ then (a i₁) ^ 2 * (a i₃) ^ 2 else 0) =
                    (if i₂ = i₁ then (a i₁) ^ 2 else 0) * (if i₄ = i₃ then (a i₃) ^ 2 else 0) := by
                  intro i₁ i₂ i₃ i₄; by_cases h1 : i₁ = i₂ <;> by_cases h2 : i₃ = i₄ <;>
                    simp [h1, h2, eq_comm]
                simp_rw [hite]
                simp only [← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
                  ← Finset.sum_mul]
                rw [sq]
              have s2 : (∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m,
                  if i₁ = i₃ ∧ i₂ = i₄ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0) =
                  (∑ j : Fin m, (a j) ^ 2) ^ 2 := by
                have hite : ∀ i₁ i₂ i₃ i₄ : Fin m,
                    (if i₁ = i₃ ∧ i₂ = i₄ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0) =
                    (if i₃ = i₁ then (a i₁) ^ 2 else 0) * (if i₄ = i₂ then (a i₂) ^ 2 else 0) := by
                  intro i₁ i₂ i₃ i₄; by_cases h1 : i₁ = i₃ <;> by_cases h2 : i₂ = i₄ <;>
                    simp [h1, h2, eq_comm]
                simp_rw [hite]
                simp only [← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
                  ← Finset.sum_mul]
                rw [sq]
              have s3 : (∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m,
                  if i₁ = i₄ ∧ i₂ = i₃ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0) =
                  (∑ j : Fin m, (a j) ^ 2) ^ 2 := by
                have hite : ∀ i₁ i₂ i₃ i₄ : Fin m,
                    (if i₁ = i₄ ∧ i₂ = i₃ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0) =
                    (if i₃ = i₂ then (a i₂) ^ 2 else 0) * (if i₄ = i₁ then (a i₁) ^ 2 else 0) := by
                  intro i₁ i₂ i₃ i₄; by_cases h1 : i₁ = i₄ <;> by_cases h2 : i₂ = i₃ <;>
                    simp [h1, h2, eq_comm, mul_comm]
                simp_rw [hite]
                simp only [← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
                  ← Finset.sum_mul]
                rw [sq]
              rw [s1, s2, s3]; ring
      rw [hE2, div_le_iff₀ hNpos]
      linarith
    refine ⟨hE2, hE4, ?_⟩
    intro hE2_pos
    let S : Finset (Fin m → Bool) := Finset.univ.filter fun ε => E2 / 2 ≤ (R ε) ^ 2
    have hsplit : ∑ ε : Fin m → Bool, (R ε) ^ 2 ≤
        (E2 / 2) * N + ∑ ε ∈ S, (R ε) ^ 2 := by
      have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun ε => E2 / 2 ≤ (R ε) ^ 2)
        (fun ε => (R ε) ^ 2)).symm
      rw [h1]
      have hlo : ∑ ε ∈ Finset.univ.filter (fun ε => ¬ (E2 / 2 ≤ (R ε) ^ 2)), (R ε) ^ 2 ≤
          (E2 / 2) * N := by
        calc _ ≤ ∑ _ε ∈ Finset.univ.filter (fun ε => ¬ (E2 / 2 ≤ (R ε) ^ 2)), (E2 / 2) :=
                Finset.sum_le_sum fun ε hε => le_of_lt (not_le.mp (Finset.mem_filter.mp hε).2)
          _ ≤ ∑ _ε : Fin m → Bool, (E2 / 2) :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => by linarith
          _ = (E2 / 2) * N := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                  Fintype.card_bool, nsmul_eq_mul, N]; ring
      dsimp only [S]; linarith
    have hS_ge : (E2 / 2) * N ≤ ∑ ε ∈ S, (R ε) ^ 2 := by
      have hsum_eq : ∑ ε : Fin m → Bool, (R ε) ^ 2 = E2 * N := by
        dsimp only [E2]; field_simp [ne_of_gt hNpos]
      linarith
    have hcs : (∑ ε ∈ S, (R ε) ^ 2) ^ 2 ≤ (S.card : ℝ) * ∑ ε ∈ S, (R ε) ^ 4 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun ε => (R ε) ^ 2)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
      convert h using 2
      refine Finset.sum_congr rfl fun ε _ => by ring
    have h4_le : ∑ ε ∈ S, (R ε) ^ 4 ≤ E4 * N := by
      have h1 : ∑ ε ∈ S, (R ε) ^ 4 ≤ ∑ ε : Fin m → Bool, (R ε) ^ 4 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      have h2 : ∑ ε : Fin m → Bool, (R ε) ^ 4 = E4 * N := by
        dsimp only [E4]; field_simp [ne_of_gt hNpos]
      linarith
    have hmain : ((E2 / 2) * N) ^ 2 ≤ (S.card : ℝ) * (3 * E2 ^ 2 * N) := by
      have hsq_ge : ((E2 / 2) * N) ^ 2 ≤ (∑ ε ∈ S, (R ε) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hS_ge 2
      have h4_le' : (S.card : ℝ) * ∑ ε ∈ S, (R ε) ^ 4 ≤ (S.card : ℝ) * (3 * E2 ^ 2 * N) :=
        mul_le_mul_of_nonneg_left (le_trans h4_le (mul_le_mul_of_nonneg_right hE4 (le_of_lt hNpos)))
          (Nat.cast_nonneg _)
      exact le_trans hsq_ge (le_trans hcs h4_le')
    rw [le_div_iff₀ hNpos]
    change (1 / 12 : ℝ) * N ≤ (S.card : ℝ)
    have hpos : 0 < E2 ^ 2 * N := mul_pos (sq_pos_of_pos hE2_pos) hNpos
    nlinarith only [hmain, hpos]
  · -- (2) Chebyshev's monotone covariance inequality via `μ × μ`
    intro Ω _ μ _ X g hmono hintX hintg hintgX
    have hnn : ∀ p : Ω × Ω, 0 ≤ (g (X p.1) - g (X p.2)) * (X p.1 - X p.2) := by
      intro p
      rcases le_total (X p.1) (X p.2) with h | h
      · have hg := hmono h
        nlinarith
      · have hg := hmono h
        nlinarith
    have hint1 : Integrable (fun p : Ω × Ω => g (X p.1) * X p.1) (μ.prod μ) := hintgX.comp_fst μ
    have hint2 : Integrable (fun p : Ω × Ω => g (X p.1) * X p.2) (μ.prod μ) := hintg.mul_prod hintX
    have hint3 : Integrable (fun p : Ω × Ω => g (X p.2) * X p.1) (μ.prod μ) := (hintX.mul_prod hintg).congr
      (Filter.Eventually.of_forall fun p => mul_comm _ _)
    have hint4 : Integrable (fun p : Ω × Ω => g (X p.2) * X p.2) (μ.prod μ) := hintgX.comp_snd μ
    have hexp : ∀ p : Ω × Ω, (g (X p.1) - g (X p.2)) * (X p.1 - X p.2) =
        (((g (X p.1) * X p.1 - g (X p.1) * X p.2) - g (X p.2) * X p.1) + g (X p.2) * X p.2) :=
      fun _ => by ring
    have h0 : 0 ≤ ∫ p : Ω × Ω,
        (((g (X p.1) * X p.1 - g (X p.1) * X p.2) - g (X p.2) * X p.1) + g (X p.2) * X p.2)
        ∂(μ.prod μ) := integral_nonneg fun p => by rw [← hexp p]; exact hnn p
    have hint12 : Integrable (fun p : Ω × Ω => g (X p.1) * X p.1 - g (X p.1) * X p.2) (μ.prod μ) :=
      hint1.sub hint2
    have hint123 : Integrable (fun p : Ω × Ω =>
        (g (X p.1) * X p.1 - g (X p.1) * X p.2) - g (X p.2) * X p.1) (μ.prod μ) :=
      hint12.sub hint3
    rw [integral_add hint123 hint4, integral_sub hint12 hint3, integral_sub hint1 hint2] at h0
    have hI1 : ∫ p : Ω × Ω, g (X p.1) * X p.1 ∂(μ.prod μ) = ∫ ω, g (X ω) * X ω ∂μ := by
      simpa using integral_prod_mul (μ := μ) (ν := μ) (f := fun ω => g (X ω) * X ω) (g := fun _ => (1 : ℝ))
    have hI4 : ∫ p : Ω × Ω, g (X p.2) * X p.2 ∂(μ.prod μ) = ∫ ω, g (X ω) * X ω ∂μ := by
      simpa using integral_prod_mul (μ := μ) (ν := μ) (f := fun _ => (1 : ℝ)) (g := fun ω => g (X ω) * X ω)
    have hI2 : ∫ p : Ω × Ω, g (X p.1) * X p.2 ∂(μ.prod μ) = (∫ ω, g (X ω) ∂μ) * (∫ ω, X ω ∂μ) :=
      integral_prod_mul (μ := μ) (ν := μ) (f := fun ω => g (X ω)) (g := X)
    have hI3 : ∫ p : Ω × Ω, g (X p.2) * X p.1 ∂(μ.prod μ) = (∫ ω, g (X ω) ∂μ) * (∫ ω, X ω ∂μ) := by
      have hrew : (fun p : Ω × Ω => g (X p.2) * X p.1) = fun p => X p.1 * g (X p.2) :=
        funext fun p => mul_comm _ _
      rw [hrew, integral_prod_mul (μ := μ) (ν := μ) (f := X) (g := fun ω => g (X ω)), mul_comm]
    rw [hI1, hI2, hI3, hI4] at h0
    linarith

/-! ### Part C: Lemma 6.6 — Two-Marginal KL Identity & Measure-Theoretic Antisymmetric Hellinger–KL -/

lemma elem_hellinger_le_ulogu {u : ℝ} (hu : 0 ≤ u) :
    2 * (u - Real.sqrt u) ≤ if u = 0 then 0 else u * Real.log u := by
  by_cases h0 : u = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < u := lt_of_le_of_ne hu (Ne.symm h0)
    have hsqpos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hpos
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hsqpos)
    rw [Real.log_inv, Real.log_sqrt (le_of_lt hpos)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
    have hrew : u * ((Real.sqrt u)⁻¹ - 1) = Real.sqrt u - u := by
      rw [mul_sub, mul_one]
      have h1 : u * (Real.sqrt u)⁻¹ = Real.sqrt u :=
        calc u * (Real.sqrt u)⁻¹
            = (Real.sqrt u * Real.sqrt u) * (Real.sqrt u)⁻¹ := by
              rw [Real.mul_self_sqrt (le_of_lt hpos)]
          _ = Real.sqrt u := by rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hsqpos), mul_one]
      rw [h1]
    linarith

lemma elem_hellinger_le_klFun {u : ℝ} (hu : 0 ≤ u) :
    (Real.sqrt u - 1) ^ 2 ≤ klFun u := by
  unfold klFun
  have hsq : (Real.sqrt u - 1) ^ 2 = u - 2 * Real.sqrt u + 1 := by
    rw [sub_sq, Real.sq_sqrt hu]; ring
  rw [hsq]
  have h := elem_hellinger_le_ulogu hu
  by_cases h0 : u = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte] at h
    linarith

/-- Scalar Cauchy–Schwarz for nonnegative integrable squares via AM–GM:
`(∫ u * v ∂ρ) ≤ √((∫ u² ∂ρ) * (∫ v² ∂ρ))` whenever `u, v ≥ 0`, `u²`, `v²`, `u*v` integrable. -/
lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {u v : Ω → ℝ}
    (_hu_nn : ∀ ω, 0 ≤ u ω) (_hv_nn : ∀ ω, 0 ≤ v ω)
    (hu2 : Integrable (fun ω => (u ω) ^ 2) ρ)
    (hv2 : Integrable (fun ω => (v ω) ^ 2) ρ)
    (huv : Integrable (fun ω => u ω * v ω) ρ) :
    ∫ ω, u ω * v ω ∂ρ ≤ Real.sqrt ((∫ ω, (u ω) ^ 2 ∂ρ) * (∫ ω, (v ω) ^ 2 ∂ρ)) := by
  let A := ∫ ω, (u ω) ^ 2 ∂ρ
  let B := ∫ ω, (v ω) ^ 2 ∂ρ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hamgm : ∀ t : ℝ, 0 < t →
      ∫ ω, u ω * v ω ∂ρ ≤ (t / 2) * A + (1 / (2 * t)) * B := by
    intro t ht
    have hpt : ∀ ω, u ω * v ω ≤ (t / 2) * (u ω) ^ 2 + (1 / (2 * t)) * (v ω) ^ 2 := by
      intro ω
      have hsq : 0 ≤ (t * u ω - v ω) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ (t * u ω - v ω) ^ 2 / (2 * t) := div_nonneg hsq (by positivity)
      have heq : (t * u ω - v ω) ^ 2 / (2 * t) =
          (t / 2) * (u ω) ^ 2 + (1 / (2 * t)) * (v ω) ^ 2 - u ω * v ω := by
        field_simp [ne_of_gt ht]; ring
      linarith
    have hint_rhs : Integrable (fun ω => (t / 2) * (u ω) ^ 2 + (1 / (2 * t)) * (v ω) ^ 2) ρ :=
      (hu2.const_mul (t / 2)).add (hv2.const_mul (1 / (2 * t)))
    calc ∫ ω, u ω * v ω ∂ρ
        ≤ ∫ ω, ((t / 2) * (u ω) ^ 2 + (1 / (2 * t)) * (v ω) ^ 2) ∂ρ :=
          integral_mono huv hint_rhs hpt
      _ = (t / 2) * A + (1 / (2 * t)) * B := by
          rw [integral_add (hu2.const_mul _) (hv2.const_mul _),
            integral_const_mul, integral_const_mul]
  change ∫ ω, u ω * v ω ∂ρ ≤ Real.sqrt (A * B)
  by_cases hA0 : A = 0
  · -- If `A = 0`, send `t → ∞`: `∫ u v ≤ B / (2 t)` for all `t > 0`, so `∫ u v ≤ 0 = √(0 * B)`.
    rw [hA0, zero_mul, Real.sqrt_zero]
    by_contra hpos
    push Not at hpos
    have hI : 0 < ∫ ω, u ω * v ω ∂ρ := hpos
    let t := (B + 1) / (∫ ω, u ω * v ω ∂ρ)
    have ht : 0 < t := by positivity
    have h1 := hamgm t ht
    rw [hA0, mul_zero, zero_add] at h1
    have h2 : (1 / (2 * t)) * B = B / (2 * (B + 1)) * (∫ ω, u ω * v ω ∂ρ) := by
      dsimp only [t]; field_simp [ne_of_gt hI, ne_of_gt (by linarith : 0 < B + 1)]
    have h3 : B / (2 * (B + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    nlinarith
  · by_cases hB0 : B = 0
    · rw [hB0, mul_zero, Real.sqrt_zero]
      by_contra hpos
      push Not at hpos
      have hI : 0 < ∫ ω, u ω * v ω ∂ρ := hpos
      let t := (∫ ω, u ω * v ω ∂ρ) / (A + 1)
      have ht : 0 < t := by positivity
      have h1 := hamgm t ht
      rw [hB0, mul_zero, add_zero] at h1
      have h2 : (t / 2) * A = A / (2 * (A + 1)) * (∫ ω, u ω * v ω ∂ρ) := by
        dsimp only [t]; field_simp [ne_of_gt (by linarith : 0 < A + 1)]
      have h3 : A / (2 * (A + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      nlinarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      let t := Real.sqrt (B / A)
      have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hBpos hApos)
      have h1 := hamgm t ht
      have hval : (t / 2) * A + (1 / (2 * t)) * B = Real.sqrt (A * B) := by
        dsimp only [t]
        rw [Real.sqrt_div (le_of_lt hBpos)]
        have hsqA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hApos
        have hsqB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBpos
        rw [Real.sqrt_mul (le_of_lt hApos)]
        have hAA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt (le_of_lt hApos)
        have hBB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt (le_of_lt hBpos)
        field_simp [ne_of_gt hsqA, ne_of_gt hsqB]
        nlinarith
      linarith

theorem lem_kl_tools : lemKLToolsStmt := by
  refine ⟨fun _ hu => elem_hellinger_le_ulogu hu, ?_, ?_⟩
  · -- (2) Finite exact two-marginal KL decomposition `A + B = klProd + mi`, `mi ≥ 0`
    intro ι _ μ ν hμ_nn hμ_sum hν_pos hν_sum μ₁ μ₂ A B klProd mi
    have hμ₁_nn : ∀ x, 0 ≤ μ₁ x := fun x => Finset.sum_nonneg fun y _ => hμ_nn (x, y)
    have hμ₂_nn : ∀ y, 0 ≤ μ₂ y := fun y => Finset.sum_nonneg fun x _ => hμ_nn (x, y)
    have hμ_le1 : ∀ x y, μ (x, y) ≤ μ₁ x := fun x y =>
      Finset.single_le_sum (fun y' _ => hμ_nn (x, y')) (Finset.mem_univ y)
    have hμ_le2 : ∀ x y, μ (x, y) ≤ μ₂ y := fun x y =>
      Finset.single_le_sum (fun x' _ => hμ_nn (x', y)) (Finset.mem_univ x)
    have hAB : A + B = klProd + mi := by
      dsimp only [A, B, klProd, mi, finKL]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun y x => if μ₂ y ≤ 0 then 0 else klTerm (μ (x, y)) (μ₂ y * ν x))]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hpos : 0 < μ (x, y)
      · have h1pos : 0 < μ₁ x := lt_of_lt_of_le hpos (hμ_le1 x y)
        have h2pos : 0 < μ₂ y := lt_of_lt_of_le hpos (hμ_le2 x y)
        have hnot0 : ¬ μ (x, y) ≤ 0 := not_le.mpr hpos
        have hnot1 : ¬ μ₁ x ≤ 0 := not_le.mpr h1pos
        have hnot2 : ¬ μ₂ y ≤ 0 := not_le.mpr h2pos
        simp only [hnot0, hnot1, hnot2, ↓reduceIte, klTerm]
        have hlog1 : Real.log (μ (x, y) / (μ₁ x * ν y)) + Real.log (μ (x, y) / (μ₂ y * ν x)) =
            Real.log (μ (x, y) / (ν x * ν y)) + Real.log (μ (x, y) / (μ₁ x * μ₂ y)) := by
          rw [← Real.log_mul (ne_of_gt (div_pos hpos (mul_pos h1pos (hν_pos y))))
                (ne_of_gt (div_pos hpos (mul_pos h2pos (hν_pos x)))),
              ← Real.log_mul (ne_of_gt (div_pos hpos (mul_pos (hν_pos x) (hν_pos y))))
                (ne_of_gt (div_pos hpos (mul_pos h1pos h2pos)))]
          congr 1; field_simp [ne_of_gt h1pos, ne_of_gt h2pos, ne_of_gt (hν_pos x), ne_of_gt (hν_pos y)]
        nlinarith
      · have hle0 : μ (x, y) ≤ 0 := not_lt.mp hpos
        simp only [hle0, ↓reduceIte, klTerm]
        split_ifs <;> ring
    have hmi_nn : 0 ≤ mi := by
      dsimp only [mi]
      have hterm : ∀ p : ι × ι,
          μ p - μ₁ p.1 * μ₂ p.2 ≤
            if μ p ≤ 0 then 0 else klTerm (μ p) (μ₁ p.1 * μ₂ p.2) := by
        intro p
        by_cases hp : μ p ≤ 0
        · simp only [hp, ↓reduceIte]
          have h0 : μ p = 0 := le_antisymm hp (hμ_nn p)
          rw [h0, zero_sub]
          linarith [mul_nonneg (hμ₁_nn p.1) (hμ₂_nn p.2)]
        · have hpos : 0 < μ p := not_le.mp hp
          have h1pos : 0 < μ₁ p.1 := lt_of_lt_of_le hpos (hμ_le1 p.1 p.2)
          have h2pos : 0 < μ₂ p.2 := lt_of_lt_of_le hpos (hμ_le2 p.1 p.2)
          simp only [hp, ↓reduceIte, klTerm]
          have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos h1pos h2pos) hpos)
          rw [Real.log_div (ne_of_gt (mul_pos h1pos h2pos)) (ne_of_gt hpos),
              Real.log_div (ne_of_gt hpos) (ne_of_gt (mul_pos h1pos h2pos))] at *
          have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
          have hsimp : μ p * (μ₁ p.1 * μ₂ p.2 / μ p - 1) = μ₁ p.1 * μ₂ p.2 - μ p := by
            field_simp [ne_of_gt hpos]
          linarith
      have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hterm p
      have hprod_sum : ∑ p : ι × ι, μ₁ p.1 * μ₂ p.2 = 1 := by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum]
        have hsum1 : ∑ x : ι, μ₁ x = 1 := by
          dsimp only [μ₁]; rw [← Fintype.sum_prod_type]; exact hμ_sum
        have hsum2 : ∑ y : ι, μ₂ y = 1 := by
          dsimp only [μ₂]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact hμ_sum
        rw [← Finset.sum_mul, hsum1, hsum2, one_mul]
      rw [Finset.sum_sub_distrib, hμ_sum, hprod_sum, sub_self] at hsum
      exact hsum
    exact ⟨hAB, hmi_nn, by linarith⟩
  · -- (3) Full measure-theoretic Lemma 6.6(2): one-sided antisymmetric Hellinger–KL bound!
    intro E _ μ ρ _ _ g hswap hkl_ne hgm hgbnd hanti
    rcases hgbnd with ⟨M0, hM0⟩
    let M : ℝ := max 0 M0
    have hM_nn : 0 ≤ M := le_max_left 0 M0
    have hM : ∀ p, |g p| ≤ M := fun p => le_trans (hM0 p) (le_max_right 0 M0)
    have ⟨hac, hint_llr⟩ := klDiv_ne_top_iff.mp hkl_ne
    let f : E × E → ℝ := fun p => (μ.rnDeriv ρ p).toReal
    let fstar : E × E → ℝ := fun p => f (Prod.swap p)
    have hf_nn : ∀ p, 0 ≤ f p := fun _ => ENNReal.toReal_nonneg
    have hfstar_nn : ∀ p, 0 ≤ fstar p := fun _ => ENNReal.toReal_nonneg
    have hfm : Measurable f := (μ.measurable_rnDeriv ρ).ennreal_toReal
    have hfstarm : Measurable fstar := hfm.comp measurable_swap
    have hf_int : Integrable f ρ := Measure.integrable_toReal_rnDeriv
    have hswap_mp : MeasurePreserving (MeasurableEquiv.prodComm (α := E) (β := E)) ρ ρ :=
      ⟨MeasurableEquiv.prodComm.measurable, hswap⟩
    have hfstar_int : Integrable fstar ρ :=
      (hswap_mp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hf_int
    -- Express `∫ h ∂μ = ∫ h * f ∂ρ` for any bounded measurable `h`:
    have hint_mu_eq : ∀ (h : E × E → ℝ), Measurable h → (∃ C, 0 ≤ C ∧ ∀ p, |h p| ≤ C) →
        Integrable (fun p => h p * f p) ρ ∧ ∫ p, h p ∂μ = ∫ p, h p * f p ∂ρ := by
      intro h hhm ⟨C, hCnn, hC⟩
      have hint_hf : Integrable (fun p => h p * f p) ρ := by
        refine (hf_int.const_mul C).mono' (hhm.mul hfm).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn p)]
        exact mul_le_mul_of_nonneg_right (hC p) (hf_nn p)
      refine ⟨hint_hf, ?_⟩
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ρ hac]
      rw [integral_withDensity_eq_integral_toReal_smul (μ.measurable_rnDeriv ρ) (μ.rnDeriv_lt_top ρ)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p => by simp [f, mul_comm])
    have hgf := hint_mu_eq g hgm ⟨M, hM_nn, hM⟩
    have hgplus_m : Measurable (fun p => max 0 (g p)) := measurable_const.max hgm
    have hgplus_bnd : ∀ p, |max 0 (g p)| ≤ M := by
      intro p; rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le hM_nn (le_trans (le_abs_self _) (hM p))
    have hgplus_sq_bnd : ∀ p, |(max 0 (g p)) ^ 2| ≤ M ^ 2 := by
      intro p; rw [abs_of_nonneg (sq_nonneg _)]
      have hgp : max 0 (g p) ≤ M := by
        have := hgplus_bnd p; rwa [abs_of_nonneg (le_max_left 0 (g p))] at this
      exact pow_le_pow_left₀ (le_max_left 0 (g p)) hgp 2
    have hgplus2 := hint_mu_eq (fun p => (max 0 (g p)) ^ 2) (hgplus_m.pow_const 2)
      ⟨M ^ 2, sq_nonneg M, hgplus_sq_bnd⟩
    -- Exact antisymmetric swap identity: `∫ g ∂μ = ∫ (max 0 g) * (f - fstar) ∂ρ`!
    have hint_gplus_f : Integrable (fun p => max 0 (g p) * f p) ρ :=
      (hint_mu_eq (fun p => max 0 (g p)) hgplus_m ⟨M, hM_nn, hgplus_bnd⟩).1
    have hint_gplus_fstar : Integrable (fun p => max 0 (g p) * fstar p) ρ := by
      refine (hfstar_int.const_mul M).mono' (hgplus_m.mul hfstarm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfstar_nn p)]
      exact mul_le_mul_of_nonneg_right (hgplus_bnd p) (hfstar_nn p)
    have hswap_id : ∫ p, g p ∂μ = ∫ p, max 0 (g p) * (f p - fstar p) ∂ρ := by
      rw [hgf.2]
      have hdecomp : ∀ p, g p = max 0 (g p) - max 0 (g (Prod.swap p)) := by
        intro p
        rcases p with ⟨x, y⟩
        simp only [Prod.swap_prod_mk, hanti y x]
        rcases le_total 0 (g (x, y)) with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      have hint_gneg_f : Integrable (fun p => max 0 (g (Prod.swap p)) * f p) ρ := by
        refine (hf_int.const_mul M).mono'
          ((hgplus_m.comp measurable_swap).mul hfm).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn p)]
        exact mul_le_mul_of_nonneg_right (hgplus_bnd (Prod.swap p)) (hf_nn p)
      have hrew1 : (fun p => g p * f p) =
          fun p => max 0 (g p) * f p - max 0 (g (Prod.swap p)) * f p := by
        funext p; rw [← sub_mul, ← hdecomp p]
      rw [hrew1, integral_sub hint_gplus_f hint_gneg_f]
      have hswap_term : ∫ p, max 0 (g (Prod.swap p)) * f p ∂ρ =
          ∫ p, max 0 (g p) * fstar p ∂ρ := by
        have h := hswap_mp.integral_comp' (g := fun p : E × E => max 0 (g p) * fstar p)
        have hpc : ∀ p : E × E, MeasurableEquiv.prodComm p = p.swap := fun _ => rfl
        simpa [fstar, hpc, Prod.swap_swap] using h
      rw [hswap_term, ← integral_sub hint_gplus_f hint_gplus_fstar]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)
    -- Bound Hellinger squared `∫ (√f - √fstar)² ∂ρ ≤ 4 * (klDiv μ ρ).toReal`!
    have hkl_int : Integrable (fun p => klFun (f p)) ρ :=
      (integrable_klFun_rnDeriv_iff hac).mpr hint_llr
    have hkl_eq : (klDiv μ ρ).toReal = ∫ p, klFun (f p) ∂ρ :=
      toReal_klDiv_eq_integral_klFun hac
    have hH1_int : Integrable (fun p => (Real.sqrt (f p) - 1) ^ 2) ρ := by
      refine hkl_int.mono' ((hfm.sqrt.sub measurable_const).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact elem_hellinger_le_klFun (hf_nn p)
    have hH1_le : ∫ p, (Real.sqrt (f p) - 1) ^ 2 ∂ρ ≤ (klDiv μ ρ).toReal := by
      rw [hkl_eq]
      exact integral_mono hH1_int hkl_int fun p => elem_hellinger_le_klFun (hf_nn p)
    have hH2_int : Integrable (fun p => (Real.sqrt (fstar p) - 1) ^ 2) ρ :=
      (hswap_mp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hH1_int
    have hH2_eq : ∫ p, (Real.sqrt (fstar p) - 1) ^ 2 ∂ρ = ∫ p, (Real.sqrt (f p) - 1) ^ 2 ∂ρ := by
      have hpc : ∀ p : E × E, MeasurableEquiv.prodComm p = p.swap := fun _ => rfl
      simpa [fstar, hpc] using
        hswap_mp.integral_comp' (g := fun p : E × E => (Real.sqrt (f p) - 1) ^ 2)
    have hHdiff_int : Integrable (fun p => (Real.sqrt (f p) - Real.sqrt (fstar p)) ^ 2) ρ := by
      refine ((hH1_int.const_mul 2).add (hH2_int.const_mul 2)).mono'
        ((hfm.sqrt.sub hfstarm.sqrt).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg ((Real.sqrt (f p) - 1) + (Real.sqrt (fstar p) - 1))]
    have hHdiff_le : ∫ p, (Real.sqrt (f p) - Real.sqrt (fstar p)) ^ 2 ∂ρ ≤
        4 * (klDiv μ ρ).toReal := by
      calc ∫ p, (Real.sqrt (f p) - Real.sqrt (fstar p)) ^ 2 ∂ρ
          ≤ ∫ p, (2 * (Real.sqrt (f p) - 1) ^ 2 + 2 * (Real.sqrt (fstar p) - 1) ^ 2) ∂ρ :=
            integral_mono hHdiff_int ((hH1_int.const_mul 2).add (hH2_int.const_mul 2)) fun p => by
              nlinarith [sq_nonneg ((Real.sqrt (f p) - 1) + (Real.sqrt (fstar p) - 1))]
        _ = 2 * ∫ p, (Real.sqrt (f p) - 1) ^ 2 ∂ρ + 2 * ∫ p, (Real.sqrt (fstar p) - 1) ^ 2 ∂ρ := by
            rw [integral_add (hH1_int.const_mul 2) (hH2_int.const_mul 2),
              integral_const_mul, integral_const_mul]
        _ ≤ 4 * (klDiv μ ρ).toReal := by rw [hH2_eq]; linarith
    -- Pointwise bound `(max 0 g) * (f - fstar) ≤ 2 * (max 0 g * √f) * |√f - √fstar|` + Cauchy–Schwarz!
    let U : E × E → ℝ := fun p => max 0 (g p) * Real.sqrt (f p)
    let V : E × E → ℝ := fun p => |Real.sqrt (f p) - Real.sqrt (fstar p)|
    have hU2_eq : (fun p => (U p) ^ 2) = fun p => (max 0 (g p)) ^ 2 * f p := by
      funext p; dsimp only [U]; rw [mul_pow, Real.sq_sqrt (hf_nn p)]
    have hV2_eq : (fun p => (V p) ^ 2) = fun p => (Real.sqrt (f p) - Real.sqrt (fstar p)) ^ 2 := by
      funext p; dsimp only [V]; exact sq_abs _
    have hU2_int : Integrable (fun p => (U p) ^ 2) ρ := by rw [hU2_eq]; exact hgplus2.1
    have hV2_int : Integrable (fun p => (V p) ^ 2) ρ := by rw [hV2_eq]; exact hHdiff_int
    have hUV_int : Integrable (fun p => U p * V p) ρ := by
      refine (hU2_int.add hV2_int).mono'
        ((hgplus_m.mul hfm.sqrt).mul (continuous_abs.measurable.comp (hfm.sqrt.sub hfstarm.sqrt))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      have hUnn : 0 ≤ U p := mul_nonneg (le_max_left _ _) (Real.sqrt_nonneg _)
      have hVnn : 0 ≤ V p := abs_nonneg _
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hUnn hVnn)]
      nlinarith [sq_nonneg (U p - V p)]
    have hpt_le : ∀ p, max 0 (g p) * (f p - fstar p) ≤ 2 * (U p * V p) := by
      intro p
      have hgp : 0 ≤ max 0 (g p) := le_max_left _ _
      by_cases hfg : fstar p ≤ f p
      · have hsq_le : Real.sqrt (fstar p) ≤ Real.sqrt (f p) := Real.sqrt_le_sqrt hfg
        have hdiff : f p - fstar p = (Real.sqrt (f p) + Real.sqrt (fstar p)) * (Real.sqrt (f p) - Real.sqrt (fstar p)) := by
          have := Real.sq_sqrt (hf_nn p)
          have := Real.sq_sqrt (hfstar_nn p)
          nlinarith
        have hsum_le : Real.sqrt (f p) + Real.sqrt (fstar p) ≤ 2 * Real.sqrt (f p) := by linarith
        have h1 : f p - fstar p ≤ 2 * Real.sqrt (f p) * |Real.sqrt (f p) - Real.sqrt (fstar p)| := by
          rw [hdiff, abs_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_right hsum_le (by linarith)
        have h2 := mul_le_mul_of_nonneg_left h1 hgp
        dsimp only [U, V]; linarith
      · have hneg : max 0 (g p) * (f p - fstar p) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hgp (by linarith)
        have hpos : 0 ≤ 2 * (U p * V p) := by
          dsimp only [U, V]; exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hgp (Real.sqrt_nonneg _)) (abs_nonneg _))
        linarith
    have hcs := integral_mul_le_sqrt_mul_sqrt ρ
      (fun p => mul_nonneg (le_max_left _ _) (Real.sqrt_nonneg _))
      (fun _ => abs_nonneg _) hU2_int hV2_int hUV_int
    have hint_diff : Integrable (fun p => max 0 (g p) * (f p - fstar p)) ρ :=
      (hint_gplus_f.sub hint_gplus_fstar).congr
        (Filter.Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
    calc ∫ p, g p ∂μ
        = ∫ p, max 0 (g p) * (f p - fstar p) ∂ρ := hswap_id
      _ ≤ ∫ p, 2 * (U p * V p) ∂ρ := integral_mono hint_diff (hUV_int.const_mul 2) hpt_le
      _ = 2 * ∫ p, U p * V p ∂ρ := integral_const_mul 2 _
      _ ≤ 2 * Real.sqrt ((∫ p, (U p) ^ 2 ∂ρ) * (∫ p, (V p) ^ 2 ∂ρ)) :=
          mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ 2 * Real.sqrt ((∫ p, (max 0 (g p)) ^ 2 ∂μ) * (4 * (klDiv μ ρ).toReal)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.sqrt_le_sqrt
          rw [hU2_eq, ← hgplus2.2, hV2_eq]
          exact mul_le_mul_of_nonneg_left hHdiff_le (integral_nonneg fun _ => sq_nonneg _)
      _ = 4 * Real.sqrt ((∫ p, (max 0 (g p)) ^ 2 ∂μ) * (klDiv μ ρ).toReal) := by
          have hrew : (∫ p, (max 0 (g p)) ^ 2 ∂μ) * (4 * (klDiv μ ρ).toReal) =
              4 * ((∫ p, (max 0 (g p)) ^ 2 ∂μ) * (klDiv μ ρ).toReal) := by ring
          rw [hrew, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          ring

/-! ### Part D: Selected Section 6 Scalar Overlap Rearrangement & General Weight Lemmas -/

theorem thm_ais_and_corollary : thmAISAndCorollaryStmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Scalar overlap rearrangement from split + radical premise
    intro n T A C_B ell alpha alphaF hn hCB hell hαF_pos hαF_le1 hα_le hrad
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let denom : ℝ := ell * ((n : ℝ) + (T : ℝ) * ell ^ 6 / (n : ℝ))
    have hdenom_pos : 0 < denom := by dsimp only [denom]; positivity
    have hT2_pos : (0 : ℝ) < (T : ℝ) + 2 := by positivity
    have hrad' : (n : ℝ) / 20 ≤
        4 * Real.sqrt (C_B * denom * (2 * Real.log (1 / alphaF) + 2 * Real.log ((T : ℝ) + 2))) := by
      dsimp only [denom]; convert hrad using 3; ring
    have hsq : ((n : ℝ) / 20) ^ 2 ≤
        (4 * Real.sqrt (C_B * denom * (2 * Real.log (1 / alphaF) + 2 * Real.log ((T : ℝ) + 2)))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hrad' 2
    have harg_nn : 0 ≤ C_B * denom * (2 * Real.log (1 / alphaF) + 2 * Real.log ((T : ℝ) + 2)) := by
      have h1 : 0 ≤ Real.log (1 / alphaF) := Real.log_nonneg ((one_le_div hαF_pos).mpr hαF_le1)
      have h2 : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])
      positivity
    rw [mul_pow, Real.sq_sqrt harg_nn] at hsq
    have hlog_ge : (n : ℝ) ^ 2 / (2 * 80 ^ 2 * C_B * denom) ≤
        Real.log (1 / alphaF) + Real.log ((T : ℝ) + 2) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hlog_comb : Real.log (1 / alphaF) + Real.log ((T : ℝ) + 2) =
        Real.log (((T : ℝ) + 2) / alphaF) := by
      rw [← Real.log_mul (ne_of_gt (one_div_pos.mpr hαF_pos)) (ne_of_gt hT2_pos)]
      congr 1; ring
    rw [hlog_comb] at hlog_ge
    have hexp := Real.exp_le_exp.mpr hlog_ge
    rw [Real.exp_log (div_pos hT2_pos hαF_pos)] at hexp
    have hαF_bound : alphaF ≤ ((T : ℝ) + 2) * Real.exp (-((n : ℝ) ^ 2 / (2 * 80 ^ 2 * C_B * denom))) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      rw [le_div_iff₀ hαF_pos] at hexp
      linarith
    have hexp_eq : -((n : ℝ) ^ 2 / (2 * 80 ^ 2 * C_B * denom)) =
        -(1 / (2 * 80 ^ 2 * C_B)) * (n : ℝ) ^ 2 / denom := by
      field_simp [ne_of_gt hCB, ne_of_gt hdenom_pos]
    rw [hexp_eq] at hαF_bound
    exact le_trans hα_le (add_le_add (le_refl _) hαF_bound)
  · -- (2) Corollary 1(1): Markov mass bound `P{Y ≥ c} ≤ α / min(1, c)`
    intro Ω _ P _ Y c hYm hYnn hc alpha
    have hmin_pos : 0 < min (1 : ℝ) c := lt_min zero_lt_one hc
    have hint_min : Integrable (fun ω => min (1 : ℝ) (Y ω)) P :=
      (integrable_const (1 : ℝ)).mono' (measurable_const.min hYm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (hYnn ω))]
          exact min_le_left _ _)
    have hmeas_s : MeasurableSet {ω | c ≤ Y ω} := measurableSet_le measurable_const hYm
    have hmarkov : min (1 : ℝ) c * (P {ω | c ≤ Y ω}).toReal ≤ alpha := by
      have h1 : min (1 : ℝ) c * (P {ω | c ≤ Y ω}).toReal =
          ∫ _ in {ω | c ≤ Y ω}, min (1 : ℝ) c ∂P := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      rw [h1]
      calc ∫ _ in {ω | c ≤ Y ω}, min (1 : ℝ) c ∂P
          ≤ ∫ ω in {ω | c ≤ Y ω}, min (1 : ℝ) (Y ω) ∂P :=
            setIntegral_mono_on (integrableOn_const (by simp)) hint_min.integrableOn hmeas_s
              fun ω hω => min_le_min_left 1 hω
        _ ≤ ∫ ω, min (1 : ℝ) (Y ω) ∂P :=
            setIntegral_le_integral hint_min
              (Filter.Eventually.of_forall fun ω => le_min zero_le_one (hYnn ω))
    exact (le_div_iff₀' hmin_pos).mpr hmarkov
  · -- (3) Corollary 1(2): Second-moment variance explosion `1/(4α) - 1 ≤ E[Y²] - 1`
    intro Ω _ P _ Y hYm hYnn hintY hintY2 hmean alpha hα_pos hα_le
    let S : Set Ω := {ω | (1 : ℝ) ≤ Y ω}
    have hSm : MeasurableSet S := measurableSet_le measurable_const hYm
    have hP_le : (P S).toReal ≤ alpha := by
      have hint_min : Integrable (fun ω => min (1 : ℝ) (Y ω)) P :=
        (integrable_const (1 : ℝ)).mono' (measurable_const.min hYm).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (hYnn ω))]
            exact min_le_left _ _)
      have h1 : (P S).toReal = ∫ _ in S, (1 : ℝ) ∂P := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      rw [h1]
      calc ∫ _ in S, (1 : ℝ) ∂P
          ≤ ∫ ω in S, min (1 : ℝ) (Y ω) ∂P :=
            setIntegral_mono_on (integrableOn_const (by simp)) hint_min.integrableOn hSm
              fun ω hω => le_min (le_refl 1) hω
        _ ≤ alpha := setIntegral_le_integral hint_min
              (Filter.Eventually.of_forall fun ω => le_min zero_le_one (hYnn ω))
    have hsplit : ∫ ω in S, Y ω ∂P + ∫ ω in Sᶜ, Y ω ∂P = 1 := by
      rw [integral_add_compl hSm hintY, hmean]
    have hcomp_le : ∫ ω in Sᶜ, Y ω ∂P ≤ alpha := by
      have hint_min : Integrable (fun ω => min (1 : ℝ) (Y ω)) P :=
        (integrable_const (1 : ℝ)).mono' (measurable_const.min hYm).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (hYnn ω))]
            exact min_le_left _ _)
      calc ∫ ω in Sᶜ, Y ω ∂P
          = ∫ ω in Sᶜ, min (1 : ℝ) (Y ω) ∂P :=
            setIntegral_congr_fun hSm.compl fun ω hω => by
              have hlt : Y ω < 1 := not_le.mp hω
              exact (min_eq_right (le_of_lt hlt)).symm
        _ ≤ alpha := setIntegral_le_integral hint_min
              (Filter.Eventually.of_forall fun ω => le_min zero_le_one (hYnn ω))
    have hS_mass : (1 / 2 : ℝ) ≤ ∫ ω in S, Y ω ∂P := by linarith
    -- Cauchy–Schwarz on `S`: `(∫_S Y)² ≤ P(S) * ∫_S Y² ≤ alpha * E[Y²]`
    have h1Y : Integrable (fun ω => (1 : ℝ) * Y ω) (P.restrict S) := by
      simp_rw [one_mul]; exact hintY.integrableOn
    have hcs := integral_mul_le_sqrt_mul_sqrt (P.restrict S)
      (u := fun _ => (1 : ℝ)) (v := Y)
      (fun _ => zero_le_one) hYnn
      (by simp)
      hintY2.integrableOn
      h1Y
    simp only [one_mul, one_pow, integral_const, Measure.restrict_apply_univ, smul_eq_mul,
      mul_one, Measure.real] at hcs
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_trans hS_mass hcs) 2
    have hnn_rad : 0 ≤ (P S).toReal * ∫ ω in S, (Y ω) ^ 2 ∂P :=
      mul_nonneg ENNReal.toReal_nonneg (setIntegral_nonneg hSm fun _ _ => sq_nonneg _)
    rw [Real.sq_sqrt hnn_rad] at hsq
    have hY2_ge : ∫ ω in S, (Y ω) ^ 2 ∂P ≤ ∫ ω, (Y ω) ^ 2 ∂P :=
      setIntegral_le_integral hintY2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    have h14 : (1 / 4 : ℝ) ≤ alpha * ∫ ω, (Y ω) ^ 2 ∂P := by
      have h1 : (P S).toReal * ∫ ω in S, (Y ω) ^ 2 ∂P ≤ alpha * ∫ ω, (Y ω) ^ 2 ∂P :=
        mul_le_mul hP_le hY2_ge (setIntegral_nonneg hSm fun _ _ => sq_nonneg _) (le_of_lt hα_pos)
      linarith
    have hdiv : 1 / (4 * alpha) ≤ ∫ ω, (Y ω) ^ 2 ∂P := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  · -- (4) Corollary 1(3): Convex combination mixture bound `P{∑ γ_r Y_r ≥ 1/2} ≤ 2 m α`
    intro Ω _ P _ m Y γ alpha hYm hγnn hγsum hbound
    have hsub : {ω | (1 / 2 : ℝ) ≤ ∑ r : Fin m, γ r * Y r ω} ⊆
        ⋃ r : Fin m, {ω | (1 / 2 : ℝ) ≤ Y r ω} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
      have hlt : ∑ r : Fin m, γ r * Y r ω < 1 / 2 := by
        have hpos_r : ∃ r0 : Fin m, 0 < γ r0 := by
          by_contra hall
          push Not at hall
          have h0 : ∑ r : Fin m, γ r = 0 :=
            Finset.sum_eq_zero fun r _ => le_antisymm (hall r) (hγnn r)
          linarith
        rcases hpos_r with ⟨r0, hr0⟩
        have hsum_lt : ∑ r : Fin m, γ r * Y r ω < ∑ r : Fin m, γ r * (1 / 2 : ℝ) := by
          refine Finset.sum_lt_sum (fun r _ => mul_le_mul_of_nonneg_left (le_of_lt (hnot r)) (hγnn r)) ?_
          exact ⟨r0, Finset.mem_univ r0, mul_lt_mul_of_pos_left (hnot r0) hr0⟩
        rw [← Finset.sum_mul, hγsum, one_mul] at hsum_lt
        exact hsum_lt
      exact not_lt.mpr hω hlt
    have hle_enn : P {ω | (1 / 2 : ℝ) ≤ ∑ r : Fin m, γ r * Y r ω} ≤
        ∑ r : Fin m, P {ω | (1 / 2 : ℝ) ≤ Y r ω} :=
      le_trans (measure_mono hsub) (measure_iUnion_fintype_le _ _)
    have hto := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun r _ => measure_ne_top _ _) hle_enn
    rw [ENNReal.toReal_sum fun r _ => measure_ne_top _ _] at hto
    calc (P {ω | (1 / 2 : ℝ) ≤ ∑ r : Fin m, γ r * Y r ω}).toReal
        ≤ ∑ r : Fin m, (P {ω | (1 / 2 : ℝ) ≤ Y r ω}).toReal := hto
      _ ≤ ∑ _r : Fin m, (2 * alpha) := Finset.sum_le_sum fun r _ => hbound r
      _ = 2 * (m : ℝ) * alpha := by simp; ring

end SuperquadVolLB
