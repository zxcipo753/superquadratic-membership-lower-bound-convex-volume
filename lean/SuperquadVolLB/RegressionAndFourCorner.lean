module

public import SuperquadVolLB.Defs
public import SuperquadVolLB.SpecDefs
public import SuperquadVolLB.SpecGate
public import SuperquadVolLB.OracleModel
public import SuperquadVolLB.GaussianAndGeometry
public import SuperquadVolLB.PSDAndEnergy
public import SuperquadVolLB.AISAndKL
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# SuperquadVolLB.RegressionAndFourCorner

Section 4.2, Section 4.3, and conditional squared-norm recovery components of `M2_21 v1.1.0`:
- **Lemma 4.3 (`lemRegressionAndTraceBoundStmt`)**:
  1. Exact Gaussian regression identity on `singleBlockMeasure n N` via the leaf-invariant
     Cameron–Martin shift `T_t(G, Z) = (G + t e_s, Z - (λ t) e_s)` and parametric
     differentiation at `t = 0`:
     `p⁻¹ ∫_E G_r (G_s - S_G s) = δ_{rs}` and
     `C_G(E)_{rs} - δ_{rs} = p⁻¹ ∫_E (G_r - m_r) B_G(G)_s`.
  2. Spectral deficit bound `E[Δ(C_G) + Δ(C_H)] ≤ √(8 n λ² q log(N + 1))`.
  3. Trace-product lower bound `E[tr(C_G C_H)] ≥ n / 2` for `λ > 0`, `N ≥ 1`, and
     `q ≤ n / (32 λ² log(N + 1))`.
- **Lemma 4.4 (`lemFourCornerImpossibilityStmt`)**:
  1. Exact four-corner cancellation identity.
  2. Abstract Paley–Zygmund separation `1/1536 ≤ P(|U| > √n)`.
  3. Gaussian-law `1/6144` error lower bound for deterministic `q`-query `RowOracleAlg` and
     depth-`q` finite-seed randomized `FiniteRandMembershipAlg` on `twoBlockMeasure n N`
     under `n ≥ 2`, `N ≥ 1`, `λ > 0`, and `q ≤ n / (32 λ² log(N + 1))`.
- **Scalar Margin, Finite Capping & Conditional Squared-Norm Recovery (`thmVolumeAmplificationAndQueryLBStmt`)**:
  Scalar amplification margin `(4/(3√2))^255 < 1/65536`, Markov query-capping reduction for
  finite-seed total membership trees, and the `Ω(D^{5/2} / (ε log²(D/ε)))` lower bound
  conditional on a supplied high-probability norm-recovery event `Evol` of mass `≥ 1 - 1/12288`
  (constructing `Evol` from a volume estimator via independent median amplification and volume
  concentration remains analytic in `main.tex`).
-/

namespace SuperquadVolLB

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory SuperquadVolLB.SpecDefs SuperquadVolLB.SpecGate

/-! ### Part A: Cameron–Martin Measure-Shift Identity on `singleBlockMeasure n N` -/

/-- 1D Gaussian Cameron–Martin measure shift:
`map (x ↦ x + a) N(0, 1) = withDensity N(0, 1) (y ↦ exp(a y - a² / 2))`. -/
lemma gaussianReal_map_add_eq_withDensity (a : ℝ) :
    (gaussianReal 0 1).map (fun x : ℝ => x + a) =
      (gaussianReal 0 1).withDensity (fun y => ENNReal.ofReal (Real.exp (a * y - a ^ 2 / 2))) := by
  ext s hs
  rw [Measure.map_apply (measurable_add_const a) hs,
    withDensity_apply _ hs, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ ((measurable_add_const a) hs),
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF 0 1)
      (by fun_prop) hs]
  -- Change of variable `y = x + a` in 1D Lebesgue lintegral:
  have hl : ∫⁻ x in (fun x : ℝ => x + a) ⁻¹' s, gaussianPDF 0 1 x ∂volume =
      ∫⁻ y in s, gaussianPDF 0 1 (y - a) ∂volume := by
    rw [← lintegral_indicator ((measurable_add_const a) hs), ← lintegral_indicator hs]
    have hshift := lintegral_add_right_eq_self (μ := volume)
      (f := fun y : ℝ => s.indicator (fun t => gaussianPDF 0 1 (t - a)) y) a
    rw [← hshift]
    refine lintegral_congr fun x => ?_
    by_cases hx : x + a ∈ s <;> simp [Set.indicator, hx]
  rw [hl]
  refine setLIntegral_congr_fun hs fun y _ => ?_
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Coordinatewise shift `Function.update x s (x s + a)` on `stdVecMeasure n`. -/
lemma stdVecMeasure_map_update_add {n : ℕ} (s : Fin n) (a : ℝ) :
    (stdVecMeasure n).map (fun x : Fin n → ℝ => Function.update x s (x s + a)) =
      (stdVecMeasure n).withDensity (fun x => ENNReal.ofReal (Real.exp (a * x s - a ^ 2 / 2))) := by
  -- Both sides are finite measures on `Fin n → ℝ`; check equality on measurable rectangles via `Measure.pi_eq`!
  let μ := stdVecMeasure n
  let w : Fin n → ℝ → ENNReal := fun k t =>
    if k = s then ENNReal.ofReal (Real.exp (a * t - a ^ 2 / 2)) else 1
  have hpi_rhs : μ.withDensity (fun x => ENNReal.ofReal (Real.exp (a * x s - a ^ 2 / 2))) =
      Measure.pi (fun k : Fin n => (gaussianReal 0 1).withDensity (w k)) := by
    have : ∀ k : Fin n, SigmaFinite ((gaussianReal 0 1).withDensity (w k)) := by
      intro k
      by_cases hks : k = s
      · subst hks
        have hEq : (gaussianReal 0 1).withDensity (w k) =
            (gaussianReal 0 1).map (fun x : ℝ => x + a) := by
          simp only [w, ↓reduceIte]; exact (gaussianReal_map_add_eq_withDensity a).symm
        rw [hEq]; infer_instance
      · simp only [w, hks, ↓reduceIte]
        rw [show (fun _ : ℝ => (1 : ENNReal)) = 1 from rfl, withDensity_one]; infer_instance
    symm
    refine Measure.pi_eq fun t ht => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi ht)]
    have hprod_w : ∀ x : Fin n → ℝ,
        ENNReal.ofReal (Real.exp (a * x s - a ^ 2 / 2)) = ∏ k : Fin n, w k (x k) := by
      intro x
      rw [Finset.prod_eq_single s]
      · simp [w]
      · intro k _ hks; simp [w, hks]
      · intro h; exact absurd (Finset.mem_univ s) h
    have hfac : ∫⁻ x in Set.univ.pi t, ENNReal.ofReal (Real.exp (a * x s - a ^ 2 / 2)) ∂μ =
        ∏ k : Fin n, ∫⁻ y in t k, w k y ∂(gaussianReal 0 1) := by
      simp_rw [hprod_w]
      rw [← lintegral_indicator (MeasurableSet.univ_pi ht)]
      have hind : ∀ x : Fin n → ℝ,
          Set.indicator (Set.univ.pi t) (fun x => ∏ k : Fin n, w k (x k)) x =
            ∏ k : Fin n, Set.indicator (t k) (w k) (x k) := by
        intro x
        by_cases hx : x ∈ Set.univ.pi t
        · rw [Set.indicator_of_mem hx]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [Set.indicator_of_mem (hx k (Set.mem_univ k))]
        · rw [Set.indicator_of_notMem hx]
          simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
          rcases hx with ⟨k0, hk0⟩
          exact (Finset.prod_eq_zero (Finset.mem_univ k0) (Set.indicator_of_notMem hk0 _)).symm
      simp_rw [hind]
      -- Use `lintegral_fintype_prod_eq_prod`? Prove cleanly via `Measure.pi` recursion or `ENNReal` Fubini!
      -- Wait: `Measure.pi_pi` works on `Measure.pi (fun k => (gaussianReal 0 1).withDensity (w k))`!
      -- Actually prove `∫⁻ x, ∏ k, g k (x k) ∂(Measure.pi ν) = ∏ k, ∫⁻ y, g k y ∂(ν k)` by `ofReal`/induction on `n`!
      have hlint_prod : ∀ {m : ℕ} (ν : Fin m → Measure ℝ) [∀ k, SigmaFinite (ν k)]
          (g : Fin m → ℝ → ENNReal), (∀ k, Measurable (g k)) →
          ∫⁻ x : Fin m → ℝ, ∏ k : Fin m, g k (x k) ∂(Measure.pi ν) =
            ∏ k : Fin m, ∫⁻ y, g k y ∂(ν k) := by
        intro m
        induction m with
        | zero =>
          intro ν _ g _
          have h1 : (Measure.pi ν) Set.univ = 1 := by
            have hu : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => (Set.univ : Set ℝ)) := by
              ext x; simp
            rw [hu, Measure.pi_pi]; simp
          simp [h1]
        | succ m ih =>
          intro ν _ g hg
          have hmp := (measurePreserving_piFinSuccAbove ν 0).symm
          rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurableEmbedding]
          have hrew : ∀ p : ℝ × (Fin m → ℝ),
              (∏ k : Fin (m + 1), g k ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm p k)) =
                g 0 p.1 * ∏ k : Fin m, g k.succ (p.2 k) := by
            intro p
            rw [Fin.prod_univ_succ]
            simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
          simp_rw [hrew]
          have hmprod : Measurable (fun p : ℝ × (Fin m → ℝ) =>
              g 0 p.1 * ∏ k : Fin m, g k.succ (p.2 k)) :=
            (hg 0 |>.comp measurable_fst).mul
              (Finset.measurable_prod _ fun k _ => (hg k.succ).comp ((measurable_pi_apply k).comp measurable_snd))
          rw [lintegral_prod _ hmprod.aemeasurable]
          have hm_inner : Measurable (fun y : Fin m → ℝ => ∏ k : Fin m, g k.succ (y k)) :=
            Finset.measurable_prod Finset.univ fun (k : Fin m) _ => (hg k.succ).comp (measurable_pi_apply k)
          simp_rw [lintegral_const_mul _ hm_inner]
          simp only [Fin.succAbove_zero]
          rw [lintegral_mul_const _ (hg 0), ih (fun k => ν k.succ) (fun k => g k.succ) (fun k => hg k.succ),
            Fin.prod_univ_succ]
      unfold μ stdVecMeasure
      rw [hlint_prod _ _ fun k => by
        dsimp only [w]; split_ifs
        · exact (by fun_prop : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (a * y - a ^ 2 / 2))).indicator (ht k)
        · exact measurable_const.indicator (ht k)]
      refine Finset.prod_congr rfl fun k _ => lintegral_indicator (ht k) _
    rw [hfac]
    refine Finset.prod_congr rfl fun k _ => (withDensity_apply (w k) (ht k)).symm
  rw [hpi_rhs]
  have : ∀ k : Fin n, SigmaFinite ((gaussianReal 0 1).withDensity (w k)) := by
    intro k
    by_cases hks : k = s
    · subst hks
      have hEq : (gaussianReal 0 1).withDensity (w k) =
          (gaussianReal 0 1).map (fun x : ℝ => x + a) := by
        simp only [w, ↓reduceIte]; exact (gaussianReal_map_add_eq_withDensity a).symm
      rw [hEq]; infer_instance
    · simp only [w, hks, ↓reduceIte]
      rw [show (fun _ : ℝ => (1 : ENNReal)) = 1 from rfl, withDensity_one]; infer_instance
  symm
  refine Measure.pi_eq fun t ht => ?_
  have hupd_meas : Measurable (fun x : Fin n → ℝ => Function.update x s (x s + a)) := by
    refine measurable_pi_iff.mpr fun k => ?_
    by_cases hks : k = s
    · subst hks
      simp only [Function.update_self]
      exact (measurable_pi_apply k).add measurable_const
    · simp only [Function.update_of_ne hks]
      exact measurable_pi_apply k
  rw [Measure.map_apply hupd_meas (MeasurableSet.univ_pi ht)]
  have hpre : (fun x : Fin n → ℝ => Function.update x s (x s + a)) ⁻¹' Set.univ.pi t =
      Set.univ.pi (fun k : Fin n => if k = s then (fun y : ℝ => y + a) ⁻¹' t s else t k) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hx k
      by_cases hks : k = s
      · subst hks; simpa using hx k
      · simpa [hks] using hx k
    · intro hx k
      by_cases hks : k = s
      · subst hks; simpa using hx k
      · simpa [hks] using hx k
  rw [hpre]
  unfold stdVecMeasure
  rw [Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hks : k = s
  · subst hks
    simp only [w, ↓reduceIte]
    rw [← gaussianReal_map_add_eq_withDensity a, Measure.map_apply (measurable_add_const a) (ht k)]
  · simp only [w, hks, ↓reduceIte]
    rw [show (fun _ : ℝ => (1 : ENNReal)) = 1 from rfl, withDensity_one]

/-- Exact Cameron–Martin shift on `singleBlockMeasure n N` leaving EVERY shifted row
`X_i = Z_i + λ G` strictly invariant! -/
lemma singleBlockMeasure_cameron_martin {n N : ℕ} (lam : ℝ) (s : Fin n) (t : ℝ) :
    let T : BlockState n N → BlockState n N := fun bs =>
      (Function.update bs.1 s (bs.1 s + t),
       fun i => Function.update (bs.2 i) s (bs.2 i s - lam * t))
    let w : BlockState n N → ENNReal := fun bs =>
      ENNReal.ofReal (Real.exp (t * (bs.1 s - scaledRowSum lam bs.2 s) -
        (t ^ 2 / 2) * (1 + (N : ℝ) * lam ^ 2)))
    (singleBlockMeasure n N).map T = (singleBlockMeasure n N).withDensity w := by
  intro T w
  let fG : (Fin n → ℝ) → (Fin n → ℝ) := fun G => Function.update G s (G s + t)
  let fZ1 : (Fin n → ℝ) → (Fin n → ℝ) := fun z => Function.update z s (z s + (-lam * t))
  let fZ : (Fin N → Fin n → ℝ) → (Fin N → Fin n → ℝ) := fun Z i => fZ1 (Z i)
  have hfG_m : Measurable fG := by
    refine measurable_pi_iff.mpr fun k => ?_
    by_cases h : k = s
    · subst h; simp only [fG, Function.update_self]; exact (measurable_pi_apply k).add measurable_const
    · simp only [fG, Function.update_of_ne h]; exact measurable_pi_apply k
  have hfZ1_m : Measurable fZ1 := by
    refine measurable_pi_iff.mpr fun k => ?_
    by_cases h : k = s
    · subst h; simp only [fZ1, Function.update_self]; exact (measurable_pi_apply k).add measurable_const
    · simp only [fZ1, Function.update_of_ne h]; exact measurable_pi_apply k
  have hfZ_m : Measurable fZ := measurable_pi_iff.mpr fun i => hfZ1_m.comp (measurable_pi_apply i)
  have hT_eq : T = Prod.map fG fZ := by
    funext ⟨G, Z⟩
    ext k
    · rfl
    · simp only [T, Prod.map, fZ, fZ1, sub_eq_add_neg, neg_mul]
  -- Step 1: `rowsMeasure` shift!
  have hrows : (rowsMeasure n N).map fZ =
      (rowsMeasure n N).withDensity (fun Z =>
        ENNReal.ofReal (Real.exp ((-lam * t) * (∑ i : Fin N, Z i s) -
          (N : ℝ) * ((-lam * t) ^ 2 / 2)))) := by
    let w1 : (Fin n → ℝ) → ENNReal := fun z =>
      ENNReal.ofReal (Real.exp ((-lam * t) * z s - (-lam * t) ^ 2 / 2))
    have hw1_m : Measurable w1 := by
      dsimp only [w1]
      exact Measurable.ennreal_ofReal (Real.measurable_exp.comp
        ((measurable_const.mul (measurable_pi_apply s)).sub measurable_const))
    have hmap1 : (stdVecMeasure n).map fZ1 = (stdVecMeasure n).withDensity w1 :=
      stdVecMeasure_map_update_add s (-lam * t)
    have : SigmaFinite ((stdVecMeasure n).withDensity w1) := by rw [← hmap1]; infer_instance
    -- Both sides equal `Measure.pi (fun _ : Fin N => (stdVecMeasure n).withDensity w1)`!
    have hlhs : (rowsMeasure n N).map fZ = Measure.pi (fun _ : Fin N => (stdVecMeasure n).withDensity w1) := by
      symm
      refine Measure.pi_eq fun R hR => ?_
      rw [Measure.map_apply hfZ_m (MeasurableSet.univ_pi hR)]
      have hpre : fZ ⁻¹' Set.univ.pi R = Set.univ.pi (fun i => fZ1 ⁻¹' R i) := by
        ext Z; simp [fZ, Set.mem_pi]
      rw [hpre]; unfold rowsMeasure; rw [Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← hmap1, Measure.map_apply hfZ1_m (hR i)]
    have hrhs : (rowsMeasure n N).withDensity (fun Z =>
        ENNReal.ofReal (Real.exp ((-lam * t) * (∑ i : Fin N, Z i s) -
          (N : ℝ) * ((-lam * t) ^ 2 / 2)))) =
        Measure.pi (fun _ : Fin N => (stdVecMeasure n).withDensity w1) := by
      symm
      refine Measure.pi_eq fun R hR => ?_
      rw [withDensity_apply _ (MeasurableSet.univ_pi hR)]
      have hfac : ∀ Z : Fin N → Fin n → ℝ,
          ENNReal.ofReal (Real.exp ((-lam * t) * (∑ i : Fin N, Z i s) -
            (N : ℝ) * ((-lam * t) ^ 2 / 2))) = ∏ i : Fin N, w1 (Z i) := by
        intro Z
        dsimp only [w1]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)),
          ← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [hfac]
      rw [← lintegral_indicator (MeasurableSet.univ_pi hR)]
      have hind : ∀ Z : Fin N → Fin n → ℝ,
          Set.indicator (Set.univ.pi R) (fun Z => ∏ i : Fin N, w1 (Z i)) Z =
            ∏ i : Fin N, Set.indicator (R i) w1 (Z i) := by
        intro Z
        by_cases hZ : Z ∈ Set.univ.pi R
        · rw [Set.indicator_of_mem hZ]
          exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hZ i (Set.mem_univ i)) _).symm
        · rw [Set.indicator_of_notMem hZ]
          simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hZ
          rcases hZ with ⟨i0, hi0⟩
          exact (Finset.prod_eq_zero (Finset.mem_univ i0) (Set.indicator_of_notMem hi0 _)).symm
      simp_rw [hind]
      have hlint_prod : ∀ {M : ℕ} (ν : Fin M → Measure (Fin n → ℝ)) [∀ i, SigmaFinite (ν i)]
          (g : Fin M → (Fin n → ℝ) → ENNReal), (∀ i, Measurable (g i)) →
          ∫⁻ Z : Fin M → Fin n → ℝ, ∏ i : Fin M, g i (Z i) ∂(Measure.pi ν) =
            ∏ i : Fin M, ∫⁻ z, g i z ∂(ν i) := by
        intro M
        induction M with
        | zero =>
          intro ν _ g _
          have h1 : (Measure.pi ν) Set.univ = 1 := by
            have hu : (Set.univ : Set (Fin 0 → Fin n → ℝ)) =
                Set.univ.pi (fun _ => (Set.univ : Set (Fin n → ℝ))) := by
              ext x; simp
            rw [hu, Measure.pi_pi]; simp
          simp [h1]
        | succ M ih =>
          intro ν _ g hg
          have hmp := (measurePreserving_piFinSuccAbove ν 0).symm
          rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurableEmbedding]
          have hrew : ∀ p : (Fin n → ℝ) × (Fin M → Fin n → ℝ),
              (∏ i : Fin (M + 1), g i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => Fin n → ℝ) 0).symm p i)) =
                g 0 p.1 * ∏ i : Fin M, g i.succ (p.2 i) := by
            intro p; rw [Fin.prod_univ_succ]; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
          simp_rw [hrew]
          have hmprod : Measurable (fun p : (Fin n → ℝ) × (Fin M → Fin n → ℝ) =>
              g 0 p.1 * ∏ i : Fin M, g i.succ (p.2 i)) :=
            (hg 0 |>.comp measurable_fst).mul
              (Finset.measurable_prod _ fun i _ => (hg i.succ).comp ((measurable_pi_apply i).comp measurable_snd))
          rw [lintegral_prod _ hmprod.aemeasurable]
          have hm_inner : Measurable (fun Z : Fin M → Fin n → ℝ => ∏ i : Fin M, g i.succ (Z i)) :=
            Finset.measurable_prod Finset.univ fun (i : Fin M) _ => (hg i.succ).comp (measurable_pi_apply i)
          simp_rw [lintegral_const_mul _ hm_inner]
          simp only [Fin.succAbove_zero]
          rw [lintegral_mul_const _ (hg 0), ih (fun i => ν i.succ) (fun i => g i.succ) (fun i => hg i.succ),
            Fin.prod_univ_succ]
      unfold rowsMeasure
      rw [hlint_prod _ _ fun i => hw1_m.indicator (hR i)]
      refine Finset.prod_congr rfl fun i _ => by rw [lintegral_indicator (hR i), withDensity_apply _ (hR i)]
    rw [hlhs, hrhs]
  -- Step 2: Combine `stdVecMeasure n` and `rowsMeasure n N` via `Measure.prod`!
  rw [hT_eq]
  unfold singleBlockMeasure
  rw [← Measure.map_prod_map (stdVecMeasure n) (rowsMeasure n N) hfG_m hfZ_m,
    stdVecMeasure_map_update_add s t, hrows]
  have : SigmaFinite ((stdVecMeasure n).withDensity (fun G => ENNReal.ofReal (Real.exp (t * G s - t ^ 2 / 2)))) := by
    rw [← stdVecMeasure_map_update_add s t]; infer_instance
  have : SigmaFinite ((rowsMeasure n N).withDensity (fun Z =>
      ENNReal.ofReal (Real.exp ((-lam * t) * (∑ i : Fin N, Z i s) - (N : ℝ) * ((-lam * t) ^ 2 / 2))))) := by
    rw [← hrows]; infer_instance
  refine Measure.prod_eq fun A B hA hB => ?_
  rw [withDensity_apply _ (hA.prod hB), withDensity_apply _ hA, withDensity_apply _ hB]
  rw [← lintegral_indicator (hA.prod hB)]
  have hw_fac : ∀ bs : BlockState n N,
      w bs = ENNReal.ofReal (Real.exp (t * bs.1 s - t ^ 2 / 2)) *
        ENNReal.ofReal (Real.exp ((-lam * t) * (∑ i : Fin N, bs.2 i s) - (N : ℝ) * ((-lam * t) ^ 2 / 2))) := by
    intro bs
    dsimp only [w, scaledRowSum]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), ← Real.exp_add]
    congr 2; ring
  have hind : ∀ bs : BlockState n N,
      Set.indicator (A ×ˢ B) w bs =
        Set.indicator A (fun G => ENNReal.ofReal (Real.exp (t * G s - t ^ 2 / 2))) bs.1 *
        Set.indicator B (fun Z => ENNReal.ofReal (Real.exp ((-lam * t) * (∑ i : Fin N, Z i s) -
          (N : ℝ) * ((-lam * t) ^ 2 / 2)))) bs.2 := by
    intro ⟨G, Z⟩
    by_cases hG : G ∈ A <;> by_cases hZ : Z ∈ B <;> simp [Set.indicator, hG, hZ, hw_fac]
  simp_rw [hind]
  have hmA : Measurable (Set.indicator A (fun G : Fin n → ℝ => ENNReal.ofReal (Real.exp (t * G s - t ^ 2 / 2)))) :=
    (Measurable.ennreal_ofReal (Real.measurable_exp.comp
      ((measurable_const.mul (measurable_pi_apply s)).sub measurable_const))).indicator hA
  have hmB : Measurable (Set.indicator B (fun Z : Fin N → Fin n → ℝ =>
      ENNReal.ofReal (Real.exp ((-lam * t) * (∑ i : Fin N, Z i s) - (N : ℝ) * ((-lam * t) ^ 2 / 2))))) :=
    (Measurable.ennreal_ofReal (Real.measurable_exp.comp
      ((measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply s).comp (measurable_pi_apply i))).sub measurable_const))).indicator hB
  have hmAB : Measurable (fun bs : BlockState n N =>
      Set.indicator A (fun G => ENNReal.ofReal (Real.exp (t * G s - t ^ 2 / 2))) bs.1 *
      Set.indicator B (fun Z => ENNReal.ofReal (Real.exp ((-lam * t) * (∑ i : Fin N, Z i s) -
        (N : ℝ) * ((-lam * t) ^ 2 / 2)))) bs.2) :=
    (hmA.comp measurable_fst).mul (hmB.comp measurable_snd)
  rw [lintegral_prod _ hmAB.aemeasurable]
  simp_rw [lintegral_const_mul _ hmB]
  rw [lintegral_mul_const _ hmA, lintegral_indicator hA, lintegral_indicator hB]

/-! ### Part B: Lemma 4.3(1) — Exact Gaussian Regression Identity -/

/-- Exponential-linear integrability on `singleBlockMeasure n N`: any `exp(a * G r + b * G s + c * ∑ Z_i s)`
is integrable! -/
lemma singleBlock_exp_linear_integrable {n N : ℕ} (a b c : ℝ) (r s : Fin n) :
    Integrable (fun bs : BlockState n N =>
      Real.exp (a * bs.1 r + b * bs.1 s + c * ∑ i : Fin N, bs.2 i s))
      (singleBlockMeasure n N) := by
  let vG : Fin n → ℝ := fun k => (if k = r then a else 0) + (if k = s then b else 0)
  let vZ : Fin n → ℝ := fun k => if k = s then c else 0
  have h1 : Integrable (fun G : Fin n → ℝ => Real.exp (dotProduct vG G)) (stdVecMeasure n) :=
    (gauss_vec_mgf vG).1
  have h2 : Integrable (fun Z : Fin N → Fin n → ℝ => ∏ i : Fin N, Real.exp (dotProduct vZ (Z i)))
      (rowsMeasure n N) := by
    unfold rowsMeasure
    exact Integrable.fintype_prod (f := fun _ z => Real.exp (dotProduct vZ z))
      (fun _ => (gauss_vec_mgf vZ).1)
  have hprod := h1.mul_prod h2
  refine hprod.congr (Filter.Eventually.of_forall fun bs => ?_)
  have hdotG : dotProduct vG bs.1 = a * bs.1 r + b * bs.1 s := by
    unfold dotProduct; dsimp only [vG]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hdotZ : ∀ i : Fin N, dotProduct vZ (bs.2 i) = c * bs.2 i s := by
    intro i; unfold dotProduct; dsimp only [vZ]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  dsimp only
  rw [← Real.exp_sum, ← Real.exp_add, hdotG]
  simp_rw [hdotZ, ← Finset.mul_sum]

lemma singleBlock_coord_integrable {n N : ℕ} (r : Fin n) :
    Integrable (fun bs : BlockState n N => bs.1 r) (singleBlockMeasure n N) :=
  (stdVec_coord_integrable r).comp_fst (rowsMeasure n N)

lemma singleBlock_coord_sq_integrable {n N : ℕ} (r : Fin n) :
    Integrable (fun bs : BlockState n N => (bs.1 r) ^ 2) (singleBlockMeasure n N) :=
  (stdVec_coord_sq_integrable r).comp_fst (rowsMeasure n N)

lemma singleBlock_coord_mul_integrable {n N : ℕ} (r s : Fin n) :
    Integrable (fun bs : BlockState n N => bs.1 r * bs.1 s) (singleBlockMeasure n N) :=
  (stdVec_coord_mul_integrable r s).comp_fst (rowsMeasure n N)

lemma singleBlock_rowSum_integrable {n N : ℕ} (lam : ℝ) (s : Fin n) :
    Integrable (fun bs : BlockState n N => scaledRowSum lam bs.2 s) (singleBlockMeasure n N) := by
  unfold scaledRowSum
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  refine (integrable_finsetSum _ fun i _ => ?_).const_mul lam
  have hi : Integrable (fun Z : Fin N → Fin n → ℝ => Z i s) (rowsMeasure n N) := by
    let f : Fin N → (Fin n → ℝ) → ℝ := fun k z => if k = i then z s else 1
    have hEq : (fun Z : Fin N → Fin n → ℝ => Z i s) = fun Z => ∏ k : Fin N, f k (Z k) := by
      funext Z; rw [Finset.prod_eq_single i] <;> simp_all [f]
    rw [hEq]; unfold rowsMeasure
    exact Integrable.fintype_prod fun k => by dsimp only [f]; split_ifs; exact stdVec_coord_integrable s; exact integrable_const 1
  exact hi.comp_snd (stdVecMeasure n)

lemma singleBlock_coord_mul_rowSum_integrable {n N : ℕ} (lam : ℝ) (r s : Fin n) :
    Integrable (fun bs : BlockState n N => bs.1 r * scaledRowSum lam bs.2 s) (singleBlockMeasure n N) := by
  unfold scaledRowSum
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have hZ : Integrable (fun Z : Fin N → Fin n → ℝ => lam * ∑ i : Fin N, Z i s) (rowsMeasure n N) := by
    refine (integrable_finsetSum _ fun i _ => ?_).const_mul lam
    let f : Fin N → (Fin n → ℝ) → ℝ := fun k z => if k = i then z s else 1
    have hEq : (fun Z : Fin N → Fin n → ℝ => Z i s) = fun Z => ∏ k : Fin N, f k (Z k) := by
      funext Z; rw [Finset.prod_eq_single i] <;> simp_all [f]
    rw [hEq]; unfold rowsMeasure
    exact Integrable.fintype_prod fun k => by dsimp only [f]; split_ifs; exact stdVec_coord_integrable s; exact integrable_const 1
  exact (stdVec_coord_integrable r).mul_prod hZ

/-- Core parametric differentiation step for Cameron–Martin shift:
for any measurable `reg`, `E = blockLeafEvent lam reg`, and `r, s : Fin n`,
1. `∫ bs in E, (bs.1 s - scaledRowSum lam bs.2 s) = 0`
2. `∫ bs in E, bs.1 r * (bs.1 s - scaledRowSum lam bs.2 s) = δ_{rs} * (singleBlockMeasure n N E).toReal`! -/
lemma singleBlock_stein_identities {n N : ℕ} (lam : ℝ)
    (reg : Fin N → Set (Fin n → ℝ)) (hreg : ∀ i, MeasurableSet (reg i)) (r s : Fin n) :
    let E := blockLeafEvent lam reg
    let μ := singleBlockMeasure n N
    (∫ bs in E, (bs.1 s - scaledRowSum lam bs.2 s) ∂μ = 0) ∧
    (∫ bs in E, bs.1 r * (bs.1 s - scaledRowSum lam bs.2 s) ∂μ =
      (1 : Matrix (Fin n) (Fin n) ℝ) r s * (μ E).toReal) := by
  intro E μ
  have hEm : MeasurableSet E := blockLeafEvent_measurable lam reg hreg
  let U : BlockState n N → ℝ := fun bs => bs.1 s - scaledRowSum lam bs.2 s
  let θ : ℝ := 1 + (N : ℝ) * lam ^ 2
  have hθ_nn : 0 ≤ θ := by dsimp only [θ]; positivity
  have hUm : Measurable U := by
    dsimp only [U, scaledRowSum]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    exact ((measurable_pi_apply s).comp measurable_fst).sub
      (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply s).comp ((measurable_pi_apply i).comp measurable_snd)))
  -- Helper: `T_t` preserves `E` identically!
  let T : ℝ → BlockState n N → BlockState n N := fun t bs =>
    (Function.update bs.1 s (bs.1 s + t),
     fun i => Function.update (bs.2 i) s (bs.2 i s - lam * t))
  have hT_meas : ∀ t, Measurable (T t) := by
    intro t
    refine Measurable.prodMk ?_ ?_
    · refine measurable_pi_iff.mpr fun k => ?_
      by_cases hk : k = s
      · subst hk; simp only [Function.update_self]
        exact ((measurable_pi_apply k).comp measurable_fst).add measurable_const
      · simp only [Function.update_of_ne hk]
        exact (measurable_pi_apply k).comp measurable_fst
    · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun k => ?_
      have hcoord : Measurable (fun bs : BlockState n N => bs.2 i k) :=
        (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_snd)
      by_cases hk : k = s
      · subst hk; simp only [Function.update_self]
        exact hcoord.sub measurable_const
      · simp only [Function.update_of_ne hk]
        exact hcoord
  have hT_inv : ∀ t bs, shiftedRows lam (T t bs) = shiftedRows lam bs := by
    intro t bs; funext i k
    simp only [shiftedRows, T, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = s
    · subst hk; simp; ring
    · simp [hk]
  have hT_mem : ∀ t bs, T t bs ∈ E ↔ bs ∈ E := by
    intro t bs; simp only [E, blockLeafEvent, Set.mem_ofPred_eq, hT_inv]
  -- Helper: `exp(c * U bs)` is integrable for any `c : ℝ`, and `|x| ≤ exp x + exp (-x)`!
  have hexp_int : ∀ a c : ℝ, Integrable (fun bs : BlockState n N =>
      Real.exp (a * bs.1 r + c * U bs)) μ := by
    intro a c
    have h := singleBlock_exp_linear_integrable (n := n) (N := N) a c (-c * lam) r s
    refine h.congr (Filter.Eventually.of_forall fun bs => ?_)
    apply congrArg Real.exp
    dsimp only [U, scaledRowSum]; simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]; ring
  have habs_le_exp : ∀ x : ℝ, |x| ≤ Real.exp x + Real.exp (-x) := by
    intro x
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]; linarith [Real.add_one_le_exp x, Real.exp_pos (-x)]
    · rw [abs_of_nonpos h]; linarith [Real.add_one_le_exp (-x), Real.exp_pos x]
  -- General parametric identity for `h(bs) = a₀ + a₁ * bs.1 r`:
  have hgen : ∀ a₀ a₁ : ℝ,
      ∫ bs in E, (a₀ + a₁ * bs.1 r) * U bs ∂μ =
        a₁ * (1 : Matrix (Fin n) (Fin n) ℝ) r s * (μ E).toReal := by
    intro a₀ a₁
    let F : ℝ → BlockState n N → ℝ := fun t bs =>
      (a₀ + a₁ * bs.1 r) * Real.exp (t * U bs - (t ^ 2 / 2) * θ)
    let F' : ℝ → BlockState n N → ℝ := fun t bs =>
      (a₀ + a₁ * bs.1 r) * (U bs - t * θ) * Real.exp (t * U bs - (t ^ 2 / 2) * θ)
    -- Step 1: For every `t`, `∫ bs in E, F t bs ∂μ = (∫ bs in E, (a₀ + a₁ * bs.1 r) ∂μ) + t * (a₁ * δ_{rs} * P(E))`!
    have hEq_t : ∀ t : ℝ,
        ∫ bs in E, F t bs ∂μ =
          (∫ bs in E, (a₀ + a₁ * bs.1 r) ∂μ) +
            t * (a₁ * (1 : Matrix (Fin n) (Fin n) ℝ) r s * (μ E).toReal) := by
      intro t
      have hcm := singleBlockMeasure_cameron_martin (n := n) (N := N) lam s t
      let h : BlockState n N → ℝ := Set.indicator E (fun bs => a₀ + a₁ * bs.1 r)
      have hhm : StronglyMeasurable h :=
        (measurable_const.add (measurable_const.mul ((measurable_pi_apply r).comp measurable_fst))).stronglyMeasurable.indicator hEm
      have hmap_int : ∫ bs, h (T t bs) ∂μ = ∫ bs, h bs ∂(μ.map (T t)) :=
        (integral_map (hT_meas t).aemeasurable hhm.aestronglyMeasurable).symm
      have hdens_int : ∫ bs, h bs ∂(μ.map (T t)) = ∫ bs in E, F t bs ∂μ := by
        have hcm' : (singleBlockMeasure n N).map (T t) =
            (singleBlockMeasure n N).withDensity (fun bs =>
              ENNReal.ofReal (Real.exp (t * U bs - (t ^ 2 / 2) * θ))) := hcm
        have hw_m : Measurable (fun bs : BlockState n N =>
            ENNReal.ofReal (Real.exp (t * U bs - (t ^ 2 / 2) * θ))) :=
          Measurable.ennreal_ofReal (Real.measurable_exp.comp
            ((measurable_const.mul hUm).sub measurable_const))
        change ∫ bs, h bs ∂((singleBlockMeasure n N).map (T t)) = ∫ bs in E, F t bs ∂μ
        rw [hcm', integral_withDensity_eq_integral_toReal_smul hw_m
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        rw [← integral_indicator hEm]
        refine integral_congr_ae (Filter.Eventually.of_forall fun bs => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _)), smul_eq_mul]
        dsimp only [h, F, U, θ]
        by_cases hbs : bs ∈ E <;> simp [Set.indicator, hbs, mul_comm]
      rw [← hdens_int, ← hmap_int]
      have hleft : ∀ bs : BlockState n N,
          h (T t bs) = Set.indicator E (fun bs => a₀ + a₁ * bs.1 r) bs +
            Set.indicator E (fun _ => t * (a₁ * (1 : Matrix (Fin n) (Fin n) ℝ) r s)) bs := by
        intro bs
        dsimp only [h]
        by_cases hbs : bs ∈ E
        · have hbs' : T t bs ∈ E := (hT_mem t bs).mpr hbs
          simp only [Set.indicator_of_mem hbs, Set.indicator_of_mem hbs', T]
          by_cases hrs : r = s
          · subst hrs; simp [Matrix.one_apply_eq]; ring
          · simp [Matrix.one_apply_ne hrs, hrs]
        · have hbs' : T t bs ∉ E := mt (hT_mem t bs).mp hbs
          simp only [Set.indicator_of_notMem hbs, Set.indicator_of_notMem hbs', add_zero]
      simp_rw [hleft]
      have hi1 : Integrable (Set.indicator E (fun bs : BlockState n N => a₀ + a₁ * bs.1 r)) μ :=
        ((integrable_const a₀).add ((singleBlock_coord_integrable r).const_mul a₁)).indicator hEm
      have hi2 : Integrable (Set.indicator E (fun _ : BlockState n N =>
          t * (a₁ * (1 : Matrix (Fin n) (Fin n) ℝ) r s))) μ :=
        (integrable_const _).indicator hEm
      rw [integral_add hi1 hi2, integral_indicator hEm, integral_indicator hEm,
        setIntegral_const, smul_eq_mul, Measure.real]
      ring
    -- Step 2: Differentiate `t ↦ ∫ bs in E, F t bs ∂μ` at `t = 0` using `hasDerivAt_integral_of_dominated_loc_of_deriv_le`!
    let bound : BlockState n N → ℝ := fun bs =>
      (|a₀| + |a₁| * (Real.exp (bs.1 r) + Real.exp (-bs.1 r))) *
        ((Real.exp (U bs) + Real.exp (-U bs)) + θ) *
        (Real.exp (U bs) + Real.exp (-U bs))
    have hbound_int : Integrable bound (μ.restrict E) := by
      have h1 : Integrable (fun bs : BlockState n N =>
          |a₀| * (Real.exp (2 * U bs) + 2 + Real.exp (-2 * U bs) +
            θ * (Real.exp (U bs) + Real.exp (-U bs))) +
          |a₁| * (Real.exp (bs.1 r + 2 * U bs) + Real.exp (-bs.1 r + 2 * U bs) +
            2 * Real.exp (bs.1 r) + 2 * Real.exp (-bs.1 r) +
            Real.exp (bs.1 r + (-2) * U bs) + Real.exp (-bs.1 r + (-2) * U bs) +
            θ * (Real.exp (bs.1 r + U bs) + Real.exp (-bs.1 r + U bs) +
              Real.exp (bs.1 r + (-1) * U bs) + Real.exp (-bs.1 r + (-1) * U bs)))) μ := by
        have e02 := hexp_int 0 2
        have e0m2 := hexp_int 0 (-2)
        have e01 := hexp_int 0 1
        have e0m1 := hexp_int 0 (-1)
        have e12 := hexp_int 1 2
        have em12 := hexp_int (-1) 2
        have e10 := hexp_int 1 0
        have em10 := hexp_int (-1) 0
        have e1m2 := hexp_int 1 (-2)
        have em1m2 := hexp_int (-1) (-2)
        have e11 := hexp_int 1 1
        have em11 := hexp_int (-1) 1
        have e1m1 := hexp_int 1 (-1)
        have em1m1 := hexp_int (-1) (-1)
        simp only [zero_mul, zero_add, one_mul, neg_one_mul, add_zero] at e02 e0m2 e01 e0m1 e12 em12 e10 em10 e1m2 em1m2 e11 em11 e1m1 em1m1
        have hA : Integrable (fun bs : BlockState n N =>
            Real.exp (2 * U bs) + 2 + Real.exp (-2 * U bs) +
              θ * (Real.exp (U bs) + Real.exp (-U bs))) μ :=
          (((e02.add (integrable_const 2)).add e0m2).add ((e01.add e0m1).const_mul θ))
        have hB : Integrable (fun bs : BlockState n N =>
            Real.exp (bs.1 r + 2 * U bs) + Real.exp (-bs.1 r + 2 * U bs) +
              2 * Real.exp (bs.1 r) + 2 * Real.exp (-bs.1 r) +
              Real.exp (bs.1 r + (-2) * U bs) + Real.exp (-bs.1 r + (-2) * U bs) +
              θ * (Real.exp (bs.1 r + U bs) + Real.exp (-bs.1 r + U bs) +
                Real.exp (bs.1 r + (-1) * U bs) + Real.exp (-bs.1 r + (-1) * U bs))) μ := by
          have b1 := (e12.add em12).add ((e10.const_mul 2).add (em10.const_mul 2))
          have b2 := (e1m2.add em1m2).add ((((e11.add em11).add e1m1).add em1m1).const_mul θ)
          exact (b1.add b2).congr (Filter.Eventually.of_forall fun _ => by simp only [Pi.add_apply]; ring)
        exact (hA.const_mul |a₀|).add (hB.const_mul |a₁|)
      refine h1.integrableOn.congr (Filter.Eventually.of_forall fun bs => ?_)
      dsimp only [bound]
      have hsq : (Real.exp (U bs) + Real.exp (-U bs)) ^ 2 =
          Real.exp (2 * U bs) + 2 + Real.exp (-2 * U bs) := by
        rw [add_sq, sq, sq, ← Real.exp_add, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        simp only [add_neg_cancel, Real.exp_zero, mul_one]
        congr 2 <;> ring
      calc |a₀| * (Real.exp (2 * U bs) + 2 + Real.exp (-2 * U bs) + θ * (Real.exp (U bs) + Real.exp (-U bs))) +
            |a₁| * (Real.exp (bs.1 r + 2 * U bs) + Real.exp (-bs.1 r + 2 * U bs) +
              2 * Real.exp (bs.1 r) + 2 * Real.exp (-bs.1 r) +
              Real.exp (bs.1 r + (-2) * U bs) + Real.exp (-bs.1 r + (-2) * U bs) +
              θ * (Real.exp (bs.1 r + U bs) + Real.exp (-bs.1 r + U bs) +
                Real.exp (bs.1 r + (-1) * U bs) + Real.exp (-bs.1 r + (-1) * U bs)))
          = |a₀| * ((Real.exp (U bs) + Real.exp (-U bs)) ^ 2 + θ * (Real.exp (U bs) + Real.exp (-U bs))) +
            |a₁| * ((Real.exp (bs.1 r) + Real.exp (-bs.1 r)) *
              ((Real.exp (U bs) + Real.exp (-U bs)) ^ 2 + θ * (Real.exp (U bs) + Real.exp (-U bs)))) := by
            rw [hsq]
            simp only [Real.exp_add]
            have hneg2 : Real.exp ((-2) * U bs) = Real.exp (-2 * U bs) := by congr 1
            have hneg1 : Real.exp ((-1) * U bs) = Real.exp (-U bs) := by congr 1; ring
            rw [hneg2, hneg1]; ring
        _ = (|a₀| + |a₁| * (Real.exp (bs.1 r) + Real.exp (-bs.1 r))) *
              ((Real.exp (U bs) + Real.exp (-U bs)) + θ) *
              (Real.exp (U bs) + Real.exp (-U bs)) := by ring
    have hF_meas : ∀ t, AEStronglyMeasurable (F t) (μ.restrict E) := by
      intro t
      have hm : Measurable (F t) :=
        (measurable_const.add (measurable_const.mul ((measurable_pi_apply r).comp measurable_fst))).mul
          (Real.measurable_exp.comp ((measurable_const.mul hUm).sub measurable_const))
      exact hm.aestronglyMeasurable
    have hF0_int : Integrable (F 0) (μ.restrict E) := by
      have h0 : F 0 = fun bs => a₀ + a₁ * bs.1 r := by funext bs; simp [F]
      rw [h0]
      exact ((integrable_const a₀).add ((singleBlock_coord_integrable r).const_mul a₁)).integrableOn
    have hF'_meas : AEStronglyMeasurable (F' 0) (μ.restrict E) := by
      have hm : Measurable (F' 0) :=
        ((measurable_const.add (measurable_const.mul ((measurable_pi_apply r).comp measurable_fst))).mul
          (hUm.sub measurable_const)).mul
          (Real.measurable_exp.comp ((measurable_const.mul hUm).sub measurable_const))
      exact hm.aestronglyMeasurable
    have h_bound : ∀ᵐ bs ∂(μ.restrict E), ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t bs‖ ≤ bound bs := by
      refine Filter.Eventually.of_forall fun bs t ht => ?_
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      rw [Real.norm_eq_abs]
      dsimp only [F', bound]
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |a₀ + a₁ * bs.1 r| ≤ |a₀| + |a₁| * (Real.exp (bs.1 r) + Real.exp (-bs.1 r)) := by
        calc |a₀ + a₁ * bs.1 r| ≤ |a₀| + |a₁ * bs.1 r| := abs_add_le _ _
          _ = |a₀| + |a₁| * |bs.1 r| := by rw [abs_mul]
          _ ≤ |a₀| + |a₁| * (Real.exp (bs.1 r) + Real.exp (-bs.1 r)) :=
              add_le_add_right (mul_le_mul_of_nonneg_left (habs_le_exp (bs.1 r)) (abs_nonneg _)) _
      have h2 : |U bs - t * θ| ≤ (Real.exp (U bs) + Real.exp (-U bs)) + θ := by
        calc |U bs - t * θ| ≤ |U bs| + |t * θ| := abs_sub _ _
          _ = |U bs| + |t| * θ := by rw [abs_mul, abs_of_nonneg hθ_nn]
          _ ≤ (Real.exp (U bs) + Real.exp (-U bs)) + 1 * θ :=
              add_le_add (habs_le_exp (U bs)) (mul_le_mul_of_nonneg_right (le_of_lt ht) hθ_nn)
          _ = (Real.exp (U bs) + Real.exp (-U bs)) + θ := by rw [one_mul]
      have h3 : Real.exp (t * U bs - (t ^ 2 / 2) * θ) ≤ Real.exp (U bs) + Real.exp (-U bs) := by
        have hsub : t * U bs - (t ^ 2 / 2) * θ ≤ |U bs| := by
          have htU : t * U bs ≤ |U bs| := by
            calc t * U bs ≤ |t * U bs| := le_abs_self _
              _ = |t| * |U bs| := abs_mul _ _
              _ ≤ 1 * |U bs| := mul_le_mul_of_nonneg_right (le_of_lt ht) (abs_nonneg _)
              _ = |U bs| := one_mul _
          have hnn : 0 ≤ (t ^ 2 / 2) * θ := by positivity
          linarith
        calc Real.exp (t * U bs - (t ^ 2 / 2) * θ)
            ≤ Real.exp |U bs| := Real.exp_le_exp.mpr hsub
          _ ≤ Real.exp (U bs) + Real.exp (-U bs) := by
              rcases le_total 0 (U bs) with h | h
              · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-U bs)]
              · rw [abs_of_nonpos h]; linarith [Real.exp_pos (U bs)]
      have h12 : |a₀ + a₁ * bs.1 r| * |U bs - t * θ| ≤
          (|a₀| + |a₁| * (Real.exp (bs.1 r) + Real.exp (-bs.1 r))) *
            ((Real.exp (U bs) + Real.exp (-U bs)) + θ) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      exact mul_le_mul h12 h3 (le_of_lt (Real.exp_pos _)) (by positivity)
    have h_diff : ∀ᵐ bs ∂(μ.restrict E), ∀ t ∈ Metric.ball (0 : ℝ) 1,
        HasDerivAt (fun x => F x bs) (F' t bs) t := by
      refine Filter.Eventually.of_forall fun bs t _ => ?_
      have hinner : HasDerivAt (fun x : ℝ => x * U bs - (x ^ 2 / 2) * θ) (U bs - t * θ) t := by
        have h1 : HasDerivAt (fun x : ℝ => x * U bs) (U bs) t := by
          simpa using (hasDerivAt_id t).mul_const (U bs)
        have h2 : HasDerivAt (fun x : ℝ => (x ^ 2 / 2) * θ) (t * θ) t := by
          convert (((hasDerivAt_pow 2 t).div_const 2).mul_const θ) using 1; ring
        exact h1.sub h2
      have hexp := (Real.hasDerivAt_exp _).comp t hinner
      have hmul := hexp.const_mul (a₀ + a₁ * bs.1 r)
      have hfun : (fun y => (a₀ + a₁ * bs.1 r) * (Real.exp ∘ fun x => x * U bs - (x ^ 2 / 2) * θ) y) =
          fun x => F x bs := rfl
      have hval : (a₀ + a₁ * bs.1 r) * (Real.exp (t * U bs - (t ^ 2 / 2) * θ) * (U bs - t * θ)) =
          F' t bs := by dsimp only [F']; ring
      rw [hfun, hval] at hmul
      exact hmul
    have hderiv_rhs := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (Filter.Eventually.of_forall hF_meas) hF0_int hF'_meas h_bound hbound_int h_diff).2
    have hderiv_lhs : HasDerivAt (fun t : ℝ => ∫ bs in E, F t bs ∂μ)
        (a₁ * (1 : Matrix (Fin n) (Fin n) ℝ) r s * (μ E).toReal) 0 := by
      simp_rw [hEq_t]
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const
        (a₁ * (1 : Matrix (Fin n) (Fin n) ℝ) r s * (μ E).toReal)).const_add
        (∫ bs in E, (a₀ + a₁ * bs.1 r) ∂μ)
      rw [one_mul] at h1
      exact h1
    have heq_d := hderiv_rhs.unique hderiv_lhs
    have hF'0 : (fun bs : BlockState n N => F' 0 bs) = fun bs => (a₀ + a₁ * bs.1 r) * U bs := by
      funext bs; simp [F']
    rw [hF'0] at heq_d
    exact heq_d
  constructor
  · have h := hgen 1 0
    simpa [U] using h
  · have h := hgen 0 1
    simpa [U] using h

/-- Single-row rectangle integral `∫ Z in Set.univ.pi R, Z i s = P(rect) * vecCondMean (R i) s`. -/
lemma rowsMeasure_rect_integral_single {n M : ℕ} (R : Fin M → Set (Fin n → ℝ))
    (i : Fin M) (s : Fin n) :
    ∫ Z in Set.univ.pi R, Z i s ∂(rowsMeasure n M) =
      (rowsMeasure n M (Set.univ.pi R)).toReal * vecCondMean (R i) s := by
  let f : Fin M → (Fin n → ℝ) → ℝ := fun k z => if k = i then z s else 1
  have hEq : (fun Z : Fin M → Fin n → ℝ => Z i s) = fun Z => ∏ k : Fin M, f k (Z k) := by
    funext Z; rw [Finset.prod_eq_single i] <;> simp_all [f]
  rw [hEq]; unfold rowsMeasure
  rw [Measure.restrict_pi_pi (fun _ => stdVecMeasure n) R,
    integral_fintype_prod_eq_prod (E := fun _ : Fin M => Fin n → ℝ) (f := f)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hrest : ∏ k ∈ Finset.univ.erase i, ∫ z in R k, f k z ∂(stdVecMeasure n) =
      ∏ k ∈ Finset.univ.erase i, (stdVecMeasure n (R k)).toReal := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simp [f, hki, Measure.real]
  rw [hrest, Measure.pi_pi, ENNReal.toReal_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hfi : ∫ z in R i, f i z ∂(stdVecMeasure n) = ∫ z in R i, z s ∂(stdVecMeasure n) := by simp [f]
  rw [hfi]; unfold vecCondMean
  by_cases hpi : (stdVecMeasure n (R i)).toReal = 0
  · have hμi : stdVecMeasure n (R i) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hpi |>.resolve_right (measure_ne_top _ _)
    rw [hpi, zero_mul, zero_mul, Measure.restrict_eq_zero.mpr hμi]; simp
  · field_simp [hpi]

/-- Conditional expectation projection of `scaledRowSum` onto `blockCondRowSumMean` inside `E`
for the affine coordinate test function `bs.1 r - c`:
`∫ bs in E, (bs.1 r - c) * scaledRowSum lam bs.2 s = ∫ bs in E, (bs.1 r - c) * blockCondRowSumMean lam reg bs.1 s`. -/
lemma singleBlock_rowSum_cond_proj {n N : ℕ} (lam : ℝ)
    (reg : Fin N → Set (Fin n → ℝ)) (hreg : ∀ i, MeasurableSet (reg i))
    (r s : Fin n) (c : ℝ) :
    let E := blockLeafEvent lam reg
    ∫ bs in E, (bs.1 r - c) * scaledRowSum lam bs.2 s ∂(singleBlockMeasure n N) =
      ∫ bs in E, (bs.1 r - c) * blockCondRowSumMean lam reg bs.1 s ∂(singleBlockMeasure n N) := by
  intro E
  have hEm : MeasurableSet E := blockLeafEvent_measurable lam reg hreg
  have hint_lhs : Integrable (Set.indicator E (fun bs : BlockState n N =>
      (bs.1 r - c) * scaledRowSum lam bs.2 s)) (singleBlockMeasure n N) := by
    have h1 : Integrable (fun bs : BlockState n N => bs.1 r * scaledRowSum lam bs.2 s)
        (singleBlockMeasure n N) := singleBlock_coord_mul_rowSum_integrable lam r s
    have h2 : Integrable (fun bs : BlockState n N => c * scaledRowSum lam bs.2 s)
        (singleBlockMeasure n N) := (singleBlock_rowSum_integrable lam s).const_mul c
    exact ((h1.sub h2).congr (Filter.Eventually.of_forall fun _ => by simp only [Pi.sub_apply]; ring)).indicator hEm
  -- First prove integrability of RHS via Cauchy–Schwarz (`|G r - c| * |B_G s| ≤ (G r - c)² + ‖B_G‖²`)!
  have hmeas_B : Measurable (fun G : Fin n → ℝ => blockCondRowSumMean lam reg G s) :=
    blockCondRowSumMean_measurable lam reg hreg s
  have hint_Bsq : Integrable (fun bs : BlockState n N => sqNorm (blockCondRowSumMean lam reg bs.1))
      ((singleBlockMeasure n N).restrict E) := by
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
  have hint_Gsq : Integrable (fun bs : BlockState n N => (bs.1 r - c) ^ 2)
      ((singleBlockMeasure n N).restrict E) := by
    have h1 : Integrable (fun bs : BlockState n N => (bs.1 r) ^ 2 - 2 * c * bs.1 r + c ^ 2)
        (singleBlockMeasure n N) :=
      ((singleBlock_coord_sq_integrable r).sub ((singleBlock_coord_integrable r).const_mul (2 * c))).add
        (integrable_const (c ^ 2))
    exact (h1.congr (Filter.Eventually.of_forall fun _ => by dsimp only; ring)).integrableOn
  have hint_rhs_on : Integrable (fun bs : BlockState n N =>
      (bs.1 r - c) * blockCondRowSumMean lam reg bs.1 s) ((singleBlockMeasure n N).restrict E) := by
    refine (hint_Gsq.add hint_Bsq).mono'
      ((((measurable_pi_apply r).comp measurable_fst).sub measurable_const).mul
        (hmeas_B.comp measurable_fst)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun bs => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have hBs : (blockCondRowSumMean lam reg bs.1 s) ^ 2 ≤ sqNorm (blockCondRowSumMean lam reg bs.1) :=
      Finset.single_le_sum (f := fun k => (blockCondRowSumMean lam reg bs.1 k) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ s)
    have h1 : |((bs.1 r - c) * blockCondRowSumMean lam reg bs.1 s)| ≤
        (bs.1 r - c) ^ 2 + (blockCondRowSumMean lam reg bs.1 s) ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|bs.1 r - c| - |blockCondRowSumMean lam reg bs.1 s|),
        sq_abs (bs.1 r - c), sq_abs (blockCondRowSumMean lam reg bs.1 s)]
    linarith
  have hint_rhs : Integrable (Set.indicator E (fun bs : BlockState n N =>
      (bs.1 r - c) * blockCondRowSumMean lam reg bs.1 s)) (singleBlockMeasure n N) :=
    (integrable_indicator_iff hEm).mpr hint_rhs_on
  rw [← integral_indicator hEm, ← integral_indicator hEm]
  unfold singleBlockMeasure at *
  rw [integral_prod _ hint_lhs, integral_prod _ hint_rhs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun G => ?_)
  have hslice : Prod.mk G ⁻¹' E = Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i := by
    ext Z; simp [E, blockLeafEvent, shiftedRows, Set.mem_pi]
  have hmPi : MeasurableSet (Set.univ.pi fun i : Fin N => (fun z : Fin n → ℝ => z + lam • G) ⁻¹' reg i) :=
    MeasurableSet.univ_pi fun i => (measurable_id.add_const (lam • G)) (hreg i)
  have hl1 : (fun Z => Set.indicator E (fun bs : BlockState n N =>
      (bs.1 r - c) * scaledRowSum lam bs.2 s) (G, Z)) =
      Set.indicator (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i)
        (fun Z => (G r - c) * scaledRowSum lam Z s) := by
    funext Z; rw [← hslice]; by_cases h : (G, Z) ∈ E <;> simp [Set.indicator, h]
  have hr1 : (fun Z => Set.indicator E (fun bs : BlockState n N =>
      (bs.1 r - c) * blockCondRowSumMean lam reg bs.1 s) (G, Z)) =
      Set.indicator (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i)
        (fun _ => (G r - c) * blockCondRowSumMean lam reg G s) := by
    funext Z; rw [← hslice]; by_cases h : (G, Z) ∈ E <;> simp [Set.indicator, h]
  change ∫ Z, Set.indicator E (fun bs : BlockState n N => (bs.1 r - c) * scaledRowSum lam bs.2 s) (G, Z) ∂(rowsMeasure n N) =
      ∫ Z, Set.indicator E (fun bs : BlockState n N => (bs.1 r - c) * blockCondRowSumMean lam reg bs.1 s) (G, Z) ∂(rowsMeasure n N)
  rw [hl1, hr1, integral_indicator hmPi, integral_indicator hmPi, setIntegral_const, smul_eq_mul,
    Measure.real, integral_const_mul]
  unfold scaledRowSum blockCondRowSumMean
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => by
    let f : Fin N → (Fin n → ℝ) → ℝ := fun k z => if k = i then z s else 1
    have hEq : (fun Z : Fin N → Fin n → ℝ => Z i s) = fun Z => ∏ k : Fin N, f k (Z k) := by
      funext Z; rw [Finset.prod_eq_single i] <;> simp_all [f]
    rw [hEq]; unfold rowsMeasure
    exact (Integrable.fintype_prod fun k => by
      dsimp only [f]; split_ifs; exact stdVec_coord_integrable s; exact integrable_const 1).integrableOn]
  simp_rw [rowsMeasure_rect_integral_single]
  rw [← Finset.mul_sum]
  ring

/-- Helper: `blockCondCov E` is always symmetric positive semidefinite! -/
lemma blockCondCov_posSemidef {n N : ℕ} (E : Set (BlockState n N)) (hEm : MeasurableSet E) :
    (blockCondCov E).PosSemidef := by
  let μ := singleBlockMeasure n N
  let p := (μ E).toReal
  let m := blockCondMean E
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext r s
    change blockCondCov E s r = blockCondCov E r s
    unfold blockCondCov
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun bs => mul_comm (bs.1 s - _) (bs.1 r - _))
  · simp only [star_trivial, dotProduct, Matrix.mulVec, blockCondCov, Finset.mul_sum]
    have hterm : ∀ r s : Fin n,
        IntegrableOn (fun bs : BlockState n N => (bs.1 r - m r) * (bs.1 s - m s)) E μ := by
      intro r s
      have h1 : Integrable (fun bs : BlockState n N =>
          bs.1 r * bs.1 s - m s * bs.1 r - m r * bs.1 s + m r * m s) μ :=
        (((singleBlock_coord_mul_integrable r s).sub ((singleBlock_coord_integrable r).const_mul (m s))).sub
          ((singleBlock_coord_integrable s).const_mul (m r))).add (integrable_const (m r * m s))
      exact (h1.congr (Filter.Eventually.of_forall fun _ => by dsimp only; ring)).integrableOn
    have hsum_eq : ∑ r : Fin n, ∑ s : Fin n,
        x r * (p⁻¹ * (∫ bs in E, (bs.1 r - m r) * (bs.1 s - m s) ∂μ) * x s) =
        p⁻¹ * ∫ bs in E, (dotProduct x (bs.1 - m)) ^ 2 ∂μ := by
      have hexp : ∀ bs : BlockState n N, (dotProduct x (bs.1 - m)) ^ 2 =
          ∑ r : Fin n, ∑ s : Fin n, (x r * x s) * ((bs.1 r - m r) * (bs.1 s - m s)) := by
        intro bs; unfold dotProduct; simp only [Pi.sub_apply, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      simp_rw [hexp]
      rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => (hterm r s).const_mul (x r * x s),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [integral_finsetSum _ fun s _ => (hterm r s).const_mul (x r * x s), Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_const_mul]; ring
    have hrew : ∑ r : Fin n, ∑ s : Fin n,
        x r * ((p⁻¹ * ∫ bs in E, (bs.1 r - m r) * (bs.1 s - m s) ∂μ) * x s) =
        p⁻¹ * ∫ bs in E, (dotProduct x (bs.1 - m)) ^ 2 ∂μ := by
      convert hsum_eq using 2
    change 0 ≤ ∑ r : Fin n, ∑ s : Fin n,
      x r * ((p⁻¹ * ∫ bs in E, (bs.1 r - m r) * (bs.1 s - m s) ∂μ) * x s)
    rw [hrew]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (setIntegral_nonneg hEm fun _ _ => sq_nonneg _)

/-- Exact single-block regression identity (Lemma 4.3, Part 1). -/
theorem lem_single_block_regression {n N : ℕ} (lam : ℝ)
    (reg : Fin N → Set (Fin n → ℝ)) (hreg : ∀ i, MeasurableSet (reg i)) :
    let E := blockLeafEvent lam reg
    let p := (singleBlockMeasure n N E).toReal
    0 < p →
      (∀ r s : Fin n,
        p⁻¹ * ∫ bs in E, bs.1 r * (bs.1 s - scaledRowSum lam bs.2 s) ∂(singleBlockMeasure n N) =
          (1 : Matrix (Fin n) (Fin n) ℝ) r s) ∧
      (∀ r s : Fin n,
        blockCondCov E r s - (1 : Matrix (Fin n) (Fin n) ℝ) r s =
          p⁻¹ * ∫ bs in E, (bs.1 r - blockCondMean E r) *
            blockCondRowSumMean lam reg bs.1 s ∂(singleBlockMeasure n N)) := by
  intro E p hp
  have hEm : MeasurableSet E := blockLeafEvent_measurable lam reg hreg
  have hstein := fun r s => singleBlock_stein_identities lam reg hreg r s
  refine ⟨fun r s => ?_, fun r s => ?_⟩
  · rw [(hstein r s).2]
    have : p⁻¹ * ((1 : Matrix (Fin n) (Fin n) ℝ) r s * p) = (1 : Matrix (Fin n) (Fin n) ℝ) r s := by
      field_simp [ne_of_gt hp]
    exact this
  · let μ := singleBlockMeasure n N
    let m := blockCondMean E
    have hmean_zero : ∫ bs in E, (bs.1 r - m r) ∂μ = 0 := by
      rw [integral_sub (singleBlock_coord_integrable r).integrableOn (integrableOn_const (by simp)),
        setIntegral_const, smul_eq_mul, Measure.real]
      dsimp only [m, blockCondMean, p, μ]
      have : p * (p⁻¹ * ∫ bs in E, bs.1 r ∂μ) = ∫ bs in E, bs.1 r ∂μ :=
        mul_inv_cancel_left₀ (ne_of_gt hp) _
      linarith
    have hcov_simp : ∫ bs in E, (bs.1 r - m r) * (bs.1 s - m s) ∂μ =
        ∫ bs in E, (bs.1 r - m r) * bs.1 s ∂μ := by
      have h1 : IntegrableOn (fun bs : BlockState n N => (bs.1 r - m r) * bs.1 s) E μ :=
        (((singleBlock_coord_mul_integrable r s).sub ((singleBlock_coord_integrable s).const_mul (m r))).congr
          (Filter.Eventually.of_forall fun _ => by simp only [Pi.sub_apply]; ring)).integrableOn
      have h2 : IntegrableOn (fun bs : BlockState n N => (bs.1 r - m r) * m s) E μ :=
        (((singleBlock_coord_integrable r).sub (integrable_const (m r))).mul_const (m s)).integrableOn
      have hrew : (fun bs : BlockState n N => (bs.1 r - m r) * (bs.1 s - m s)) =
          fun bs => (bs.1 r - m r) * bs.1 s - (bs.1 r - m r) * m s := funext fun _ => by ring
      rw [hrew, integral_sub h1 h2, integral_mul_const, hmean_zero, zero_mul, sub_zero]
    have hdiff_eq : ∫ bs in E, (bs.1 r - m r) * bs.1 s ∂μ -
        (1 : Matrix (Fin n) (Fin n) ℝ) r s * p =
        ∫ bs in E, (bs.1 r - m r) * scaledRowSum lam bs.2 s ∂μ := by
      have hstein_c : ∫ bs in E, (bs.1 r - m r) * (bs.1 s - scaledRowSum lam bs.2 s) ∂μ =
          (1 : Matrix (Fin n) (Fin n) ℝ) r s * p := by
        have hi1 : IntegrableOn (fun bs : BlockState n N => bs.1 r * (bs.1 s - scaledRowSum lam bs.2 s)) E μ :=
          (((singleBlock_coord_mul_integrable r s).sub (singleBlock_coord_mul_rowSum_integrable lam r s)).congr
            (Filter.Eventually.of_forall fun _ => by simp only [Pi.sub_apply]; ring)).integrableOn
        have hi2 : IntegrableOn (fun bs : BlockState n N => m r * (bs.1 s - scaledRowSum lam bs.2 s)) E μ :=
          (((singleBlock_coord_integrable s).sub (singleBlock_rowSum_integrable lam s)).const_mul (m r)).integrableOn
        have hrew : (fun bs : BlockState n N => (bs.1 r - m r) * (bs.1 s - scaledRowSum lam bs.2 s)) =
            fun bs => bs.1 r * (bs.1 s - scaledRowSum lam bs.2 s) -
              m r * (bs.1 s - scaledRowSum lam bs.2 s) := funext fun _ => by ring
        rw [hrew, integral_sub hi1 hi2, integral_const_mul, (hstein r s).1, (hstein r s).2,
          mul_zero, sub_zero]
      have hiA : IntegrableOn (fun bs : BlockState n N => (bs.1 r - m r) * bs.1 s) E μ :=
        (((singleBlock_coord_mul_integrable r s).sub ((singleBlock_coord_integrable s).const_mul (m r))).congr
          (Filter.Eventually.of_forall fun _ => by simp only [Pi.sub_apply]; ring)).integrableOn
      have hiB : IntegrableOn (fun bs : BlockState n N => (bs.1 r - m r) * scaledRowSum lam bs.2 s) E μ :=
        (((singleBlock_coord_mul_rowSum_integrable lam r s).sub
          ((singleBlock_rowSum_integrable lam s).const_mul (m r))).congr
          (Filter.Eventually.of_forall fun _ => by simp only [Pi.sub_apply]; ring)).integrableOn
      have hrew : (fun bs : BlockState n N => (bs.1 r - m r) * (bs.1 s - scaledRowSum lam bs.2 s)) =
          fun bs => (bs.1 r - m r) * bs.1 s - (bs.1 r - m r) * scaledRowSum lam bs.2 s :=
        funext fun _ => by ring
      rw [hrew, integral_sub hiA hiB] at hstein_c
      linarith
    have hproj := singleBlock_rowSum_cond_proj lam reg hreg r s (m r)
    change p⁻¹ * ∫ bs in E, (bs.1 r - m r) * (bs.1 s - m s) ∂μ -
        (1 : Matrix (Fin n) (Fin n) ℝ) r s =
      p⁻¹ * ∫ bs in E, (bs.1 r - m r) * blockCondRowSumMean lam reg bs.1 s ∂μ
    rw [hcov_simp, ← hproj, ← hdiff_eq, mul_sub]
    have : p⁻¹ * ((1 : Matrix (Fin n) (Fin n) ℝ) r s * p) = (1 : Matrix (Fin n) (Fin n) ℝ) r s := by
      field_simp [ne_of_gt hp]
    rw [this]

/-- Pointwise single-block spectral deficit bound:
`p * psdDeficit (blockCondCov E) ≤ √(n * p * ∫ bs in E, sqNorm (B_G bs.1))`! -/
lemma singleBlock_deficit_bound {n N : ℕ} (lam : ℝ)
    (reg : Fin N → Set (Fin n → ℝ)) (hreg : ∀ i, MeasurableSet (reg i)) :
    let E := blockLeafEvent lam reg
    let p := (singleBlockMeasure n N E).toReal
    p * psdDeficit (blockCondCov E) ≤
      Real.sqrt ((n : ℝ) * p *
        ∫ bs in E, sqNorm (blockCondRowSumMean lam reg bs.1) ∂(singleBlockMeasure n N)) := by
  intro E p
  let μ := singleBlockMeasure n N
  have hEm : MeasurableSet E := blockLeafEvent_measurable lam reg hreg
  by_cases hp0 : p = 0
  · rw [hp0, zero_mul]; exact Real.sqrt_nonneg _
  · have hp : 0 < p := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
    let C := blockCondCov E
    let m := blockCondMean E
    have hCpsd : C.PosSemidef := blockCondCov_posSemidef E hEm
    let P := psdLowProj C
    have ⟨hPt, hPP, hPdef, hPtr⟩ := psdLowProj_properties hCpsd
    have hreg_eq := (lem_single_block_regression lam reg hreg hp).2
    -- Express `p * psdDeficit C = - ∫ bs in E, (P *ᵥ (G - m)) ⬝ᵥ B_G(G)`!
    have hB_int : ∀ r s : Fin n,
        IntegrableOn (fun bs : BlockState n N =>
          (bs.1 r - m r) * blockCondRowSumMean lam reg bs.1 s) E μ := by
      intro r s
      -- Proven inside `singleBlock_rowSum_cond_proj` by `(G_r - m_r)² + ‖B_G‖²`:
      have hf_m : Measurable (fun G : Fin n → ℝ => sqNorm (blockCondRowSumMean lam reg G)) := by
        unfold sqNorm
        exact Finset.measurable_sum _ fun k _ => (blockCondRowSumMean_measurable lam reg hreg k).pow_const 2
      have hBsq : Integrable (fun bs : BlockState n N => sqNorm (blockCondRowSumMean lam reg bs.1))
          (μ.restrict E) := by
        have hnn : 0 ≤ᵐ[μ.restrict E] fun bs : BlockState n N => sqNorm (blockCondRowSumMean lam reg bs.1) :=
          Filter.Eventually.of_forall fun _ => sqNorm_nonneg _
        refine ⟨(hf_m.comp measurable_fst).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal hnn]
        have h2 := singleBlock_leaf_energy_integrable lam reg hreg
        have hlint : ∫⁻ bs in E, ENNReal.ofReal (sqNorm (blockCondRowSumMean lam reg bs.1)) ∂μ =
            ∫⁻ G, ENNReal.ofReal ((rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i)).toReal *
              sqNorm (blockCondRowSumMean lam reg G)) ∂(stdVecMeasure n) := by
          rw [← lintegral_indicator hEm]; unfold μ singleBlockMeasure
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
      have hGsq : Integrable (fun bs : BlockState n N => (bs.1 r - m r) ^ 2) (μ.restrict E) :=
        ((((singleBlock_coord_sq_integrable r).sub ((singleBlock_coord_integrable r).const_mul (2 * m r))).add
          (integrable_const (m r ^ 2))).congr
          (Filter.Eventually.of_forall fun _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring)).integrableOn
      refine (hGsq.add hBsq).mono'
        ((((measurable_pi_apply r).comp measurable_fst).sub measurable_const).mul
          ((blockCondRowSumMean_measurable lam reg hreg s).comp measurable_fst)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun bs => ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs]
      have hBs : (blockCondRowSumMean lam reg bs.1 s) ^ 2 ≤ sqNorm (blockCondRowSumMean lam reg bs.1) :=
        Finset.single_le_sum (f := fun k => (blockCondRowSumMean lam reg bs.1 k) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ s)
      rw [abs_mul]
      nlinarith [sq_nonneg (|bs.1 r - m r| - |blockCondRowSumMean lam reg bs.1 s|),
        sq_abs (bs.1 r - m r), sq_abs (blockCondRowSumMean lam reg bs.1 s)]
    have hdef_int : p * psdDeficit C =
        ∫ bs in E, (-(dotProduct (P.mulVec (bs.1 - m)) (blockCondRowSumMean lam reg bs.1))) ∂μ := by
      rw [← hPdef]
      unfold Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply, Matrix.sub_apply]
      rw [Finset.mul_sum]
      have hterm : ∀ r s : Fin n, p * (P r s * ((1 : Matrix (Fin n) (Fin n) ℝ) s r - C s r)) =
          ∫ bs in E, -(P r s * ((bs.1 s - m s) * blockCondRowSumMean lam reg bs.1 r)) ∂μ := by
        intro r s
        have h1 := hreg_eq s r
        have h2 : p * ((1 : Matrix (Fin n) (Fin n) ℝ) s r - C s r) =
            -(∫ bs in E, (bs.1 s - m s) * blockCondRowSumMean lam reg bs.1 r ∂μ) := by
          have : p * (C s r - (1 : Matrix (Fin n) (Fin n) ℝ) s r) =
              ∫ bs in E, (bs.1 s - m s) * blockCondRowSumMean lam reg bs.1 r ∂μ := by
            rw [h1]; exact mul_inv_cancel_left₀ (ne_of_gt hp) _
          linarith
        rw [integral_neg, integral_const_mul]
        calc p * (P r s * ((1 : Matrix (Fin n) (Fin n) ℝ) s r - C s r))
            = P r s * (p * ((1 : Matrix (Fin n) (Fin n) ℝ) s r - C s r)) := by ring
          _ = -(P r s * ∫ bs in E, (bs.1 s - m s) * blockCondRowSumMean lam reg bs.1 r ∂μ) := by
              rw [h2]; ring
      calc ∑ r : Fin n, p * ∑ s : Fin n, P r s * ((1 : Matrix (Fin n) (Fin n) ℝ) s r - C s r)
          = ∑ r : Fin n, ∑ s : Fin n,
              ∫ bs in E, -(P r s * ((bs.1 s - m s) * blockCondRowSumMean lam reg bs.1 r)) ∂μ := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => hterm r s
        _ = ∑ r : Fin n, ∫ bs in E, ∑ s : Fin n,
              -(P r s * ((bs.1 s - m s) * blockCondRowSumMean lam reg bs.1 r)) ∂μ := by
            refine Finset.sum_congr rfl fun r _ =>
              (integral_finsetSum _ fun s _ => ((hB_int s r).const_mul (P r s)).neg).symm
        _ = ∫ bs in E, ∑ r : Fin n, ∑ s : Fin n,
              -(P r s * ((bs.1 s - m s) * blockCondRowSumMean lam reg bs.1 r)) ∂μ :=
            (integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ =>
              ((hB_int s r).const_mul (P r s)).neg).symm
        _ = ∫ bs in E, (-(dotProduct (P.mulVec (bs.1 - m)) (blockCondRowSumMean lam reg bs.1))) ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun bs => ?_)
            unfold dotProduct Matrix.mulVec
            simp only [dotProduct, Pi.sub_apply, Finset.sum_mul, Finset.sum_neg_distrib]
            congr 1
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    -- Apply Cauchy–Schwarz `integral_mul_le_sqrt_mul_sqrt` on `μ.restrict E`!
    let Uv : BlockState n N → ℝ := fun bs => eucNorm (P.mulVec (bs.1 - m))
    let Vv : BlockState n N → ℝ := fun bs => eucNorm (blockCondRowSumMean lam reg bs.1)
    have hU2_eq : ∀ bs : BlockState n N, (Uv bs) ^ 2 =
        ∑ r : Fin n, ∑ s : Fin n, P r s * ((bs.1 r - m r) * (bs.1 s - m s)) := by
      intro bs
      dsimp only [Uv]; rw [eucNorm_sq]
      have h1 : sqNorm (P.mulVec (bs.1 - m)) = dotProduct (P.mulVec (bs.1 - m)) (P.mulVec (bs.1 - m)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      have h2 : dotProduct (P.mulVec (bs.1 - m)) (P.mulVec (bs.1 - m)) =
          dotProduct (bs.1 - m) ((Pᵀ * P).mulVec (bs.1 - m)) := by
        symm
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [h1, h2, hPt, hPP]
      unfold dotProduct Matrix.mulVec
      simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    have hU2_int : Integrable (fun bs => (Uv bs) ^ 2) (μ.restrict E) := by
      simp_rw [hU2_eq]
      refine integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => ?_
      have h1 : Integrable (fun bs : BlockState n N =>
          bs.1 r * bs.1 s - m s * bs.1 r - m r * bs.1 s + m r * m s) μ :=
        (((singleBlock_coord_mul_integrable r s).sub ((singleBlock_coord_integrable r).const_mul (m s))).sub
          ((singleBlock_coord_integrable s).const_mul (m r))).add (integrable_const (m r * m s))
      exact ((h1.congr (Filter.Eventually.of_forall fun _ => by dsimp only; ring)).const_mul (P r s)).integrableOn
    have hU2_val : ∫ bs in E, (Uv bs) ^ 2 ∂μ ≤ (n : ℝ) * p := by
      simp_rw [hU2_eq]
      have hterm_int : ∀ r s : Fin n, IntegrableOn (fun bs : BlockState n N =>
          P r s * ((bs.1 r - m r) * (bs.1 s - m s))) E μ := fun r s =>
        ((((singleBlock_coord_mul_integrable r s).sub ((singleBlock_coord_integrable r).const_mul (m s))).sub
          ((singleBlock_coord_integrable s).const_mul (m r))).add (integrable_const (m r * m s)) |>.congr
          (Filter.Eventually.of_forall fun _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring) |>.const_mul (P r s)).integrableOn
      rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hterm_int r s]
      have htr_eq : ∑ r : Fin n, ∫ bs in E, ∑ s : Fin n, P r s * ((bs.1 r - m r) * (bs.1 s - m s)) ∂μ =
          p * (P * C).trace := by
        unfold Matrix.trace Matrix.diag
        simp only [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [integral_finsetSum _ fun s _ => hterm_int r s]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [integral_const_mul]
        have hCsr : C s r = p⁻¹ * ∫ bs in E, (bs.1 r - m r) * (bs.1 s - m s) ∂μ := by
          dsimp only [C, blockCondCov, m, p, μ]
          congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
        rw [hCsr]; field_simp [ne_of_gt hp]
      rw [htr_eq]
      nlinarith
    have hV2_eq : (fun bs : BlockState n N => (Vv bs) ^ 2) =
        fun bs => sqNorm (blockCondRowSumMean lam reg bs.1) := funext fun _ => eucNorm_sq _
    have hV2_int : Integrable (fun bs => (Vv bs) ^ 2) (μ.restrict E) := by
      rw [hV2_eq]
      have hf_m : Measurable (fun G : Fin n → ℝ => sqNorm (blockCondRowSumMean lam reg G)) := by
        unfold sqNorm
        exact Finset.measurable_sum _ fun k _ => (blockCondRowSumMean_measurable lam reg hreg k).pow_const 2
      have hnn : 0 ≤ᵐ[μ.restrict E] fun bs : BlockState n N => sqNorm (blockCondRowSumMean lam reg bs.1) :=
        Filter.Eventually.of_forall fun _ => sqNorm_nonneg _
      refine ⟨(hf_m.comp measurable_fst).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hnn]
      have h2 := singleBlock_leaf_energy_integrable lam reg hreg
      have hlint : ∫⁻ bs in E, ENNReal.ofReal (sqNorm (blockCondRowSumMean lam reg bs.1)) ∂μ =
          ∫⁻ G, ENNReal.ofReal ((rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i)).toReal *
            sqNorm (blockCondRowSumMean lam reg G)) ∂(stdVecMeasure n) := by
        rw [← lintegral_indicator hEm]; unfold μ singleBlockMeasure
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
    have hUV_m : Measurable (fun bs : BlockState n N => Uv bs * Vv bs) := by
      have hmU : Measurable Uv := by
        unfold Uv eucNorm sqNorm Matrix.mulVec dotProduct
        exact (Finset.measurable_sum _ fun r _ => (Finset.measurable_sum _ fun s _ =>
          measurable_const.mul (((measurable_pi_apply s).comp measurable_fst).sub measurable_const)).pow_const 2).sqrt
      have hmV : Measurable Vv := by
        unfold Vv eucNorm sqNorm
        exact (Finset.measurable_sum _ fun r _ => ((blockCondRowSumMean_measurable lam reg hreg r).comp measurable_fst).pow_const 2).sqrt
      exact hmU.mul hmV
    have hUV_int : Integrable (fun bs => Uv bs * Vv bs) (μ.restrict E) := by
      refine (hU2_int.add hV2_int).mono' hUV_m.aestronglyMeasurable (Filter.Eventually.of_forall fun bs => ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs]
      have hnn : 0 ≤ Uv bs * Vv bs := mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _)
      rw [abs_of_nonneg hnn]
      nlinarith [sq_nonneg (Uv bs - Vv bs)]
    have hneg_int : Integrable (fun bs : BlockState n N =>
        -(dotProduct (P.mulVec (bs.1 - m)) (blockCondRowSumMean lam reg bs.1))) (μ.restrict E) := by
      have hrew : (fun bs : BlockState n N =>
          -(dotProduct (P.mulVec (bs.1 - m)) (blockCondRowSumMean lam reg bs.1))) =
          fun bs => ∑ r : Fin n, ∑ s : Fin n,
            -(P r s * ((bs.1 s - m s) * blockCondRowSumMean lam reg bs.1 r)) := by
        funext bs; unfold dotProduct Matrix.mulVec
        simp only [dotProduct, Pi.sub_apply, Finset.sum_mul, Finset.sum_neg_distrib]
        congr 1; exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      rw [hrew]
      exact integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ =>
        ((hB_int s r).const_mul (P r s)).neg
    have hmono : p * psdDeficit C ≤ ∫ bs in E, Uv bs * Vv bs ∂μ := by
      rw [hdef_int]
      refine integral_mono hneg_int hUV_int fun bs => ?_
      have h := dotProduct_le_eucNorm_mul (P.mulVec (bs.1 - m)) (blockCondRowSumMean lam reg bs.1)
      linarith [(abs_le.mp h).1]
    have hcs := integral_mul_le_sqrt_mul_sqrt (μ.restrict E)
      (fun _ => eucNorm_nonneg _) (fun _ => eucNorm_nonneg _) hU2_int hV2_int hUV_int
    rw [hV2_eq] at hcs
    calc p * psdDeficit C
        ≤ Real.sqrt ((∫ bs in E, (Uv bs) ^ 2 ∂μ) *
            ∫ bs in E, sqNorm (blockCondRowSumMean lam reg bs.1) ∂μ) := le_trans hmono hcs
      _ ≤ Real.sqrt ((n : ℝ) * p *
            ∫ bs in E, sqNorm (blockCondRowSumMean lam reg bs.1) ∂μ) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hU2_val (setIntegral_nonneg hEm fun _ _ => sqNorm_nonneg _))

/-- Helper: spectral deficit sum bound `≤ √(8 n λ² q log(N + 1))` (Lemma 4.3, Part 2). -/
lemma lem_two_block_deficit_sum {n N q : ℕ} {α : Type} (lam : ℝ)
    (alg : RowOracleAlg n N α q) :
    ∑ ℓ : TwoBlockLeaf N q,
      (twoBlockMeasure n N (twoBlockLeafEvent lam alg ℓ)).toReal *
        (psdDeficit (blockCondCov (blockLeafEvent lam (leafRegionX alg ℓ))) +
         psdDeficit (blockCondCov (blockLeafEvent lam (leafRegionY alg ℓ)))) ≤
      Real.sqrt (8 * (n : ℝ) * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1)) := by
  let p : TwoBlockLeaf N q → ℝ := fun ℓ => (twoBlockMeasure n N (twoBlockLeafEvent lam alg ℓ)).toReal
  let E_int : TwoBlockLeaf N q → ℝ := fun ℓ =>
    ∫ st in twoBlockLeafEvent lam alg ℓ,
      (sqNorm (blockCondRowSumMean lam (leafRegionX alg ℓ) st.1.1) +
       sqNorm (blockCondRowSumMean lam (leafRegionY alg ℓ) st.2.1))
      ∂(twoBlockMeasure n N)
  have hp_sum : ∑ ℓ : TwoBlockLeaf N q, p ℓ = 1 := by
    have hdisj' : (↑(Finset.univ : Finset (TwoBlockLeaf N q)) : Set (TwoBlockLeaf N q)).PairwiseDisjoint
        (fun ℓ => twoBlockLeafEvent lam alg ℓ) :=
      fun a _ b _ hab => twoBlockLeafEvent_pairwiseDisjoint lam alg hab
    have hU := measure_biUnion_finset (μ := twoBlockMeasure n N) hdisj'
      (fun ℓ _ => twoBlockLeafEvent_measurable lam alg ℓ)
    have hcov : (⋃ ℓ ∈ (Finset.univ : Finset (TwoBlockLeaf N q)), twoBlockLeafEvent lam alg ℓ) = Set.univ := by
      simpa using twoBlockLeafEvent_iUnion_univ lam alg
    rw [hcov, measure_univ] at hU
    have hto := congrArg ENNReal.toReal hU
    rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at hto
    exact hto.symm
  -- Pointwise per-leaf bound: `p ℓ * (ΔX + ΔY) ≤ √(2 n * p ℓ * E_int ℓ)`
  have hleaf : ∀ ℓ : TwoBlockLeaf N q,
      p ℓ * (psdDeficit (blockCondCov (blockLeafEvent lam (leafRegionX alg ℓ))) +
             psdDeficit (blockCondCov (blockLeafEvent lam (leafRegionY alg ℓ)))) ≤
        Real.sqrt (2 * (n : ℝ) * p ℓ * E_int ℓ) := by
    intro ℓ
    let EX := blockLeafEvent lam (leafRegionX alg ℓ)
    let EY := blockLeafEvent lam (leafRegionY alg ℓ)
    let pX := (singleBlockMeasure n N EX).toReal
    let pY := (singleBlockMeasure n N EY).toReal
    have hp_fac : p ℓ = pX * pY := by
      dsimp only [p, pX, pY, EX, EY]
      rw [twoBlockMeasure_leaf_eq_mul, ENNReal.toReal_mul]
    have hdefX := singleBlock_deficit_bound lam (leafRegionX alg ℓ) (leafRegionX_measurable alg ℓ)
    have hdefY := singleBlock_deficit_bound lam (leafRegionY alg ℓ) (leafRegionY_measurable alg ℓ)
    have hEXm := blockLeafEvent_measurable lam (leafRegionX alg ℓ) (leafRegionX_measurable alg ℓ)
    have hEYm := blockLeafEvent_measurable lam (leafRegionY alg ℓ) (leafRegionY_measurable alg ℓ)
    have hInt_split : E_int ℓ =
        pY * (∫ bs in EX, sqNorm (blockCondRowSumMean lam (leafRegionX alg ℓ) bs.1) ∂(singleBlockMeasure n N)) +
        pX * (∫ bs in EY, sqNorm (blockCondRowSumMean lam (leafRegionY alg ℓ) bs.1) ∂(singleBlockMeasure n N)) := by
      dsimp only [E_int]
      rw [twoBlockMeasure_restrict_leaf lam alg ℓ]
      have hint_on : ∀ (reg : Fin N → Set (Fin n → ℝ)), (∀ i, MeasurableSet (reg i)) →
          Integrable (fun bs : BlockState n N => sqNorm (blockCondRowSumMean lam reg bs.1))
            ((singleBlockMeasure n N).restrict (blockLeafEvent lam reg)) := by
        intro reg hrm
        have hf_m : Measurable (fun G : Fin n → ℝ => sqNorm (blockCondRowSumMean lam reg G)) := by
          unfold sqNorm
          exact Finset.measurable_sum _ fun k _ => (blockCondRowSumMean_measurable lam reg hrm k).pow_const 2
        have hEm := blockLeafEvent_measurable lam reg hrm
        have hnn : 0 ≤ᵐ[(singleBlockMeasure n N).restrict (blockLeafEvent lam reg)]
            fun bs : BlockState n N => sqNorm (blockCondRowSumMean lam reg bs.1) :=
          Filter.Eventually.of_forall fun _ => sqNorm_nonneg _
        refine ⟨(hf_m.comp measurable_fst).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal hnn]
        have h2 := singleBlock_leaf_energy_integrable lam reg hrm
        have hlint : ∫⁻ bs in blockLeafEvent lam reg,
            ENNReal.ofReal (sqNorm (blockCondRowSumMean lam reg bs.1)) ∂(singleBlockMeasure n N) =
            ∫⁻ G, ENNReal.ofReal ((rowsMeasure n N (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i)).toReal *
              sqNorm (blockCondRowSumMean lam reg G)) ∂(stdVecMeasure n) := by
          rw [← lintegral_indicator hEm]; unfold singleBlockMeasure
          have hind_m : Measurable (Set.indicator (blockLeafEvent lam reg) (fun bs : BlockState n N =>
              ENNReal.ofReal (sqNorm (blockCondRowSumMean lam reg bs.1)))) :=
            (hf_m.comp measurable_fst).ennreal_ofReal.indicator hEm
          rw [lintegral_prod _ hind_m.aemeasurable]
          refine lintegral_congr fun G => ?_
          have hslice : Prod.mk G ⁻¹' blockLeafEvent lam reg =
              Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i := by
            ext Z; simp [blockLeafEvent, shiftedRows, Set.mem_pi]
          have hind : (fun Z => Set.indicator (blockLeafEvent lam reg) (fun bs : BlockState n N =>
              ENNReal.ofReal (sqNorm (blockCondRowSumMean lam reg bs.1))) (G, Z)) =
              Set.indicator (Set.univ.pi fun i => (fun z => z + lam • G) ⁻¹' reg i)
                (fun _ => ENNReal.ofReal (sqNorm (blockCondRowSumMean lam reg G))) := by
            funext Z; rw [← hslice]; by_cases h : (G, Z) ∈ blockLeafEvent lam reg <;> simp [Set.indicator, h]
          have hmPi : MeasurableSet (Set.univ.pi fun i : Fin N => (fun z : Fin n → ℝ => z + lam • G) ⁻¹' reg i) :=
            MeasurableSet.univ_pi fun i => (measurable_id.add_const (lam • G)) (hrm i)
          rw [hind, lintegral_indicator hmPi, lintegral_const, Measure.restrict_apply_univ,
            ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]
        rw [hlint]
        exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ =>
          mul_nonneg ENNReal.toReal_nonneg (sqNorm_nonneg _))).mp h2.2
      have hX_int := hint_on (leafRegionX alg ℓ) (leafRegionX_measurable alg ℓ)
      have hY_int := hint_on (leafRegionY alg ℓ) (leafRegionY_measurable alg ℓ)
      rw [integral_add (hX_int.comp_fst ((singleBlockMeasure n N).restrict EY))
        (hY_int.comp_snd ((singleBlockMeasure n N).restrict EX))]
      have h1 := integral_prod_mul (μ := (singleBlockMeasure n N).restrict EX)
        (ν := (singleBlockMeasure n N).restrict EY)
        (f := fun bs : BlockState n N => sqNorm (blockCondRowSumMean lam (leafRegionX alg ℓ) bs.1))
        (g := fun _ => (1 : ℝ))
      have h2 := integral_prod_mul (μ := (singleBlockMeasure n N).restrict EX)
        (ν := (singleBlockMeasure n N).restrict EY)
        (f := fun _ => (1 : ℝ))
        (g := fun bs : BlockState n N => sqNorm (blockCondRowSumMean lam (leafRegionY alg ℓ) bs.1))
      simp only [mul_one, one_mul, integral_const, Measure.restrict_apply_univ, smul_eq_mul,
        Measure.real] at h1 h2
      rw [h1, h2]; dsimp only [pX, pY, EX, EY]; ring
    let AX := (n : ℝ) * p ℓ * (pY * ∫ bs in EX, sqNorm (blockCondRowSumMean lam (leafRegionX alg ℓ) bs.1) ∂(singleBlockMeasure n N))
    let AY := (n : ℝ) * p ℓ * (pX * ∫ bs in EY, sqNorm (blockCondRowSumMean lam (leafRegionY alg ℓ) bs.1) ∂(singleBlockMeasure n N))
    have hAX_nn : 0 ≤ AX := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg)
      (mul_nonneg ENNReal.toReal_nonneg (setIntegral_nonneg hEXm fun _ _ => sqNorm_nonneg _))
    have hAY_nn : 0 ≤ AY := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg)
      (mul_nonneg ENNReal.toReal_nonneg (setIntegral_nonneg hEYm fun _ _ => sqNorm_nonneg _))
    have hbX : p ℓ * psdDeficit (blockCondCov EX) ≤ Real.sqrt AX := by
      rw [hp_fac, mul_comm pX pY, mul_assoc]
      calc pY * (pX * psdDeficit (blockCondCov EX))
          ≤ pY * Real.sqrt ((n : ℝ) * pX * ∫ bs in EX, sqNorm (blockCondRowSumMean lam (leafRegionX alg ℓ) bs.1) ∂(singleBlockMeasure n N)) :=
            mul_le_mul_of_nonneg_left hdefX ENNReal.toReal_nonneg
        _ = Real.sqrt (pY ^ 2 * ((n : ℝ) * pX * ∫ bs in EX, sqNorm (blockCondRowSumMean lam (leafRegionX alg ℓ) bs.1) ∂(singleBlockMeasure n N))) := by
            rw [Real.sqrt_mul (sq_nonneg pY), Real.sqrt_sq ENNReal.toReal_nonneg]
        _ = Real.sqrt AX := by congr 1; dsimp only [AX]; rw [hp_fac]; ring
    have hbY : p ℓ * psdDeficit (blockCondCov EY) ≤ Real.sqrt AY := by
      rw [hp_fac, mul_assoc]
      calc pX * (pY * psdDeficit (blockCondCov EY))
          ≤ pX * Real.sqrt ((n : ℝ) * pY * ∫ bs in EY, sqNorm (blockCondRowSumMean lam (leafRegionY alg ℓ) bs.1) ∂(singleBlockMeasure n N)) :=
            mul_le_mul_of_nonneg_left hdefY ENNReal.toReal_nonneg
        _ = Real.sqrt (pX ^ 2 * ((n : ℝ) * pY * ∫ bs in EY, sqNorm (blockCondRowSumMean lam (leafRegionY alg ℓ) bs.1) ∂(singleBlockMeasure n N))) := by
            rw [Real.sqrt_mul (sq_nonneg pX), Real.sqrt_sq ENNReal.toReal_nonneg]
        _ = Real.sqrt AY := by congr 1; dsimp only [AY]; rw [hp_fac]; ring
    have hsqrt_sum : Real.sqrt AX + Real.sqrt AY ≤ Real.sqrt (2 * (AX + AY)) := by
      have hsq : (Real.sqrt AX + Real.sqrt AY) ^ 2 ≤ 2 * (AX + AY) := by
        rw [add_sq, Real.sq_sqrt hAX_nn, Real.sq_sqrt hAY_nn]
        nlinarith [sq_nonneg (Real.sqrt AX - Real.sqrt AY), Real.sq_sqrt hAX_nn, Real.sq_sqrt hAY_nn]
      calc Real.sqrt AX + Real.sqrt AY = Real.sqrt ((Real.sqrt AX + Real.sqrt AY) ^ 2) :=
            (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).symm
        _ ≤ Real.sqrt (2 * (AX + AY)) := Real.sqrt_le_sqrt hsq
    have h2sum : 2 * (AX + AY) = 2 * (n : ℝ) * p ℓ * E_int ℓ := by
      dsimp only [AX, AY]; rw [hInt_split]; ring
    rw [h2sum] at hsqrt_sum
    linarith [mul_add (p ℓ) (psdDeficit (blockCondCov EX)) (psdDeficit (blockCondCov EY))]
  have hE_nn : ∀ ℓ, 0 ≤ E_int ℓ := fun ℓ =>
    setIntegral_nonneg (twoBlockLeafEvent_measurable lam alg ℓ)
      fun _ _ => add_nonneg (sqNorm_nonneg _) (sqNorm_nonneg _)
  have hcs_sum : (∑ ℓ : TwoBlockLeaf N q, Real.sqrt (2 * (n : ℝ) * p ℓ * E_int ℓ)) ^ 2 ≤
      2 * (n : ℝ) * ∑ ℓ : TwoBlockLeaf N q, E_int ℓ := by
    have hrew : ∀ ℓ, Real.sqrt (2 * (n : ℝ) * p ℓ * E_int ℓ) =
        Real.sqrt (p ℓ) * Real.sqrt (2 * (n : ℝ) * E_int ℓ) := by
      intro ℓ
      rw [← Real.sqrt_mul ENNReal.toReal_nonneg]
      congr 1; ring
    simp_rw [hrew]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (TwoBlockLeaf N q))
      (fun ℓ => Real.sqrt (p ℓ)) (fun ℓ => Real.sqrt (2 * (n : ℝ) * E_int ℓ))
    have hsq1 : ∀ ℓ : TwoBlockLeaf N q, Real.sqrt (p ℓ) ^ 2 = p ℓ :=
      fun ℓ => Real.sq_sqrt ENNReal.toReal_nonneg
    have hsq2 : ∀ ℓ : TwoBlockLeaf N q, Real.sqrt (2 * (n : ℝ) * E_int ℓ) ^ 2 = 2 * (n : ℝ) * E_int ℓ :=
      fun ℓ => Real.sq_sqrt (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)) (hE_nn ℓ))
    simp_rw [hsq1, hsq2] at hcs
    rw [hp_sum, one_mul, ← Finset.mul_sum] at hcs
    exact hcs
  have henergy := lem_energy_two_block lam alg
  have hsum_le_sqrt : ∑ ℓ : TwoBlockLeaf N q, Real.sqrt (2 * (n : ℝ) * p ℓ * E_int ℓ) ≤
      Real.sqrt (8 * (n : ℝ) * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1)) := by
    have hsq_le : (∑ ℓ : TwoBlockLeaf N q, Real.sqrt (2 * (n : ℝ) * p ℓ * E_int ℓ)) ^ 2 ≤
        8 * (n : ℝ) * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1) := by
      have hmul := mul_le_mul_of_nonneg_left henergy (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
      have h8 : 2 * (n : ℝ) * (4 * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1)) =
          8 * (n : ℝ) * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1) := by ring
      linarith
    calc ∑ ℓ : TwoBlockLeaf N q, Real.sqrt (2 * (n : ℝ) * p ℓ * E_int ℓ)
        = Real.sqrt ((∑ ℓ : TwoBlockLeaf N q, Real.sqrt (2 * (n : ℝ) * p ℓ * E_int ℓ)) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)).symm
      _ ≤ Real.sqrt (8 * (n : ℝ) * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1)) :=
          Real.sqrt_le_sqrt hsq_le
  exact le_trans (Finset.sum_le_sum fun ℓ _ => hleaf ℓ) hsum_le_sqrt

/-- Master Lemma 4.3 (`lemRegressionAndTraceBoundStmt`). -/
theorem lem_regression_and_trace_bound : lemRegressionAndTraceBoundStmt := by
  refine ⟨fun lam reg hreg hp => lem_single_block_regression lam reg hreg hp,
    fun lam alg => lem_two_block_deficit_sum lam alg, ?_⟩
  -- (3) Trace-product lower bound `n / 2 ≤ ∑ ℓ, p_ℓ * tr(C_G(ℓ) C_H(ℓ))`
  intro n N q α lam alg hlam hN hq
  let p : TwoBlockLeaf N q → ℝ := fun ℓ => (twoBlockMeasure n N (twoBlockLeafEvent lam alg ℓ)).toReal
  have hp_sum : ∑ ℓ : TwoBlockLeaf N q, p ℓ = 1 := by
    have hdisj' : (↑(Finset.univ : Finset (TwoBlockLeaf N q)) : Set (TwoBlockLeaf N q)).PairwiseDisjoint
        (fun ℓ => twoBlockLeafEvent lam alg ℓ) :=
      fun a _ b _ hab => twoBlockLeafEvent_pairwiseDisjoint lam alg hab
    have hU := measure_biUnion_finset (μ := twoBlockMeasure n N) hdisj'
      (fun ℓ _ => twoBlockLeafEvent_measurable lam alg ℓ)
    have hcov : (⋃ ℓ ∈ (Finset.univ : Finset (TwoBlockLeaf N q)), twoBlockLeafEvent lam alg ℓ) = Set.univ := by
      simpa using twoBlockLeafEvent_iUnion_univ lam alg
    rw [hcov, measure_univ] at hU
    have hto := congrArg ENNReal.toReal hU
    rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at hto
    exact hto.symm
  have hclip : ∀ ℓ : TwoBlockLeaf N q,
      p ℓ * ((n : ℝ) -
          (psdDeficit (blockCondCov (blockLeafEvent lam (leafRegionX alg ℓ))) +
           psdDeficit (blockCondCov (blockLeafEvent lam (leafRegionY alg ℓ))))) ≤
        p ℓ * ((blockCondCov (blockLeafEvent lam (leafRegionX alg ℓ))) *
               (blockCondCov (blockLeafEvent lam (leafRegionY alg ℓ)))).trace := by
    intro ℓ
    have hX := blockCondCov_posSemidef (blockLeafEvent lam (leafRegionX alg ℓ))
      (blockLeafEvent_measurable lam _ (leafRegionX_measurable alg ℓ))
    have hY := blockCondCov_posSemidef (blockLeafEvent lam (leafRegionY alg ℓ))
      (blockLeafEvent_measurable lam _ (leafRegionY_measurable alg ℓ))
    have hc := psd_eigenvalue_clipping hX hY
    exact mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
  have hsum_clip := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) => hclip ℓ
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul] at hsum_clip
  have hdef_sum := lem_two_block_deficit_sum lam alg
  have hlog_pos : 0 < Real.log ((N : ℝ) + 1) := by
    have h1 : (1 : ℝ) < (N : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    exact Real.log_pos h1
  have hden_pos : 0 < 32 * lam ^ 2 * Real.log ((N : ℝ) + 1) := by positivity
  have hq_mul : (q : ℝ) * (32 * lam ^ 2 * Real.log ((N : ℝ) + 1)) ≤ (n : ℝ) :=
    (le_div_iff₀ hden_pos).mp hq
  have hsq_le : 8 * (n : ℝ) * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1) ≤ ((n : ℝ) / 2) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hq_mul (Nat.cast_nonneg n)
    linarith
  have hsqrt_le : Real.sqrt (8 * (n : ℝ) * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1)) ≤ (n : ℝ) / 2 := by
    calc Real.sqrt (8 * (n : ℝ) * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1))
        ≤ Real.sqrt (((n : ℝ) / 2) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = (n : ℝ) / 2 := Real.sqrt_sq (by positivity)
  linarith

/-! ### Part C: Lemma 4.4 — Four-Corner Cancellation, Paley–Zygmund & `1/6144` Impossibility -/

/-- Helper: fourth moment of `dotProduct st.1.1 st.2.1` on `twoBlockMeasure n N` equals
`3 * n * (n + 2)` and is integrable. -/
lemma twoBlock_inner_fourth_integrable_and_eq (n N : ℕ) :
    Integrable (fun st : TwoBlockState n N => (dotProduct st.1.1 st.2.1) ^ 4)
      (twoBlockMeasure n N) ∧
    ∫ st : TwoBlockState n N, (dotProduct st.1.1 st.2.1) ^ 4 ∂(twoBlockMeasure n N) =
      3 * (n : ℝ) * ((n : ℝ) + 2) := by
  have hmp_sb : MeasurePreserving (Prod.fst : BlockState n N → Fin n → ℝ)
      (singleBlockMeasure n N) (stdVecMeasure n) := by
    unfold singleBlockMeasure
    exact measurePreserving_fst
  have hmp : MeasurePreserving (Prod.map (Prod.fst : BlockState n N → Fin n → ℝ)
      (Prod.fst : BlockState n N → Fin n → ℝ))
      (twoBlockMeasure n N) ((stdVecMeasure n).prod (stdVecMeasure n)) := by
    unfold twoBlockMeasure
    exact hmp_sb.prod hmp_sb
  have hf_int : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (dotProduct p.1 p.2) ^ 4)
      ((stdVecMeasure n).prod (stdVecMeasure n)) := by
    have hexp : ∀ p : (Fin n → ℝ) × (Fin n → ℝ), (dotProduct p.1 p.2) ^ 4 =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (p.1 a * p.1 b * p.1 c * p.1 d) * (p.2 a * p.2 b * p.2 c * p.2 d) := by
      intro p; unfold dotProduct
      simp only [pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    simp_rw [hexp]
    refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => ?_
    have h4 : ∀ x_fn : (Fin n → ℝ) → ℝ,
        x_fn = (fun v => v a * v b * v c * v d) → Integrable x_fn (stdVecMeasure n) := by
      intro x_fn hx; rw [hx]
      let p : Fin n → ℕ := fun k =>
        (if k = a then 1 else 0) + (if k = b then 1 else 0) +
        (if k = c then 1 else 0) + (if k = d then 1 else 0)
      have heq : (fun v : Fin n → ℝ => v a * v b * v c * v d) =
          fun v => ∏ k : Fin n, (v k) ^ p k := by
        funext v
        have h1 : ∀ i : Fin n, v i = ∏ k : Fin n, (v k) ^ (if k = i then (1 : ℕ) else 0) := by
          intro i; rw [Finset.prod_eq_single i] <;> simp_all
        conv_lhs => rw [h1 a, h1 b, h1 c, h1 d]
        simp only [← Finset.prod_mul_distrib, ← pow_add, p]
      rw [heq]
      exact stdVec_coord_pow_integrable p
    exact (h4 _ rfl).mul_prod (h4 _ rfl)
  have hf_m : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (dotProduct p.1 p.2) ^ 4) := by
    unfold dotProduct
    exact (Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp measurable_fst).mul
        ((measurable_pi_apply i).comp measurable_snd)).pow_const 4
  have hcomp_int : Integrable (fun st : TwoBlockState n N => (dotProduct st.1.1 st.2.1) ^ 4)
      (twoBlockMeasure n N) := by
    have h1 := hmp.integrable_comp_of_integrable hf_int
    simpa [Function.comp_def, Prod.map] using h1
  have hcomp_eq : ∫ st : TwoBlockState n N, (dotProduct st.1.1 st.2.1) ^ 4 ∂(twoBlockMeasure n N) =
      ∫ p : (Fin n → ℝ) × (Fin n → ℝ), (dotProduct p.1 p.2) ^ 4
        ∂((stdVecMeasure n).prod (stdVecMeasure n)) := by
    have h2 : ∫ p, (dotProduct p.1 p.2) ^ 4 ∂((twoBlockMeasure n N).map
        (Prod.map (Prod.fst : BlockState n N → Fin n → ℝ) Prod.fst)) =
        ∫ st, (dotProduct st.1.1 st.2.1) ^ 4 ∂(twoBlockMeasure n N) := by
      rw [integral_map hmp.measurable.aemeasurable hf_m.aestronglyMeasurable]
      rfl
    rw [hmp.map_eq] at h2
    exact h2.symm
  exact ⟨hcomp_int, hcomp_eq.trans (gauss_inner_fourth_moment n)⟩

/-- Helper: elementary 4-term fourth-power inequality `(a - b - c + d)^4 ≤ 64 (a^4 + b^4 + c^4 + d^4)`. -/
lemma four_term_pow4_le (a b c d : ℝ) :
    (a - b - c + d) ^ 4 ≤ 64 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) := by
  have h2 : ∀ x y : ℝ, (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := fun x y => by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x + y)]
  have h1 := h2 (a - b) (d - c)
  have h1a := h2 a (-b)
  have h1b := h2 d (-c)
  have heq : a - b - c + d = (a - b) + (d - c) := by ring
  have heqa : a - b = a + (-b) := by ring
  have heqb : d - c = d + (-c) := by ring
  rw [heq]; rw [heqa] at h1; rw [heqb] at h1
  have hnegb : (-b) ^ 4 = b ^ 4 := by ring
  have hnegc : (-c) ^ 4 = c ^ 4 := by ring
  rw [hnegb] at h1a; rw [hnegc] at h1b
  linarith

/-- Helper: for any measurable `E` with `0 < p = (singleBlockMeasure n N E).toReal` and
`ν = (μ E)⁻¹ • (μ.restrict E)`, two independent draws `(G1, G2) ~ ν × ν` satisfy
`∫ (G1_r - G2_r)(G1_s - G2_s) ∂(ν × ν) = 2 * blockCondCov E r s`. -/
lemma singleBlock_twoCopy_diff_cov {n N : ℕ} (E : Set (BlockState n N))
    (_hEm : MeasurableSet E) (hp : 0 < (singleBlockMeasure n N E).toReal) (r s : Fin n) :
    let μ := singleBlockMeasure n N
    let ν := (μ E)⁻¹ • (μ.restrict E)
    Integrable (fun p : BlockState n N × BlockState n N =>
      (p.1.1 r - p.2.1 r) * (p.1.1 s - p.2.1 s)) (ν.prod ν) ∧
    ∫ p : BlockState n N × BlockState n N,
        (p.1.1 r - p.2.1 r) * (p.1.1 s - p.2.1 s) ∂(ν.prod ν) =
      2 * blockCondCov E r s := by
  intro μ ν
  have hμE_ne0 : μ E ≠ 0 := by
    intro h0; rw [h0, ENNReal.toReal_zero] at hp; exact lt_irrefl 0 hp
  have hμE_top : μ E ≠ ⊤ := measure_ne_top μ E
  have hinv_top : (μ E)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hμE_ne0
  have : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hμE_ne0 hμE_top
  let m := blockCondMean E
  have hinv_real : ((μ E)⁻¹).toReal = ((μ E).toReal)⁻¹ := ENNReal.toReal_inv (μ E)
  have hint_c : ∀ k : Fin n, Integrable (fun bs : BlockState n N => bs.1 k - m k) ν := by
    intro k
    have h1 : Integrable (fun bs : BlockState n N => bs.1 k - m k) (μ.restrict E) :=
      ((singleBlock_coord_integrable k).sub (integrable_const (m k))).integrableOn
    exact h1.smul_measure hinv_top
  have hint_p : Integrable (fun bs : BlockState n N => (bs.1 r - m r) * (bs.1 s - m s)) ν := by
    have h1 : Integrable (fun bs : BlockState n N =>
        bs.1 r * bs.1 s - m s * bs.1 r - m r * bs.1 s + m r * m s) (μ.restrict E) :=
      ((((singleBlock_coord_mul_integrable r s).sub ((singleBlock_coord_integrable r).const_mul (m s))).sub
        ((singleBlock_coord_integrable s).const_mul (m r))).add (integrable_const (m r * m s))).integrableOn
    exact (h1.congr (Filter.Eventually.of_forall fun _ => by dsimp only; ring)).smul_measure hinv_top
  have hmean_zero : ∀ k : Fin n, ∫ bs, (bs.1 k - m k) ∂ν = 0 := by
    intro k
    simp only [ν, integral_smul_measure, smul_eq_mul, hinv_real]
    rw [integral_sub (singleBlock_coord_integrable k).integrableOn (integrableOn_const (by simp)),
      setIntegral_const, smul_eq_mul, Measure.real]
    dsimp only [m, blockCondMean, μ]
    have hp0 : (singleBlockMeasure n N E).toReal ≠ 0 := ne_of_gt hp
    field_simp [hp0]; ring
  have hcov_eq : ∫ bs, (bs.1 r - m r) * (bs.1 s - m s) ∂ν = blockCondCov E r s := by
    simp only [ν, integral_smul_measure, smul_eq_mul, hinv_real, blockCondCov, m, μ]
  have hsplit : (fun p : BlockState n N × BlockState n N => (p.1.1 r - p.2.1 r) * (p.1.1 s - p.2.1 s)) =
      fun p => ((p.1.1 r - m r) * (p.1.1 s - m s) - (p.1.1 r - m r) * (p.2.1 s - m s)) -
        ((p.2.1 r - m r) * (p.1.1 s - m s) - (p.2.1 r - m r) * (p.2.1 s - m s)) := by
    funext p; ring
  have hi1 : Integrable (fun p : BlockState n N × BlockState n N => (p.1.1 r - m r) * (p.1.1 s - m s)) (ν.prod ν) :=
    hint_p.comp_fst ν
  have hi2 : Integrable (fun p : BlockState n N × BlockState n N => (p.1.1 r - m r) * (p.2.1 s - m s)) (ν.prod ν) :=
    (hint_c r).mul_prod (hint_c s)
  have hi3 : Integrable (fun p : BlockState n N × BlockState n N => (p.2.1 r - m r) * (p.1.1 s - m s)) (ν.prod ν) := by
    have h := (hint_c s).mul_prod (hint_c r)
    exact h.congr (Filter.Eventually.of_forall fun p => mul_comm _ _)
  have hi4 : Integrable (fun p : BlockState n N × BlockState n N => (p.2.1 r - m r) * (p.2.1 s - m s)) (ν.prod ν) :=
    hint_p.comp_snd ν
  have hi12 : Integrable (fun p : BlockState n N × BlockState n N =>
      (p.1.1 r - m r) * (p.1.1 s - m s) - (p.1.1 r - m r) * (p.2.1 s - m s)) (ν.prod ν) := hi1.sub hi2
  have hi34 : Integrable (fun p : BlockState n N × BlockState n N =>
      (p.2.1 r - m r) * (p.1.1 s - m s) - (p.2.1 r - m r) * (p.2.1 s - m s)) (ν.prod ν) := hi3.sub hi4
  refine ⟨by rw [hsplit]; exact hi12.sub hi34, ?_⟩
  have hsplit_pt : ∀ p : BlockState n N × BlockState n N,
      (p.1.1 r - p.2.1 r) * (p.1.1 s - p.2.1 s) =
        ((p.1.1 r - m r) * (p.1.1 s - m s) - (p.1.1 r - m r) * (p.2.1 s - m s)) -
          ((p.2.1 r - m r) * (p.1.1 s - m s) - (p.2.1 r - m r) * (p.2.1 s - m s)) :=
    fun p => by ring
  simp_rw [hsplit_pt]
  rw [integral_sub hi12 hi34, integral_sub hi1 hi2, integral_sub hi3 hi4]
  have he1 : ∫ p, (p.1.1 r - m r) * (p.1.1 s - m s) ∂(ν.prod ν) = blockCondCov E r s := by
    have h := integral_prod_mul (μ := ν) (ν := ν)
      (f := fun bs : BlockState n N => (bs.1 r - m r) * (bs.1 s - m s)) (g := fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, measure_univ, ENNReal.toReal_one, smul_eq_mul, Measure.real] at h
    rw [h, hcov_eq]
  have he4 : ∫ p, (p.2.1 r - m r) * (p.2.1 s - m s) ∂(ν.prod ν) = blockCondCov E r s := by
    have h := integral_prod_mul (μ := ν) (ν := ν)
      (f := fun _ => (1 : ℝ)) (g := fun bs : BlockState n N => (bs.1 r - m r) * (bs.1 s - m s))
    simp only [one_mul, integral_const, measure_univ, ENNReal.toReal_one, smul_eq_mul, Measure.real] at h
    rw [h, hcov_eq]
  have he2 : ∫ p, (p.1.1 r - m r) * (p.2.1 s - m s) ∂(ν.prod ν) = 0 := by
    rw [integral_prod_mul (f := fun bs : BlockState n N => bs.1 r - m r)
      (g := fun bs : BlockState n N => bs.1 s - m s), hmean_zero r, zero_mul]
  have he3 : ∫ p, (p.2.1 r - m r) * (p.1.1 s - m s) ∂(ν.prod ν) = 0 := by
    have hrew : (fun p : BlockState n N × BlockState n N => (p.2.1 r - m r) * (p.1.1 s - m s)) =
        fun p => (p.1.1 s - m s) * (p.2.1 r - m r) := funext fun _ => mul_comm _ _
    rw [hrew, integral_prod_mul (f := fun bs : BlockState n N => bs.1 s - m s)
      (g := fun bs : BlockState n N => bs.1 r - m r), hmean_zero s, zero_mul]
  rw [he1, he2, he3, he4]; ring

/-- Master Lemma 4.4 (`lemFourCornerImpossibilityStmt`). -/
theorem lem_four_corner_impossibility : lemFourCornerImpossibilityStmt := by
  have hpart1 : ∀ {n : ℕ} (g1 g2 h1 h2 : Fin n → ℝ),
      sqNorm (g1 + h1) + sqNorm (g2 + h2) - sqNorm (g1 + h2) - sqNorm (g2 + h1) =
        2 * dotProduct (g1 - g2) (h1 - h2) := by
    intro n g1 g2 h1 h2
    unfold sqNorm dotProduct
    simp only [Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨hpart1, ?_, ?_⟩
  · intro Ω _ μ _ n U hn hUm hU2 hU4 h2 h4
    let A : Set Ω := {ω | Real.sqrt (n : ℝ) < |U ω|}
    have hAm : MeasurableSet A := measurableSet_lt measurable_const (continuous_abs.measurable.comp hUm)
    have hsplit : ∫ ω, (U ω) ^ 2 ∂μ = ∫ ω in A, (U ω) ^ 2 ∂μ + ∫ ω in Aᶜ, (U ω) ^ 2 ∂μ :=
      (integral_add_compl hAm hU2).symm
    have hcompl : ∫ ω in Aᶜ, (U ω) ^ 2 ∂μ ≤ (n : ℝ) := by
      have hle : ∫ ω in Aᶜ, (U ω) ^ 2 ∂μ ≤ ∫ _ in Aᶜ, (n : ℝ) ∂μ := by
        refine setIntegral_mono_on hU2.integrableOn (integrableOn_const (by simp)) hAm.compl ?_
        intro ω hω
        have hnot : |U ω| ≤ Real.sqrt (n : ℝ) := not_lt.mp hω
        have hsq : |U ω| ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (U ω), Real.sqrt_nonneg (n : ℝ)]) hnot
        rw [sq_abs, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
        exact hsq
      rw [setIntegral_const, smul_eq_mul, Measure.real] at hle
      have hμle : (μ Aᶜ).toReal ≤ 1 := by
        rw [← ENNReal.toReal_one, ← measure_univ (μ := μ)]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hA_le : ∫ ω in A, (U ω) ^ 2 ∂μ ≤
        Real.sqrt ((μ A).toReal * ∫ ω, (U ω) ^ 4 ∂μ) := by
      let f : Ω → ℝ := A.indicator (fun _ => (1 : ℝ))
      let g : Ω → ℝ := fun ω => (U ω) ^ 2
      have hf2 : (fun ω => (f ω) ^ 2) = A.indicator (fun _ => (1 : ℝ)) := by
        funext ω; by_cases h : ω ∈ A <;> simp [f, Set.indicator, h]
      have hfg : (fun ω => f ω * g ω) = A.indicator (fun ω => (U ω) ^ 2) := by
        funext ω; by_cases h : ω ∈ A <;> simp [f, g, Set.indicator, h]
      have hg2 : (fun ω => (g ω) ^ 2) = fun ω => (U ω) ^ 4 := funext fun ω => by dsimp only [g]; ring
      have hf2_int : Integrable (fun ω => (f ω) ^ 2) μ := by
        rw [hf2]; exact (integrable_const (1 : ℝ)).indicator hAm
      have hg2_int : Integrable (fun ω => (g ω) ^ 2) μ := by rw [hg2]; exact hU4
      have hfg_int : Integrable (fun ω => f ω * g ω) μ := by rw [hfg]; exact hU2.indicator hAm
      have hcs := integral_mul_le_sqrt_mul_sqrt μ
        (fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
        (fun ω => sq_nonneg (U ω)) hf2_int hg2_int hfg_int
      rw [hfg, integral_indicator hAm, hf2, integral_indicator hAm, setIntegral_const, smul_eq_mul,
        mul_one, Measure.real, hg2] at hcs
      exact hcs
    have hsqrt_le : Real.sqrt ((μ A).toReal * ∫ ω, (U ω) ^ 4 ∂μ) ≤
        Real.sqrt ((μ A).toReal * (1536 * (n : ℝ) ^ 2)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h4 ENNReal.toReal_nonneg)
    have hn_le : (n : ℝ) ≤ Real.sqrt ((μ A).toReal * (1536 * (n : ℝ) ^ 2)) := by linarith
    have hnsq_le : (n : ℝ) ^ 2 ≤ (μ A).toReal * (1536 * (n : ℝ) ^ 2) := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hsq := sq_le_sq' (by linarith [hn_nn, Real.sqrt_nonneg ((μ A).toReal * (1536 * (n : ℝ) ^ 2))]) hn_le
      rwa [Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (by positivity))] at hsq
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    nlinarith
  · have hpart3 : ∀ {n N q : ℕ} {α : Type} {lam : ℝ},
        2 ≤ n → 1 ≤ N → 0 < lam →
        (q : ℝ) ≤ (n : ℝ) / (32 * lam ^ 2 * Real.log ((N : ℝ) + 1)) →
        ∀ (alg : RowOracleAlg n N α q) (Rhat : α → ℝ),
          (1 / 6144 : ℝ) ≤
            (twoBlockMeasure n N {st |
              Real.sqrt (n : ℝ) / 8 <
                |Rhat (alg.evalOut (shiftedRows lam st.1) (shiftedRows lam st.2)) -
                  sqNorm (st.1.1 + st.2.1)|}).toReal := by
      intro n N q α lam hn hN hlam hq alg Rhat
      let μ1 := singleBlockMeasure n N
      let μ2 := twoBlockMeasure n N
      let Bad : Set (TwoBlockState n N) :=
        {st | Real.sqrt (n : ℝ) / 8 <
          |Rhat (alg.evalOut (shiftedRows lam st.1) (shiftedRows lam st.2)) -
            sqNorm (st.1.1 + st.2.1)|}
      let BadLeaf : TwoBlockLeaf N q → Set (TwoBlockState n N) := fun ℓ =>
        {st | Real.sqrt (n : ℝ) / 8 < |Rhat (alg.outOfLeaf ℓ) - sqNorm (st.1.1 + st.2.1)|}
      have hsqnorm_m : Measurable (fun st : TwoBlockState n N => sqNorm (st.1.1 + st.2.1)) := by
        unfold sqNorm
        exact Finset.measurable_sum _ fun i _ =>
          (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).add
            ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).pow_const 2
      have hBadLeaf_m : ∀ ℓ, MeasurableSet (BadLeaf ℓ) := fun ℓ =>
        measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_const.sub hsqnorm_m))
      have hBad_eq : Bad = ⋃ ℓ ∈ (Finset.univ : Finset (TwoBlockLeaf N q)),
          twoBlockLeafEvent lam alg ℓ ∩ BadLeaf ℓ := by
        ext st
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_inter_iff, Bad, BadLeaf,
          twoBlockLeafEvent, Set.mem_ofPred_eq, RowOracleAlg.evalOut]
        constructor
        · intro h; exact ⟨alg.evalTranscript (shiftedRows lam st.1) (shiftedRows lam st.2), rfl, h⟩
        · rintro ⟨ℓ, hℓ, h⟩; rw [hℓ]; exact h
      have hBad_disj : (↑(Finset.univ : Finset (TwoBlockLeaf N q)) : Set (TwoBlockLeaf N q)).PairwiseDisjoint
          (fun ℓ => twoBlockLeafEvent lam alg ℓ ∩ BadLeaf ℓ) := by
        intro a _ b _ hab
        exact (twoBlockLeafEvent_pairwiseDisjoint lam alg hab).mono Set.inter_subset_left Set.inter_subset_left
      have hBad_sum : (μ2 Bad).toReal =
          ∑ ℓ : TwoBlockLeaf N q, (μ2 (twoBlockLeafEvent lam alg ℓ ∩ BadLeaf ℓ)).toReal := by
        rw [hBad_eq, measure_biUnion_finset hBad_disj (fun ℓ _ => (twoBlockLeafEvent_measurable lam alg ℓ).inter (hBadLeaf_m ℓ)),
          ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
      let p : TwoBlockLeaf N q → ℝ := fun ℓ => (μ2 (twoBlockLeafEvent lam alg ℓ)).toReal
      have hp_sum : ∑ ℓ : TwoBlockLeaf N q, p ℓ = 1 := by
        have hdisj' : (↑(Finset.univ : Finset (TwoBlockLeaf N q)) : Set (TwoBlockLeaf N q)).PairwiseDisjoint
            (fun ℓ => twoBlockLeafEvent lam alg ℓ) :=
          fun a _ b _ hab => twoBlockLeafEvent_pairwiseDisjoint lam alg hab
        have hU := measure_biUnion_finset (μ := μ2) hdisj' (fun ℓ _ => twoBlockLeafEvent_measurable lam alg ℓ)
        have hcov : (⋃ ℓ ∈ (Finset.univ : Finset (TwoBlockLeaf N q)), twoBlockLeafEvent lam alg ℓ) = Set.univ := by
          simpa using twoBlockLeafEvent_iUnion_univ lam alg
        rw [hcov, measure_univ] at hU
        have hto := congrArg ENNReal.toReal hU
        rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at hto
        exact hto.symm
      let M4 : TwoBlockLeaf N q → ℝ := fun ℓ =>
        ∫ st in twoBlockLeafEvent lam alg ℓ, (dotProduct st.1.1 st.2.1) ^ 4 ∂μ2
      have hM4_nn : ∀ ℓ, 0 ≤ M4 ℓ := fun ℓ =>
        setIntegral_nonneg (twoBlockLeafEvent_measurable lam alg ℓ) fun _ _ => by positivity
      have hM4_sum : ∑ ℓ : TwoBlockLeaf N q, M4 ℓ = 3 * (n : ℝ) * ((n : ℝ) + 2) := by
        have ⟨h4int, h4eq⟩ := twoBlock_inner_fourth_integrable_and_eq n N
        have hfun_eq : (fun st : TwoBlockState n N => (dotProduct st.1.1 st.2.1) ^ 4) =
            fun st => ∑ ℓ : TwoBlockLeaf N q,
              (twoBlockLeafEvent lam alg ℓ).indicator (fun st => (dotProduct st.1.1 st.2.1) ^ 4) st := by
          funext st
          let ℓ₀ := alg.evalTranscript (shiftedRows lam st.1) (shiftedRows lam st.2)
          have hmem0 : st ∈ twoBlockLeafEvent lam alg ℓ₀ := rfl
          rw [Finset.sum_eq_single ℓ₀]
          · simp [Set.indicator, hmem0]
          · intro ℓ _ hne
            have hnot : st ∉ twoBlockLeafEvent lam alg ℓ := fun hm =>
              Set.disjoint_left.mp (twoBlockLeafEvent_pairwiseDisjoint lam alg hne) hm hmem0
            simp [Set.indicator, hnot]
          · intro h; exact absurd (Finset.mem_univ ℓ₀) h
        calc ∑ ℓ : TwoBlockLeaf N q, M4 ℓ
            = ∑ ℓ : TwoBlockLeaf N q,
                ∫ st, (twoBlockLeafEvent lam alg ℓ).indicator (fun st => (dotProduct st.1.1 st.2.1) ^ 4) st ∂μ2 :=
              Finset.sum_congr rfl fun ℓ _ => (integral_indicator (twoBlockLeafEvent_measurable lam alg ℓ)).symm
          _ = ∫ st, ∑ ℓ : TwoBlockLeaf N q,
                (twoBlockLeafEvent lam alg ℓ).indicator (fun st => (dotProduct st.1.1 st.2.1) ^ 4) st ∂μ2 :=
              (integral_finsetSum _ fun ℓ _ => h4int.indicator (twoBlockLeafEvent_measurable lam alg ℓ)).symm
          _ = ∫ st, (dotProduct st.1.1 st.2.1) ^ 4 ∂μ2 := by rw [← hfun_eq]
          _ = 3 * (n : ℝ) * ((n : ℝ) + 2) := h4eq
      -- Per-leaf 4-copy coupling bound!
      have hleaf_bound : ∀ ℓ : TwoBlockLeaf N q,
          4 * p ℓ * ((blockCondCov (blockLeafEvent lam (leafRegionX alg ℓ))) *
                     (blockCondCov (blockLeafEvent lam (leafRegionY alg ℓ)))).trace ≤
            p ℓ * (n : ℝ) +
              Real.sqrt ((4 * (μ2 (twoBlockLeafEvent lam alg ℓ ∩ BadLeaf ℓ)).toReal) * (256 * M4 ℓ)) := by
        intro ℓ
        let EX := blockLeafEvent lam (leafRegionX alg ℓ)
        let EY := blockLeafEvent lam (leafRegionY alg ℓ)
        let E := twoBlockLeafEvent lam alg ℓ
        by_cases hp0 : p ℓ = 0
        · rw [hp0, mul_zero, zero_mul, zero_mul, zero_add]; exact Real.sqrt_nonneg _
        · have hp_pos : 0 < p ℓ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
          have hEXm := blockLeafEvent_measurable lam (leafRegionX alg ℓ) (leafRegionX_measurable alg ℓ)
          have hEYm := blockLeafEvent_measurable lam (leafRegionY alg ℓ) (leafRegionY_measurable alg ℓ)
          have hEm := twoBlockLeafEvent_measurable lam alg ℓ
          have hp_fac : p ℓ = (μ1 EX).toReal * (μ1 EY).toReal := by
            dsimp only [p, μ2, μ1, EX, EY]; rw [twoBlockMeasure_leaf_eq_mul, ENNReal.toReal_mul]
          have hpX_pos : 0 < (μ1 EX).toReal := by
            by_contra hle; push Not at hle
            have h0 : (μ1 EX).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
            rw [h0, zero_mul] at hp_fac; exact hp0 hp_fac
          have hpY_pos : 0 < (μ1 EY).toReal := by
            by_contra hle; push Not at hle
            have h0 : (μ1 EY).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
            rw [h0, mul_zero] at hp_fac; exact hp0 hp_fac
          have hμX_ne0 : μ1 EX ≠ 0 := fun h0 => by rw [h0, ENNReal.toReal_zero] at hpX_pos; exact lt_irrefl 0 hpX_pos
          have hμY_ne0 : μ1 EY ≠ 0 := fun h0 => by rw [h0, ENNReal.toReal_zero] at hpY_pos; exact lt_irrefl 0 hpY_pos
          have hμE_ne0 : μ2 E ≠ 0 := fun h0 => by
            have hp_pos' : 0 < (μ2 E).toReal := hp_pos
            rw [h0, ENNReal.toReal_zero] at hp_pos'; exact lt_irrefl 0 hp_pos'
          let νX := (μ1 EX)⁻¹ • (μ1.restrict EX)
          let νY := (μ1 EY)⁻¹ • (μ1.restrict EY)
          have : IsProbabilityMeasure νX := by
            constructor; simp only [νX, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
            exact ENNReal.inv_mul_cancel hμX_ne0 (measure_ne_top _ _)
          have : IsProbabilityMeasure νY := by
            constructor; simp only [νY, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
            exact ENNReal.inv_mul_cancel hμY_ne0 (measure_ne_top _ _)
          let ν2 := νX.prod νY
          have hν2_eq : ν2 = (μ2 E)⁻¹ • (μ2.restrict E) := by
            dsimp only [ν2, νX, νY, μ2, μ1, E, EX, EY]
            rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
              twoBlockMeasure_leaf_eq_mul, ENNReal.mul_inv (Or.inl hμX_ne0) (Or.inl (measure_ne_top _ _)),
              mul_comm, twoBlockMeasure_restrict_leaf]
          let ν4 := (νX.prod νX).prod (νY.prod νY)
          let U : (BlockState n N × BlockState n N) × (BlockState n N × BlockState n N) → ℝ :=
            fun q => dotProduct (q.1.1.1 - q.1.2.1) (q.2.1.1 - q.2.2.1)
          have hUm : Measurable U := by
            unfold U dotProduct
            exact Finset.measurable_sum _ fun i _ =>
              (((measurable_pi_apply i).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).sub
                ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst)))).mul
              (((measurable_pi_apply i).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).sub
                ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))
          -- (i) Exact 2nd moment `∫ U² ∂ν4 = 4 * tr(CX * CY)`!
          have hcovX := fun r s => singleBlock_twoCopy_diff_cov EX hEXm hpX_pos r s
          have hcovY := fun r s => singleBlock_twoCopy_diff_cov EY hEYm hpY_pos r s
          have hU2_exp : ∀ q, (U q) ^ 2 = ∑ r : Fin n, ∑ s : Fin n,
              ((q.1.1.1 r - q.1.2.1 r) * (q.1.1.1 s - q.1.2.1 s)) *
              ((q.2.1.1 r - q.2.2.1 r) * (q.2.1.1 s - q.2.2.1 s)) := by
            intro q; unfold U dotProduct
            simp only [Pi.sub_apply, sq, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
          have hU2_int : Integrable (fun q => (U q) ^ 2) ν4 := by
            simp_rw [hU2_exp]
            exact integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ =>
              (hcovX r s).1.mul_prod (hcovY r s).1
          have hU2_eq : ∫ q, (U q) ^ 2 ∂ν4 =
              4 * ((blockCondCov EX) * (blockCondCov EY)).trace := by
            simp_rw [hU2_exp]
            rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => (hcovX r s).1.mul_prod (hcovY r s).1]
            unfold Matrix.trace Matrix.diag
            simp only [Matrix.mul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [integral_finsetSum _ fun s _ => (hcovX r s).1.mul_prod (hcovY r s).1]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [integral_prod_mul
              (f := fun p : BlockState n N × BlockState n N => (p.1.1 r - p.2.1 r) * (p.1.1 s - p.2.1 s))
              (g := fun p : BlockState n N × BlockState n N => (p.1.1 r - p.2.1 r) * (p.1.1 s - p.2.1 s)),
              (hcovX r s).2, (hcovY r s).2]
            have hsymY : blockCondCov EY r s = blockCondCov EY s r := by
              unfold blockCondCov; congr 1
              exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
            rw [hsymY]; ring
          -- (ii) Four projections `π_{a,b} : ν4 → ν2` are measure-preserving!
          let π11 : (BlockState n N × BlockState n N) × (BlockState n N × BlockState n N) → TwoBlockState n N :=
            Prod.map Prod.fst Prod.fst
          let π22 : (BlockState n N × BlockState n N) × (BlockState n N × BlockState n N) → TwoBlockState n N :=
            Prod.map Prod.snd Prod.snd
          let π12 : (BlockState n N × BlockState n N) × (BlockState n N × BlockState n N) → TwoBlockState n N :=
            Prod.map Prod.fst Prod.snd
          let π21 : (BlockState n N × BlockState n N) × (BlockState n N × BlockState n N) → TwoBlockState n N :=
            Prod.map Prod.snd Prod.fst
          have hmp11 : MeasurePreserving π11 ν4 ν2 := measurePreserving_fst.prod measurePreserving_fst
          have hmp22 : MeasurePreserving π22 ν4 ν2 := measurePreserving_snd.prod measurePreserving_snd
          have hmp12 : MeasurePreserving π12 ν4 ν2 := measurePreserving_fst.prod measurePreserving_snd
          have hmp21 : MeasurePreserving π21 ν4 ν2 := measurePreserving_snd.prod measurePreserving_fst
          have hdot4_m : Measurable (fun st : TwoBlockState n N => (dotProduct st.1.1 st.2.1) ^ 4) := by
            unfold dotProduct
            exact (Finset.measurable_sum _ fun i _ =>
              ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).mul
                ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).pow_const 4
          have hdot4_ν2_int : Integrable (fun st : TwoBlockState n N => (dotProduct st.1.1 st.2.1) ^ 4) ν2 := by
            rw [hν2_eq]
            exact (twoBlock_inner_fourth_integrable_and_eq n N).1.integrableOn.smul_measure
              (ENNReal.inv_ne_top.mpr hμE_ne0)
          have hdot4_ν2_val : ∫ st, (dotProduct st.1.1 st.2.1) ^ 4 ∂ν2 = (p ℓ)⁻¹ * M4 ℓ := by
            rw [hν2_eq, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
          have hcorner_int : ∀ {π : (BlockState n N × BlockState n N) × (BlockState n N × BlockState n N) → TwoBlockState n N},
              MeasurePreserving π ν4 ν2 →
              Integrable (fun q => (dotProduct (π q).1.1 (π q).2.1) ^ 4) ν4 ∧
              ∫ q, (dotProduct (π q).1.1 (π q).2.1) ^ 4 ∂ν4 = (p ℓ)⁻¹ * M4 ℓ := by
            intro π hmp
            refine ⟨by simpa [Function.comp_def] using hmp.integrable_comp_of_integrable hdot4_ν2_int, ?_⟩
            have h1 : ∫ st, (dotProduct st.1.1 st.2.1) ^ 4 ∂(ν4.map π) =
                ∫ q, (dotProduct (π q).1.1 (π q).2.1) ^ 4 ∂ν4 := by
              rw [integral_map hmp.measurable.aemeasurable hdot4_m.aestronglyMeasurable]
            rw [hmp.map_eq] at h1
            exact h1.symm.trans hdot4_ν2_val
          have hc11 := hcorner_int hmp11
          have hc22 := hcorner_int hmp22
          have hc12 := hcorner_int hmp12
          have hc21 := hcorner_int hmp21
          have hU4_pw : ∀ q, (U q) ^ 4 ≤ 64 *
              ((dotProduct (π11 q).1.1 (π11 q).2.1) ^ 4 + (dotProduct (π12 q).1.1 (π12 q).2.1) ^ 4 +
               (dotProduct (π21 q).1.1 (π21 q).2.1) ^ 4 + (dotProduct (π22 q).1.1 (π22 q).2.1) ^ 4) := by
            rintro ⟨⟨g1, g2⟩, ⟨h1, h2⟩⟩
            have hdecomp : U ((g1, g2), (h1, h2)) =
                dotProduct (π11 ((g1, g2), (h1, h2))).1.1 (π11 ((g1, g2), (h1, h2))).2.1 -
                dotProduct (π12 ((g1, g2), (h1, h2))).1.1 (π12 ((g1, g2), (h1, h2))).2.1 -
                dotProduct (π21 ((g1, g2), (h1, h2))).1.1 (π21 ((g1, g2), (h1, h2))).2.1 +
                dotProduct (π22 ((g1, g2), (h1, h2))).1.1 (π22 ((g1, g2), (h1, h2))).2.1 := by
              unfold U π11 π12 π21 π22 dotProduct
              simp only [Prod.map_apply, Pi.sub_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => by ring
            rw [hdecomp]; exact four_term_pow4_le _ _ _ _
          have h12_int : Integrable (fun q =>
              (dotProduct (π11 q).1.1 (π11 q).2.1) ^ 4 + (dotProduct (π12 q).1.1 (π12 q).2.1) ^ 4) ν4 :=
            hc11.1.add hc12.1
          have h123_int : Integrable (fun q =>
              ((dotProduct (π11 q).1.1 (π11 q).2.1) ^ 4 + (dotProduct (π12 q).1.1 (π12 q).2.1) ^ 4) +
              (dotProduct (π21 q).1.1 (π21 q).2.1) ^ 4) ν4 :=
            h12_int.add hc21.1
          have hdom_int : Integrable (fun q => 64 *
              ((dotProduct (π11 q).1.1 (π11 q).2.1) ^ 4 + (dotProduct (π12 q).1.1 (π12 q).2.1) ^ 4 +
               (dotProduct (π21 q).1.1 (π21 q).2.1) ^ 4 + (dotProduct (π22 q).1.1 (π22 q).2.1) ^ 4)) ν4 :=
            (h123_int.add hc22.1).const_mul 64
          have hU4_int : Integrable (fun q => (U q) ^ 4) ν4 :=
            hdom_int.mono' (hUm.pow_const 4).aestronglyMeasurable
              (Filter.Eventually.of_forall fun q => by
                rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hU4_pw q)
          have hU4_le : ∫ q, (U q) ^ 4 ∂ν4 ≤ 256 * ((p ℓ)⁻¹ * M4 ℓ) := by
            have hm := integral_mono hU4_int hdom_int hU4_pw
            rw [integral_const_mul, integral_add h123_int hc22.1, integral_add h12_int hc21.1,
              integral_add hc11.1 hc12.1, hc11.2, hc12.2, hc21.2, hc22.2] at hm
            linarith
          -- (iii) Per-leaf split & Cauchy–Schwarz on `A_ℓ = {q | √n < |U q|}`!
          let A := {q | Real.sqrt (n : ℝ) < |U q|}
          have hAm : MeasurableSet A := measurableSet_lt measurable_const (continuous_abs.measurable.comp hUm)
          have hsplit := (integral_add_compl hAm hU2_int).symm
          have hcompl : ∫ q in Aᶜ, (U q) ^ 2 ∂ν4 ≤ (n : ℝ) := by
            have hle : ∫ q in Aᶜ, (U q) ^ 2 ∂ν4 ≤ ∫ _ in Aᶜ, (n : ℝ) ∂ν4 := by
              refine setIntegral_mono_on hU2_int.integrableOn (integrableOn_const (by simp)) hAm.compl ?_
              intro q hqA
              have hnot : |U q| ≤ Real.sqrt (n : ℝ) := not_lt.mp hqA
              have hsq : |U q| ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 :=
                sq_le_sq' (by linarith [abs_nonneg (U q), Real.sqrt_nonneg (n : ℝ)]) hnot
              rw [sq_abs, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
              exact hsq
            rw [setIntegral_const, smul_eq_mul, Measure.real] at hle
            have hμle : (ν4 Aᶜ).toReal ≤ 1 := by
              rw [← ENNReal.toReal_one, ← measure_univ (μ := ν4)]
              exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have hA_cs : ∫ q in A, (U q) ^ 2 ∂ν4 ≤
              Real.sqrt ((ν4 A).toReal * ∫ q, (U q) ^ 4 ∂ν4) := by
            let f := A.indicator (fun _ => (1 : ℝ))
            let g := fun q => (U q) ^ 2
            have hf2 : (fun q => (f q) ^ 2) = A.indicator (fun _ => (1 : ℝ)) := by
              funext q; by_cases h : q ∈ A <;> simp [f, Set.indicator, h]
            have hfg : (fun q => f q * g q) = A.indicator (fun q => (U q) ^ 2) := by
              funext q; by_cases h : q ∈ A <;> simp [f, g, Set.indicator, h]
            have hg2 : (fun q => (g q) ^ 2) = fun q => (U q) ^ 4 := funext fun q => by dsimp only [g]; ring
            have hcs := integral_mul_le_sqrt_mul_sqrt ν4
              (fun q => Set.indicator_nonneg (fun _ _ => zero_le_one) q)
              (fun q => sq_nonneg (U q))
              (by rw [hf2]; exact (integrable_const (1 : ℝ)).indicator hAm)
              (by rw [hg2]; exact hU4_int)
              (by rw [hfg]; exact hU2_int.indicator hAm)
            rw [hfg, integral_indicator hAm, hf2, integral_indicator hAm, setIntegral_const, smul_eq_mul,
              mul_one, Measure.real, hg2] at hcs
            exact hcs
          -- (iv) 4-corner union bound: `A ⊆ π11⁻¹' BadLeaf ∪ π22⁻¹' BadLeaf ∪ π12⁻¹' BadLeaf ∪ π21⁻¹' BadLeaf`!
          have hA_sub : A ⊆ π11 ⁻¹' BadLeaf ℓ ∪ π22 ⁻¹' BadLeaf ℓ ∪ π12 ⁻¹' BadLeaf ℓ ∪ π21 ⁻¹' BadLeaf ℓ := by
            rintro ⟨⟨g1, g2⟩, ⟨h1, h2⟩⟩ hqA
            by_contra hnot
            simp only [Set.mem_union, Set.mem_preimage, BadLeaf, Set.mem_ofPred_eq, not_or, not_lt,
              π11, π22, π12, π21, Prod.map_apply] at hnot
            rcases hnot with ⟨⟨⟨h11, h22⟩, h12⟩, h21⟩
            have hid := hpart1 g1.1 g2.1 h1.1 h2.1
            let r := Rhat (alg.outOfLeaf ℓ)
            have h2U : 2 * U ((g1, g2), (h1, h2)) = -(r - sqNorm (g1.1 + h1.1)) - (r - sqNorm (g2.1 + h2.1)) +
                (r - sqNorm (g1.1 + h2.1)) + (r - sqNorm (g2.1 + h1.1)) := by
              dsimp only [U, r]; linarith
            have habs : 2 * |U ((g1, g2), (h1, h2))| ≤ |r - sqNorm (g1.1 + h1.1)| + |r - sqNorm (g2.1 + h2.1)| +
                |r - sqNorm (g1.1 + h2.1)| + |r - sqNorm (g2.1 + h1.1)| := by
              have h := congrArg abs h2U
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
              rw [h]
              have t1 := abs_add_le (-(r - sqNorm (g1.1 + h1.1)) - (r - sqNorm (g2.1 + h2.1)) +
                (r - sqNorm (g1.1 + h2.1))) (r - sqNorm (g2.1 + h1.1))
              have t2 := abs_add_le (-(r - sqNorm (g1.1 + h1.1)) - (r - sqNorm (g2.1 + h2.1)))
                (r - sqNorm (g1.1 + h2.1))
              have t3 := abs_sub (-(r - sqNorm (g1.1 + h1.1))) (r - sqNorm (g2.1 + h2.1))
              rw [abs_neg] at t3
              linarith
            have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
            have hqA' : Real.sqrt (n : ℝ) < |U ((g1, g2), (h1, h2))| := hqA
            dsimp only [r] at habs
            linarith
          have hcorner_meas : ∀ {π : (BlockState n N × BlockState n N) × (BlockState n N × BlockState n N) → TwoBlockState n N},
              MeasurePreserving π ν4 ν2 →
              ν4 (π ⁻¹' BadLeaf ℓ) = (μ2 E)⁻¹ * μ2 (E ∩ BadLeaf ℓ) := by
            intro π hmp
            rw [← Measure.map_apply hmp.measurable (hBadLeaf_m ℓ), hmp.map_eq, hν2_eq,
              Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hBadLeaf_m ℓ), Set.inter_comm]
          have hν4A_le : (ν4 A).toReal ≤ 4 * ((p ℓ)⁻¹ * (μ2 (E ∩ BadLeaf ℓ)).toReal) := by
            have hm1 : ν4 A ≤ ν4 (π11 ⁻¹' BadLeaf ℓ) + ν4 (π22 ⁻¹' BadLeaf ℓ) +
                ν4 (π12 ⁻¹' BadLeaf ℓ) + ν4 (π21 ⁻¹' BadLeaf ℓ) :=
              le_trans (measure_mono hA_sub)
                (le_trans (measure_union_le _ _)
                  (add_le_add (le_trans (measure_union_le _ _)
                    (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
            rw [hcorner_meas hmp11, hcorner_meas hmp22, hcorner_meas hmp12, hcorner_meas hmp21] at hm1
            have hfin : (μ2 E)⁻¹ * μ2 (E ∩ BadLeaf ℓ) ≠ ⊤ :=
              ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hμE_ne0) (measure_ne_top _ _)
            have hto := ENNReal.toReal_mono (by
              exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩, hfin⟩, hfin⟩) hm1
            rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩, hfin⟩) hfin,
              ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩) hfin,
              ENNReal.toReal_add hfin hfin, ENNReal.toReal_mul, ENNReal.toReal_inv] at hto
            dsimp only [p, E]
            linarith
          -- Combine per-leaf bounds and multiply by `p ℓ`!
          have hper : 4 * ((blockCondCov EX) * (blockCondCov EY)).trace ≤
              (n : ℝ) + Real.sqrt ((4 * ((p ℓ)⁻¹ * (μ2 (E ∩ BadLeaf ℓ)).toReal)) * (256 * ((p ℓ)⁻¹ * M4 ℓ))) := by
            have h1 : 4 * ((blockCondCov EX) * (blockCondCov EY)).trace ≤
                (n : ℝ) + Real.sqrt ((ν4 A).toReal * ∫ q, (U q) ^ 4 ∂ν4) := by linarith
            have h2 : Real.sqrt ((ν4 A).toReal * ∫ q, (U q) ^ 4 ∂ν4) ≤
                Real.sqrt ((4 * ((p ℓ)⁻¹ * (μ2 (E ∩ BadLeaf ℓ)).toReal)) * (256 * ((p ℓ)⁻¹ * M4 ℓ))) :=
              Real.sqrt_le_sqrt (mul_le_mul hν4A_le hU4_le
                (integral_nonneg fun _ => by positivity)
                (mul_nonneg (by norm_num) (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)))
            linarith
          have hmul := mul_le_mul_of_nonneg_left hper (le_of_lt hp_pos)
          rw [mul_add] at hmul
          have hsimp : p ℓ * Real.sqrt ((4 * ((p ℓ)⁻¹ * (μ2 (E ∩ BadLeaf ℓ)).toReal)) * (256 * ((p ℓ)⁻¹ * M4 ℓ))) =
              Real.sqrt ((4 * (μ2 (E ∩ BadLeaf ℓ)).toReal) * (256 * M4 ℓ)) := by
            calc p ℓ * Real.sqrt ((4 * ((p ℓ)⁻¹ * (μ2 (E ∩ BadLeaf ℓ)).toReal)) * (256 * ((p ℓ)⁻¹ * M4 ℓ)))
                = Real.sqrt ((p ℓ) ^ 2) * Real.sqrt ((4 * ((p ℓ)⁻¹ * (μ2 (E ∩ BadLeaf ℓ)).toReal)) * (256 * ((p ℓ)⁻¹ * M4 ℓ))) := by
                  rw [Real.sqrt_sq (le_of_lt hp_pos)]
              _ = Real.sqrt ((p ℓ) ^ 2 * ((4 * ((p ℓ)⁻¹ * (μ2 (E ∩ BadLeaf ℓ)).toReal)) * (256 * ((p ℓ)⁻¹ * M4 ℓ)))) :=
                  (Real.sqrt_mul (sq_nonneg (p ℓ)) _).symm
              _ = Real.sqrt ((4 * (μ2 (E ∩ BadLeaf ℓ)).toReal) * (256 * M4 ℓ)) := by
                  congr 1; field_simp [ne_of_gt hp_pos]
          rw [hsimp] at hmul
          linarith
      -- Sum `hleaf_bound` over all leaves `ℓ : TwoBlockLeaf N q`, apply Cauchy–Schwarz & Lemma 4.3 Part 3!
      have hsum_leaf := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) => hleaf_bound ℓ
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul] at hsum_leaf
      have htr := lem_regression_and_trace_bound.2.2 alg hlam hN hq
      have h4tr : 2 * (n : ℝ) ≤ ∑ ℓ : TwoBlockLeaf N q,
          4 * p ℓ * ((blockCondCov (blockLeafEvent lam (leafRegionX alg ℓ))) *
                     (blockCondCov (blockLeafEvent lam (leafRegionY alg ℓ)))).trace := by
        have hrew : ∑ ℓ : TwoBlockLeaf N q,
            4 * p ℓ * ((blockCondCov (blockLeafEvent lam (leafRegionX alg ℓ))) *
                       (blockCondCov (blockLeafEvent lam (leafRegionY alg ℓ)))).trace =
            4 * ∑ ℓ : TwoBlockLeaf N q, p ℓ * ((blockCondCov (blockLeafEvent lam (leafRegionX alg ℓ))) *
                       (blockCondCov (blockLeafEvent lam (leafRegionY alg ℓ)))).trace := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hrew]; linarith
      have hcs_sum : ∑ ℓ : TwoBlockLeaf N q,
          Real.sqrt ((4 * (μ2 (twoBlockLeafEvent lam alg ℓ ∩ BadLeaf ℓ)).toReal) * (256 * M4 ℓ)) ≤
          Real.sqrt ((4 * (μ2 Bad).toReal) * (1536 * (n : ℝ) ^ 2)) := by
        have hrew : ∀ ℓ, Real.sqrt ((4 * (μ2 (twoBlockLeafEvent lam alg ℓ ∩ BadLeaf ℓ)).toReal) * (256 * M4 ℓ)) =
            Real.sqrt (4 * (μ2 (twoBlockLeafEvent lam alg ℓ ∩ BadLeaf ℓ)).toReal) * Real.sqrt (256 * M4 ℓ) :=
          fun ℓ => Real.sqrt_mul (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) _
        simp_rw [hrew]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (TwoBlockLeaf N q))
          (fun ℓ => Real.sqrt (4 * (μ2 (twoBlockLeafEvent lam alg ℓ ∩ BadLeaf ℓ)).toReal))
          (fun ℓ => Real.sqrt (256 * M4 ℓ))
        have hsq1 : ∀ ℓ : TwoBlockLeaf N q,
            Real.sqrt (4 * (μ2 (twoBlockLeafEvent lam alg ℓ ∩ BadLeaf ℓ)).toReal) ^ 2 =
              4 * (μ2 (twoBlockLeafEvent lam alg ℓ ∩ BadLeaf ℓ)).toReal :=
          fun _ => Real.sq_sqrt (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
        have hsq2 : ∀ ℓ : TwoBlockLeaf N q, Real.sqrt (256 * M4 ℓ) ^ 2 = 256 * M4 ℓ :=
          fun ℓ => Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 256) (hM4_nn ℓ))
        simp_rw [hsq1, hsq2] at hcs
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← hBad_sum, hM4_sum] at hcs
        have h768 : 256 * (3 * (n : ℝ) * ((n : ℝ) + 2)) ≤ 1536 * (n : ℝ) ^ 2 := by
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith
        have hsq_le : (∑ ℓ : TwoBlockLeaf N q,
            Real.sqrt (4 * (μ2 (twoBlockLeafEvent lam alg ℓ ∩ BadLeaf ℓ)).toReal) * Real.sqrt (256 * M4 ℓ)) ^ 2 ≤
            (4 * (μ2 Bad).toReal) * (1536 * (n : ℝ) ^ 2) :=
          le_trans hcs (mul_le_mul_of_nonneg_left h768 (mul_nonneg (by norm_num) ENNReal.toReal_nonneg))
        calc ∑ ℓ : TwoBlockLeaf N q,
              Real.sqrt (4 * (μ2 (twoBlockLeafEvent lam alg ℓ ∩ BadLeaf ℓ)).toReal) * Real.sqrt (256 * M4 ℓ)
            = Real.sqrt ((∑ ℓ : TwoBlockLeaf N q,
                Real.sqrt (4 * (μ2 (twoBlockLeafEvent lam alg ℓ ∩ BadLeaf ℓ)).toReal) * Real.sqrt (256 * M4 ℓ)) ^ 2) :=
              (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).symm
          _ ≤ Real.sqrt ((4 * (μ2 Bad).toReal) * (1536 * (n : ℝ) ^ 2)) := Real.sqrt_le_sqrt hsq_le
      have hn_le : (n : ℝ) ≤ Real.sqrt ((4 * (μ2 Bad).toReal) * (1536 * (n : ℝ) ^ 2)) := by linarith
      have hnsq_le : (n : ℝ) ^ 2 ≤ (4 * (μ2 Bad).toReal) * (1536 * (n : ℝ) ^ 2) := by
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hsq := sq_le_sq' (by linarith [hn_nn, Real.sqrt_nonneg ((4 * (μ2 Bad).toReal) * (1536 * (n : ℝ) ^ 2))]) hn_le
        rwa [Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) (by positivity))] at hsq
      have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        positivity
      nlinarith
    refine ⟨hpart3, ?_⟩
    -- (4) Randomized `FiniteRandMembershipAlg` `1/6144` lower bound
    intro n N q lam hn hN hlam hq R hdepth
    have hseed : ∀ ω : R.Seed, (1 / 6144 : ℝ) ≤
        (twoBlockMeasure n N {st |
          Real.sqrt (n : ℝ) / 8 <
            |((R.policy ω).run
                (twoBlockPolytopeVec (shiftedRows lam st.1) (shiftedRows lam st.2))).1 -
              sqNorm (st.1.1 + st.2.1)|}).toReal := by
      intro ω
      let alg := compileMembershipToRow (N := N) q (R.policy ω) (hdepth ω)
      have h := hpart3 hn hN hlam hq alg id
      have hset : {st : TwoBlockState n N |
          Real.sqrt (n : ℝ) / 8 <
            |id (alg.evalOut (shiftedRows lam st.1) (shiftedRows lam st.2)) -
              sqNorm (st.1.1 + st.2.1)|} =
          {st : TwoBlockState n N |
            Real.sqrt (n : ℝ) / 8 <
              |((R.policy ω).run
                  (twoBlockPolytopeVec (shiftedRows lam st.1) (shiftedRows lam st.2))).1 -
                sqNorm (st.1.1 + st.2.1)|} := by
        ext st
        simp only [Set.mem_ofPred_eq, id_eq, alg, compileMembershipToRow_evalOut]
      rwa [hset] at h
    calc (1 / 6144 : ℝ) = (∑ ω : R.Seed, R.weight ω) * (1 / 6144 : ℝ) := by rw [R.weight_sum_one, one_mul]
      _ = ∑ ω : R.Seed, R.weight ω * (1 / 6144 : ℝ) := Finset.sum_mul _ _ _
      _ ≤ ∑ ω : R.Seed, R.weight ω *
            (twoBlockMeasure n N {st |
              Real.sqrt (n : ℝ) / 8 <
                |((R.policy ω).run
                    (twoBlockPolytopeVec (shiftedRows lam st.1) (shiftedRows lam st.2))).1 -
                  sqNorm (st.1.1 + st.2.1)|}).toReal :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hseed ω) (R.weight_nonneg ω)

/-! ### Part D: Scalar Margin, Finite Capping & Conditional Squared-Norm Recovery -/

/-- Post-process the output of a deterministic `MembershipAlg` by a function `f` without changing
its queries or depth. -/
def MembershipAlg.mapOut {D : ℕ} {α β : Type} (f : α → β) :
    MembershipAlg D α → MembershipAlg D β
  | .done out => .done (f out)
  | .query x next => .query x (fun b => (next b).mapOut f)

lemma MembershipAlg.mapOut_depth {D : ℕ} {α β : Type} (f : α → β) :
    ∀ alg : MembershipAlg D α, (alg.mapOut f).depth = alg.depth
  | .done _ => rfl
  | .query _ next => by simp only [mapOut, depth, mapOut_depth f]

lemma MembershipAlg.mapOut_run_fst {D : ℕ} {α β : Type} (f : α → β) :
    ∀ (alg : MembershipAlg D α) (K : Set (Fin D → ℝ)),
      ((alg.mapOut f).run K).1 = f (alg.run K).1
  | .done _, _ => rfl
  | .query _ next, K => by
      simp only [mapOut, run]
      exact mapOut_run_fst f (next _) K

/-- General Markov-capping lemma for `FiniteRandMembershipAlg`:
- For `q ≥ 1`: `(R.cap d q).failProb K good ≤ R.failProb K good + R.expectedQueries K / q`.
- For `q = 0`: `(R.cap d 0).failProb K good ≤ R.failProb K good + R.expectedQueries K`. -/
lemma finiteRand_cap_failProb_le {D : ℕ} {α : Type} (R : FiniteRandMembershipAlg D α)
    (K : Set (Fin D → ℝ)) (good : α → Prop) (d : α) (q : ℕ) :
    (R.cap d q).failProb K good ≤
      R.failProb K good + R.expectedQueries K / (max 1 q : ℝ) := by
  classical
  unfold FiniteRandMembershipAlg.failProb FiniteRandMembershipAlg.expectedQueries
    FiniteRandMembershipAlg.cap
  simp only [Finset.sum_div]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hle : (R.policy ω).queryCount K ≤ q
  · rw [capMembershipAlg_run_eq d q (R.policy ω) K hle]
    have hnn : 0 ≤ R.weight ω * ((R.policy ω).queryCount K : ℝ) / (max 1 q : ℝ) :=
      div_nonneg (mul_nonneg (R.weight_nonneg ω) (Nat.cast_nonneg _))
        (by positivity)
    linarith
  · have hgt : q < (R.policy ω).queryCount K := Nat.lt_of_not_ge hle
    have h1 : (max 1 q : ℝ) ≤ ((R.policy ω).queryCount K : ℝ) := by
      have h1' : max 1 q ≤ (R.policy ω).queryCount K := by omega
      exact_mod_cast h1'
    have hm_pos : (0 : ℝ) < (max 1 q : ℝ) := by positivity
    have hfrac : 1 ≤ ((R.policy ω).queryCount K : ℝ) / (max 1 q : ℝ) :=
      (one_le_div hm_pos).mpr h1
    have hwt : R.weight ω ≤ R.weight ω * ((R.policy ω).queryCount K : ℝ) / (max 1 q : ℝ) := by
      rw [mul_div_assoc]
      exact le_mul_of_one_le_right (R.weight_nonneg ω) hfrac
    have h2 : (if good ((capMembershipAlg d q (R.policy ω)).run K).1 then (0 : ℝ) else R.weight ω) ≤ R.weight ω := by
      split_ifs; exact R.weight_nonneg ω; exact le_rfl
    have h3 : (0 : ℝ) ≤ if good ((R.policy ω).run K).1 then (0 : ℝ) else R.weight ω := by
      split_ifs; exact le_rfl; exact R.weight_nonneg ω
    linarith

/-- Scalar amplification margin, finite Markov capping, and conditional squared-norm recovery
lower bound for finite-seed total membership trees given `Evol`
(`thmVolumeAmplificationAndQueryLBStmt`). -/
theorem thm_volume_amplification_and_query_lb : thmVolumeAmplificationAndQueryLBStmt := by
  have hpart1 : (4 / (3 * Real.sqrt 2)) ^ 255 < (1 / 65536 : ℝ) ∧ (2 / 65536 : ℝ) < 1 / 6144 := by
    refine ⟨?_, by norm_num⟩
    have hsq_eq : ((4 / (3 * Real.sqrt 2)) ^ 255) ^ 2 = ((8 / 9 : ℝ) ^ 15) ^ 17 := by
      rw [← pow_mul, mul_comm 255 2, pow_mul, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      have h16 : (4 : ℝ) ^ 2 / ((3 : ℝ) ^ 2 * 2) = 8 / 9 := by norm_num
      rw [h16, ← pow_mul]
    have h15 : (8 / 9 : ℝ) ^ 15 < 1 / 5 := by norm_num
    have h17 : ((8 / 9 : ℝ) ^ 15) ^ 17 < (1 / 5 : ℝ) ^ 17 :=
      pow_lt_pow_left₀ h15 (by positivity) (by norm_num)
    have h517 : (1 / 5 : ℝ) ^ 17 < (1 / 65536 : ℝ) ^ 2 := by norm_num
    have hsq_lt : ((4 / (3 * Real.sqrt 2)) ^ 255) ^ 2 < (1 / 65536 : ℝ) ^ 2 := by linarith
    have hnn : 0 ≤ (4 / (3 * Real.sqrt 2)) ^ 255 := by positivity
    nlinarith
  have hpart2 : ∀ {D : ℕ} {α : Type} (R : FiniteRandMembershipAlg D α) (K : Set (Fin D → ℝ))
      (good : α → Prop) (defaultOut : α) {Q : ℝ} {q : ℕ},
      0 ≤ Q → R.expectedQueries K ≤ Q →
      R.failProb K good ≤ 1 / 65536 →
      max 1 (Nat.ceil (65536 * Q)) ≤ q →
      (∀ ω : R.Seed, ((R.cap defaultOut q).policy ω).depth ≤ q) ∧
      (R.cap defaultOut q).failProb K good ≤ 2 / 65536 := by
    intro D α R K good defaultOut Q q hQ hExp hFail hq
    refine ⟨fun ω => capMembershipAlg_depth defaultOut q (R.policy ω), ?_⟩
    have hmk := finiteRand_cap_failProb_le R K good defaultOut q
    have h1q : (1 : ℕ) ≤ q := le_trans (le_max_left _ _) hq
    have hmax : (max 1 q : ℝ) = (q : ℝ) := by
      have : max 1 q = q := Nat.max_eq_right h1q
      exact_mod_cast this
    rw [hmax] at hmk
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have h65536 : 65536 * Q ≤ (q : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hq)
    have hdiv : R.expectedQueries K / (q : ℝ) ≤ 1 / 65536 := by
      rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 65536)]
      linarith
    linarith
  refine ⟨hpart1, hpart2, ?_⟩
  -- (3) Conditional norm-recovery query lower bound on a supplied high-probability event `Evol`
  intro n eps Q hn heps heps2 D hM4 hQ N lam R Psi Evol hEvolm hEvolP hOn
  have hM_pos : 0 < thm1M n eps := by linarith
  have hlogM_pos : 0 < Real.log (thm1M n eps) := Real.log_pos (by linarith)
  have hN_ge1 : 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ (thm1M n eps) ^ 100 := one_le_pow₀ (by linarith)
    exact Nat.one_le_iff_ne_zero.mpr fun h0 => by
      have hle := Nat.le_ceil ((thm1M n eps) ^ 100)
      change (thm1M n eps) ^ 100 ≤ (N : ℝ) at hle
      rw [h0, Nat.cast_zero] at hle; linarith
  have hlam_pos : 0 < lam := by
    dsimp only [lam, thm1Lam, thm1b]
    have hb : 0 < Real.sqrt (202 * Real.log (thm1M n eps)) := Real.sqrt_pos.mpr (by positivity)
    have hsqe : 0 < Real.sqrt eps := Real.sqrt_pos.mpr heps
    have hnr : 0 < (n : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
    positivity
  have hlogN_pos : 0 < Real.log ((N : ℝ) + 1) := by
    have : (1 : ℝ) < (N : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
      linarith
    exact Real.log_pos this
  -- Key contradiction step: ANY cap `q : ℕ` achieving `failProb ≤ 2/65536` on `Evol` MUST satisfy
  -- `n / (32 * lam^2 * log(N + 1)) < q`!
  have hcap_lb : ∀ q : ℕ,
      (∀ st ∈ Evol,
        (R.cap 0 q).failProb (twoBlockPolytopeVec (shiftedRows lam st.1) (shiftedRows lam st.2))
          (fun Vhat => |Psi Vhat - sqNorm (st.1.1 + st.2.1)| ≤ Real.sqrt (n : ℝ) / 8) ≤ 2 / 65536) →
      (n : ℝ) / (32 * lam ^ 2 * Real.log ((N : ℝ) + 1)) < (q : ℝ) := by
    intro q hfail_cap
    by_contra hle; push Not at hle
    let R' : FiniteRandMembershipAlg D ℝ := {
      Seed := R.Seed
      instFintype := R.instFintype
      instDecEq := R.instDecEq
      weight := R.weight
      weight_nonneg := R.weight_nonneg
      weight_sum_one := R.weight_sum_one
      policy := fun ω => ((R.cap 0 q).policy ω).mapOut Psi
    }
    have hdepth' : ∀ ω : R'.Seed, (R'.policy ω).depth ≤ q := fun ω => by
      dsimp only [R']; rw [MembershipAlg.mapOut_depth]
      exact capMembershipAlg_depth 0 q (R.policy ω)
    have hlb := lem_four_corner_impossibility.2.2.2 hn hN_ge1 hlam_pos hle R' hdepth'
    -- Upper bound `∑ ω, R.weight ω * P(Bad_ω)` by `2/65536 + 1/12288 < 1/6144`!
    let Badω : R.Seed → Set (TwoBlockState n N) := fun ω =>
      {st | Real.sqrt (n : ℝ) / 8 <
        |((R'.policy ω).run (twoBlockPolytopeVec (shiftedRows lam st.1) (shiftedRows lam st.2))).1 -
          sqNorm (st.1.1 + st.2.1)|}
    have hBadω_m : ∀ ω : R.Seed, MeasurableSet (Badω ω) := by
      intro ω
      let alg := compileMembershipToRow (N := N) q (R'.policy ω) (hdepth' ω)
      have hsqnorm_m : Measurable (fun st : TwoBlockState n N => sqNorm (st.1.1 + st.2.1)) := by
        unfold sqNorm
        exact Finset.measurable_sum _ fun i _ =>
          (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).add
            ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).pow_const 2
      have heq : Badω ω = ⋃ ℓ ∈ (Finset.univ : Finset (TwoBlockLeaf N q)),
          twoBlockLeafEvent lam alg ℓ ∩
            {st | Real.sqrt (n : ℝ) / 8 < |alg.outOfLeaf ℓ - sqNorm (st.1.1 + st.2.1)|} := by
        ext st
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_inter_iff, Badω,
          twoBlockLeafEvent, Set.mem_ofPred_eq]
        constructor
        · intro h
          refine ⟨alg.evalTranscript (shiftedRows lam st.1) (shiftedRows lam st.2), rfl, ?_⟩
          have hev := compileMembershipToRow_evalOut q (R'.policy ω) (hdepth' ω)
            (shiftedRows lam st.1) (shiftedRows lam st.2)
          dsimp only [alg, RowOracleAlg.evalOut] at hev ⊢; rwa [hev]
        · rintro ⟨ℓ, hℓ, h⟩
          have hev := compileMembershipToRow_evalOut q (R'.policy ω) (hdepth' ω)
            (shiftedRows lam st.1) (shiftedRows lam st.2)
          dsimp only [alg, RowOracleAlg.evalOut] at hev; rw [hℓ] at hev; rwa [← hev]
      rw [heq]
      exact Finset.measurableSet_biUnion _ fun ℓ _ =>
        (twoBlockLeafEvent_measurable lam alg ℓ).inter
          (measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_const.sub hsqnorm_m)))
    let f : TwoBlockState n N → ℝ := fun st =>
      ∑ ω : R.Seed, (Badω ω).indicator (fun _ => R.weight ω) st
    have hf_int : Integrable f (twoBlockMeasure n N) :=
      integrable_finsetSum _ fun ω _ => (integrable_const (R.weight ω)).indicator (hBadω_m ω)
    have hf_eq : ∫ st, f st ∂(twoBlockMeasure n N) =
        ∑ ω : R.Seed, R.weight ω * (twoBlockMeasure n N (Badω ω)).toReal := by
      dsimp only [f]
      rw [integral_finsetSum _ fun ω _ => (integrable_const (R.weight ω)).indicator (hBadω_m ω)]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [integral_indicator (hBadω_m ω), setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    have hf_on_Evol : ∀ st ∈ Evol, f st ≤ 2 / 65536 := by
      intro st hst
      have hfp := hfail_cap st hst
      have heq_f : f st = (R.cap 0 q).failProb
          (twoBlockPolytopeVec (shiftedRows lam st.1) (shiftedRows lam st.2))
          (fun Vhat => |Psi Vhat - sqNorm (st.1.1 + st.2.1)| ≤ Real.sqrt (n : ℝ) / 8) := by
        classical
        dsimp only [f, FiniteRandMembershipAlg.failProb, FiniteRandMembershipAlg.cap]
        refine Finset.sum_congr rfl fun ω _ => ?_
        have hrun : ((R'.policy ω).run (twoBlockPolytopeVec (shiftedRows lam st.1) (shiftedRows lam st.2))).1 =
            Psi (((R.cap 0 q).policy ω).run (twoBlockPolytopeVec (shiftedRows lam st.1) (shiftedRows lam st.2))).1 :=
          MembershipAlg.mapOut_run_fst Psi _ _
        by_cases hmem : st ∈ Badω ω
        · have hnot : ¬ (|Psi ((capMembershipAlg 0 q (R.policy ω)).run (twoBlockPolytopeVec (shiftedRows lam st.1) (shiftedRows lam st.2))).1 -
              sqNorm (st.1.1 + st.2.1)| ≤ Real.sqrt (n : ℝ) / 8) := by
            have hlt : Real.sqrt (n : ℝ) / 8 < |((R'.policy ω).run (twoBlockPolytopeVec (shiftedRows lam st.1) (shiftedRows lam st.2))).1 -
                sqNorm (st.1.1 + st.2.1)| := hmem
            rw [hrun] at hlt; dsimp only [FiniteRandMembershipAlg.cap] at hlt; linarith
          simp only [Set.indicator, hmem, ↓reduceIte, hnot]
        · have hle' : |Psi ((capMembershipAlg 0 q (R.policy ω)).run (twoBlockPolytopeVec (shiftedRows lam st.1) (shiftedRows lam st.2))).1 -
              sqNorm (st.1.1 + st.2.1)| ≤ Real.sqrt (n : ℝ) / 8 := by
            have hnot : ¬ (Real.sqrt (n : ℝ) / 8 < |((R'.policy ω).run (twoBlockPolytopeVec (shiftedRows lam st.1) (shiftedRows lam st.2))).1 -
                sqNorm (st.1.1 + st.2.1)|) := hmem
            rw [hrun] at hnot; dsimp only [FiniteRandMembershipAlg.cap] at hnot; linarith
          simp only [Set.indicator, hmem, ↓reduceIte, hle']
      rw [heq_f]; exact hfp
    have hf_le1 : ∀ st : TwoBlockState n N, f st ≤ 1 := by
      intro st
      calc f st ≤ ∑ ω : R.Seed, R.weight ω := Finset.sum_le_sum fun ω _ => by
            by_cases h : st ∈ Badω ω <;> simp [Set.indicator, h, R.weight_nonneg ω]
        _ = 1 := R.weight_sum_one
    have hsplit := (integral_add_compl hEvolm hf_int).symm
    have h1 : ∫ st in Evol, f st ∂(twoBlockMeasure n N) ≤ 2 / 65536 := by
      have hle' := setIntegral_mono_on hf_int.integrableOn (integrableOn_const (by simp)) hEvolm hf_on_Evol
      rw [setIntegral_const, smul_eq_mul, Measure.real] at hle'
      have hμle : (twoBlockMeasure n N Evol).toReal ≤ 1 := by
        rw [← ENNReal.toReal_one, ← measure_univ (μ := twoBlockMeasure n N)]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
      linarith
    have h2 : ∫ st in Evolᶜ, f st ∂(twoBlockMeasure n N) ≤ 1 / 12288 := by
      have hle' := setIntegral_mono_on hf_int.integrableOn (integrableOn_const (by simp)) hEvolm.compl
        (fun st _ => hf_le1 st)
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hle'
      have hc : (twoBlockMeasure n N Evolᶜ).toReal = 1 - (twoBlockMeasure n N Evol).toReal := by
        rw [prob_compl_eq_one_sub hEvolm, ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top,
          ENNReal.toReal_one]
      linarith
    have htot : ∑ ω : R.Seed, R.weight ω * (twoBlockMeasure n N (Badω ω)).toReal ≤ 2 / 65536 + 1 / 12288 := by
      linarith
    linarith
  -- Split on `65536 * (255 * Q) ≤ 1` (`q = 0` gives instant contradiction!) vs `1 < 65536 * (255 * Q)`!
  by_cases hsmall : 65536 * (255 * Q) ≤ 1
  · have hq0 := hcap_lb 0 fun st hst => by
      have hmk := finiteRand_cap_failProb_le R
        (twoBlockPolytopeVec (shiftedRows lam st.1) (shiftedRows lam st.2))
        (fun Vhat => |Psi Vhat - sqNorm (st.1.1 + st.2.1)| ≤ Real.sqrt (n : ℝ) / 8) 0 0
      have hmax0 : max (1 : ℝ) ((0 : ℕ) : ℝ) = 1 := by norm_num
      rw [hmax0, div_one] at hmk
      have ⟨hE, hF⟩ := hOn st hst
      linarith
    rw [Nat.cast_zero] at hq0
    have hpos : 0 < (n : ℝ) / (32 * lam ^ 2 * Real.log ((N : ℝ) + 1)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    linarith
  · push Not at hsmall
    let q : ℕ := Nat.ceil (65536 * (255 * Q))
    have hq_ge1 : max 1 (Nat.ceil (65536 * (255 * Q))) ≤ q := by
      apply max_le _ le_rfl
      exact Nat.one_le_iff_ne_zero.mpr fun h0 => by
        have hle : 65536 * (255 * Q) ≤ (q : ℝ) := Nat.le_ceil (65536 * (255 * Q))
        have hq0 : q = 0 := h0
        rw [hq0, Nat.cast_zero] at hle; linarith
    have hq_lb := hcap_lb q fun st hst =>
      (hpart2 R _ _ 0 (by positivity) (hOn st hst).1 (hOn st hst).2 hq_ge1).2
    have hq_ub : (q : ℝ) ≤ 2 * 65536 * 255 * Q := by
      have h1 : (q : ℝ) < 65536 * (255 * Q) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    -- Algebraic assembly to `thm1UniversalConst * D^(5/2) / (eps * (log (D/eps))^2) ≤ Q`!
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hN_le : (N : ℝ) + 1 ≤ (thm1M n eps) ^ 101 := by
      have h1 : (N : ℝ) < (thm1M n eps) ^ 100 + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (thm1M n eps) ^ 100 * 3 ≥ 3 := by
        have : (1 : ℝ) ≤ (thm1M n eps) ^ 100 := one_le_pow₀ (by linarith)
        linarith
      have h3 : (thm1M n eps) ^ 101 = (thm1M n eps) ^ 100 * thm1M n eps := by ring
      nlinarith
    have hlogN_le : Real.log ((N : ℝ) + 1) ≤ 101 * Real.log (thm1M n eps) := by
      calc Real.log ((N : ℝ) + 1) ≤ Real.log ((thm1M n eps) ^ 101) :=
            Real.log_le_log (by positivity) hN_le
        _ = 101 * Real.log (thm1M n eps) := by rw [Real.log_pow]; norm_num
    have hlam_sq : lam ^ 2 = 1024 * (202 * Real.log (thm1M n eps)) * eps * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      dsimp only [lam, thm1Lam, thm1b]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt heps),
        ← Real.rpow_natCast ((n : ℝ) ^ (-(3 / 4 : ℝ))) 2, ← Real.rpow_mul (le_of_lt hn_pos)]
      have h32 : -(3 / 4 : ℝ) * (2 : ℕ) = -(3 / 2 : ℝ) := by norm_num
      rw [h32]; ring
    have hden_le : 32 * lam ^ 2 * Real.log ((N : ℝ) + 1) ≤
        (32 * 1024 * 202 * 101) * eps * (Real.log (thm1M n eps)) ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [hlam_sq]
      have hmul := mul_le_mul_of_nonneg_left hlogN_le
        (by positivity : 0 ≤ 32 * (1024 * (202 * Real.log (thm1M n eps)) * eps * (n : ℝ) ^ (-(3 / 2 : ℝ))))
      linarith
    have hnr_pos : 0 < (n : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    have hbig_den_pos : 0 < (32 * 1024 * 202 * 101 : ℝ) * eps * (Real.log (thm1M n eps)) ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      positivity
    have hsmall_den_pos : 0 < 32 * lam ^ 2 * Real.log ((N : ℝ) + 1) := by positivity
    have hfrac1 : (n : ℝ) / ((32 * 1024 * 202 * 101 : ℝ) * eps * (Real.log (thm1M n eps)) ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ))) ≤
        (n : ℝ) / (32 * lam ^ 2 * Real.log ((N : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (le_of_lt hn_pos) hsmall_den_pos hden_le
    have hn52 : (n : ℝ) / (n : ℝ) ^ (-(3 / 2 : ℝ)) = (n : ℝ) ^ ((5 : ℝ) / 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hn_pos), neg_neg]
      calc (n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) + 3 / 2) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ ((5 : ℝ) / 2) := by norm_num
    have hfrac1' : (n : ℝ) ^ ((5 : ℝ) / 2) / ((32 * 1024 * 202 * 101 : ℝ) * eps * (Real.log (thm1M n eps)) ^ 2) ≤
        (n : ℝ) / (32 * lam ^ 2 * Real.log ((N : ℝ) + 1)) := by
      have hrew : (n : ℝ) / ((32 * 1024 * 202 * 101 : ℝ) * eps * (Real.log (thm1M n eps)) ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ))) =
          ((n : ℝ) / (n : ℝ) ^ (-(3 / 2 : ℝ))) / ((32 * 1024 * 202 * 101 : ℝ) * eps * (Real.log (thm1M n eps)) ^ 2) := by
        ring
      rw [hrew, hn52] at hfrac1
      exact hfrac1
    -- Compare `D = n + 1 ≤ (3/2) n` and `log M ≤ log (D / eps)`!
    have hD_le : (D : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [D]; push_cast; linarith
    have h32_52 : (3 / 2 : ℝ) ^ ((5 : ℝ) / 2) ≤ 4 := by
      have hsq : ((3 / 2 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 ≤ 4 ^ 2 := by
        rw [← Real.rpow_natCast ((3 / 2 : ℝ) ^ ((5 : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
        have h5 : ((5 : ℝ) / 2) * (2 : ℕ) = (5 : ℕ) := by norm_num
        rw [h5, Real.rpow_natCast]; norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) ((5 : ℝ) / 2)]
    have hD52 : (D : ℝ) ^ ((5 : ℝ) / 2) ≤ 4 * (n : ℝ) ^ ((5 : ℝ) / 2) := by
      calc (D : ℝ) ^ ((5 : ℝ) / 2) ≤ ((3 / 2 : ℝ) * (n : ℝ)) ^ ((5 : ℝ) / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg D) hD_le (by norm_num)
        _ = (3 / 2 : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ ((5 : ℝ) / 2) :=
            Real.mul_rpow (by norm_num) (le_of_lt hn_pos)
        _ ≤ 4 * (n : ℝ) ^ ((5 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h32_52 (Real.rpow_nonneg (le_of_lt hn_pos) _)
    have hlog_mono : Real.log (thm1M n eps) ≤ Real.log ((D : ℝ) / eps) := by
      apply Real.log_le_log hM_pos
      dsimp only [thm1M, D]; push_cast
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt heps)
    have hlogD_pos : 0 < Real.log ((D : ℝ) / eps) := lt_of_lt_of_le hlogM_pos hlog_mono
    have hlogsq : (Real.log (thm1M n eps)) ^ 2 ≤ (Real.log ((D : ℝ) / eps)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hlogM_pos) hlog_mono 2
    have hfrac2 : (D : ℝ) ^ ((5 : ℝ) / 2) / (4 * (32 * 1024 * 202 * 101 : ℝ) * eps * (Real.log ((D : ℝ) / eps)) ^ 2) ≤
        (n : ℝ) ^ ((5 : ℝ) / 2) / ((32 * 1024 * 202 * 101 : ℝ) * eps * (Real.log (thm1M n eps)) ^ 2) := by
      calc (D : ℝ) ^ ((5 : ℝ) / 2) / (4 * (32 * 1024 * 202 * 101 : ℝ) * eps * (Real.log ((D : ℝ) / eps)) ^ 2)
          ≤ (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) / (4 * (32 * 1024 * 202 * 101 : ℝ) * eps * (Real.log ((D : ℝ) / eps)) ^ 2) :=
            div_le_div_of_nonneg_right hD52 (by positivity)
        _ = (n : ℝ) ^ ((5 : ℝ) / 2) / ((32 * 1024 * 202 * 101 : ℝ) * eps * (Real.log ((D : ℝ) / eps)) ^ 2) := by
            ring
        _ ≤ (n : ℝ) ^ ((5 : ℝ) / 2) / ((32 * 1024 * 202 * 101 : ℝ) * eps * (Real.log (thm1M n eps)) ^ 2) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt hn_pos) _) (by positivity)
              (mul_le_mul_of_nonneg_left hlogsq (by positivity))
    have hchain : (D : ℝ) ^ ((5 : ℝ) / 2) / (4 * (32 * 1024 * 202 * 101 : ℝ) * eps * (Real.log ((D : ℝ) / eps)) ^ 2) ≤
        2 * 65536 * 255 * Q := le_trans hfrac2 (le_trans hfrac1' (le_trans (le_of_lt hq_lb) hq_ub))
    have hconst_le : thm1UniversalConst * ((D : ℝ) ^ ((5 : ℝ) / 2) / (eps * (Real.log ((D : ℝ) / eps)) ^ 2)) ≤
        ((D : ℝ) ^ ((5 : ℝ) / 2) / (4 * (32 * 1024 * 202 * 101 : ℝ) * eps * (Real.log ((D : ℝ) / eps)) ^ 2)) /
          (2 * 65536 * 255) := by
      unfold thm1UniversalConst
      have hnn : 0 ≤ (D : ℝ) ^ ((5 : ℝ) / 2) / (eps * (Real.log ((D : ℝ) / eps)) ^ 2) := by positivity
      have hrew1 : ((D : ℝ) ^ ((5 : ℝ) / 2) / (4 * (32 * 1024 * 202 * 101 : ℝ) * eps * (Real.log ((D : ℝ) / eps)) ^ 2)) /
          (2 * 65536 * 255) =
          (1 / (4 * (32 * 1024 * 202 * 101) * (2 * 65536 * 255))) *
            ((D : ℝ) ^ ((5 : ℝ) / 2) / (eps * (Real.log ((D : ℝ) / eps)) ^ 2)) := by ring
      rw [hrew1]
      exact mul_le_mul_of_nonneg_right (by norm_num) hnn
    have hdivQ : ((D : ℝ) ^ ((5 : ℝ) / 2) / (4 * (32 * 1024 * 202 * 101 : ℝ) * eps * (Real.log ((D : ℝ) / eps)) ^ 2)) /
        (2 * 65536 * 255) ≤ Q := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2 * 65536 * 255)]
      linarith
    exact le_trans hconst_le hdivQ

end SuperquadVolLB
