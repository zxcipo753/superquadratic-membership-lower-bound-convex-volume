module

public import SuperquadVolLB.Defs
public import SuperquadVolLB.SpecDefs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-!
# SuperquadVolLB.OracleModel

Genuine adaptive membership & first-violating-row oracle semantics, oracle-coupling
congruence, exact compilation `MembershipAlg → RowOracleAlg`, query capping, and
Lemma 4.1 (`lem:cond-indep`: exact Borel polyhedral product-leaf decomposition and
conditional block/row product-measure factorization on `twoBlockMeasure n N`).
-/

namespace SuperquadVolLB

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory SuperquadVolLB.SpecDefs

/-! ### Probability Measure Instances on the Gaussian Product Spaces -/

instance instIsProbabilityMeasure_stdVecMeasure (n : ℕ) :
    IsProbabilityMeasure (stdVecMeasure n) := by
  unfold stdVecMeasure
  infer_instance

instance instIsProbabilityMeasure_rowsMeasure (n N : ℕ) :
    IsProbabilityMeasure (rowsMeasure n N) := by
  unfold rowsMeasure
  infer_instance

instance instIsProbabilityMeasure_singleBlockMeasure (n N : ℕ) :
    IsProbabilityMeasure (singleBlockMeasure n N) := by
  unfold singleBlockMeasure
  infer_instance

instance instIsProbabilityMeasure_twoBlockMeasure (n N : ℕ) :
    IsProbabilityMeasure (twoBlockMeasure n N) := by
  unfold twoBlockMeasure
  infer_instance

/-! ### Section 4.0: Oracle-Coupling Congruence, Strengthened Oracle & Compiler -/

/-- Oracle-coupling congruence for adaptive `MembershipAlg`: if two bodies `K₁, K₂`
agree on every point queried during `alg.run K₁`, then `alg.run K₁ = alg.run K₂`. -/
theorem membershipAlg_run_congr {D : ℕ} {α : Type} (alg : MembershipAlg D α)
    (K₁ K₂ : Set (Fin D → ℝ))
    (hagree : ∀ x ∈ (alg.run K₁).2, x ∈ K₁ ↔ x ∈ K₂) :
    alg.run K₁ = alg.run K₂ := by
  induction alg with
  | done out => rfl
  | query x next ih =>
    classical
    unfold MembershipAlg.run
    dsimp only
    have hxmem : x ∈ ((MembershipAlg.query x next).run K₁).2 := by
      simp [MembershipAlg.run]
    have hxiff : x ∈ K₁ ↔ x ∈ K₂ := hagree x hxmem
    have hdec : @decide (x ∈ K₁) (Classical.propDecidable _) =
        @decide (x ∈ K₂) (Classical.propDecidable _) := by
      simp only [hxiff]
    rw [← hdec]
    have hsub : ∀ y ∈ ((next (@decide (x ∈ K₁) (Classical.propDecidable _))).run K₁).2,
        y ∈ K₁ ↔ y ∈ K₂ := by
      intro y hy
      apply hagree y
      simp only [MembershipAlg.run, List.mem_cons]
      exact Or.inr hy
    have hnext := ih (@decide (x ∈ K₁) (Classical.propDecidable _)) hsub
    rw [hnext]

/-- Exact characterization of `firstViolating X x rhs = a` via the row halfspace constraints
`rowStepSet x rhs a i`. -/
lemma firstViolating_eq_iff_rowStepSet {n N : ℕ} (X : Fin N → Fin n → ℝ)
    (x : Fin n → ℝ) (rhs : ℝ) (a : Fin (N + 1)) :
    firstViolating X x rhs = a ↔ ∀ i : Fin N, X i ∈ rowStepSet x rhs a i := by
  classical
  unfold firstViolating
  cases hfind : (List.finRange N).find? (fun i => decide (rhs < dotProduct (X i) x)) with
  | none =>
    have hall : ∀ i : Fin N, dotProduct (X i) x ≤ rhs := by
      intro i
      have hfalse := List.find?_eq_none.mp hfind i (List.mem_finRange i)
      by_contra hgt
      push Not at hgt
      simp [hgt] at hfalse
    constructor
    · intro ha i
      subst ha
      simp only [rowStepSet, true_or, ↓reduceIte, Set.mem_ofPred_eq]
      exact hall i
    · intro hmem
      ext
      dsimp only
      by_contra hne
      have ha_pos : 1 ≤ a.val := by omega
      let idx : Fin N := ⟨a.val - 1, by omega⟩
      have hidx := hmem idx
      have hnot : ¬ (a.val = 0 ∨ idx.val + 1 < a.val) := by dsimp [idx]; omega
      have heq : idx.val + 1 = a.val := by dsimp [idx]; omega
      simp only [rowStepSet, hnot, ↓reduceIte] at hidx
      simp only [heq, ↓reduceIte, Set.mem_ofPred_eq] at hidx
      linarith [hall idx]
  | some k =>
    have hk_gt : rhs < dotProduct (X k) x := by
      have hdec := List.find?_some hfind
      exact of_decide_eq_true hdec
    have hlt_le : ∀ i : Fin N, i.val < k.val → dotProduct (X i) x ≤ rhs := by
      intro i hi
      by_contra hgt
      push Not at hgt
      have hpos : (List.finRange N).find? (fun j => decide (rhs < dotProduct (X j) x)) = some k := hfind
      -- Using `List.find?_eq_some_iff_getElem`
      rw [List.find?_eq_some_iff_getElem] at hpos
      rcases hpos with ⟨_, idx_k, hidx_lt, hget_k, hbefore⟩
      have hidx_eq : idx_k = k.val := by
        have := congrArg Fin.val hget_k
        simpa using this
      have hi_lt : i.val < idx_k := by omega
      have hfalse := hbefore i.val hi_lt
      have hget_i : (List.finRange N)[i.val]'(by simp) = i := Fin.ext (by simp)
      rw [hget_i] at hfalse
      simp [hgt] at hfalse
    constructor
    · intro ha i
      subst ha
      by_cases hil : i.val < k.val
      · have hc : k.val + 1 = 0 ∨ i.val + 1 < k.val + 1 := Or.inr (by omega)
        simp only [rowStepSet, hc, ↓reduceIte, Set.mem_ofPred_eq]
        exact hlt_le i hil
      · by_cases hieq : i.val = k.val
        · have hc1 : ¬ (k.val + 1 = 0 ∨ i.val + 1 < k.val + 1) := by omega
          have hc2 : i.val + 1 = k.val + 1 := by omega
          simp only [rowStepSet, hc1, ↓reduceIte]
          simp only [hc2, ↓reduceIte, Set.mem_ofPred_eq]
          have : i = k := Fin.ext hieq
          rwa [this]
        · have hc1 : ¬ (k.val + 1 = 0 ∨ i.val + 1 < k.val + 1) := by omega
          have hc2 : ¬ (i.val + 1 = k.val + 1) := by omega
          simp only [rowStepSet, hc1, hc2, ↓reduceIte, Set.mem_univ]
    · intro hmem
      ext
      dsimp only
      by_cases ha0 : a.val = 0
      · exfalso
        have hkmem := hmem k
        simp only [rowStepSet, ha0, true_or, ↓reduceIte, Set.mem_ofPred_eq] at hkmem
        linarith
      · by_cases hlt : k.val + 1 < a.val
        · exfalso
          have hkmem := hmem k
          have hc : a.val = 0 ∨ k.val + 1 < a.val := Or.inr hlt
          simp only [rowStepSet, hc, ↓reduceIte, Set.mem_ofPred_eq] at hkmem
          linarith
        · by_cases hgt : a.val < k.val + 1
          · exfalso
            let idx : Fin N := ⟨a.val - 1, by omega⟩
            have hidx := hmem idx
            have hc1 : ¬ (a.val = 0 ∨ idx.val + 1 < a.val) := by dsimp [idx]; omega
            have hc2 : idx.val + 1 = a.val := by dsimp [idx]; omega
            simp only [rowStepSet, hc1, ↓reduceIte] at hidx
            simp only [hc2, ↓reduceIte, Set.mem_ofPred_eq] at hidx
            linarith [hlt_le idx (by dsimp [idx]; omega)]
          · omega

lemma firstViolating_eq_zero_iff {n N : ℕ} (X : Fin N → Fin n → ℝ)
    (x : Fin n → ℝ) (rhs : ℝ) :
    firstViolating X x rhs = ⟨0, Nat.zero_lt_succ N⟩ ↔
      ∀ i : Fin N, dotProduct (X i) x ≤ rhs := by
  rw [firstViolating_eq_iff_rowStepSet]
  simp [rowStepSet]

theorem in_twoBlockPolytope_iff_twoBlockOracle {n N : ℕ}
    (X Y : Fin N → Fin n → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    (x, t) ∈ twoBlockPolytope X Y ↔
      twoBlockOracle X Y x t = (⟨0, Nat.zero_lt_succ N⟩, ⟨0, Nat.zero_lt_succ N⟩) := by
  unfold twoBlockPolytope twoBlockOracle
  simp only [Set.mem_ofPred_eq, Prod.mk.injEq, firstViolating_eq_zero_iff]

theorem in_singleBlockPolytope_iff_firstViolating {n N : ℕ}
    (X : Fin N → Fin n → ℝ) (x : Fin n → ℝ) :
    x ∈ singleBlockPolytope X ↔ firstViolating X x 1 = ⟨0, Nat.zero_lt_succ N⟩ := by
  unfold singleBlockPolytope
  simp only [Set.mem_ofPred_eq, firstViolating_eq_zero_iff]

lemma padRowOracle_evalOut {n N : ℕ} {α : Type} (out : α) :
    ∀ (q : ℕ) (X Y : Fin N → Fin n → ℝ),
      (padRowOracle (n := n) (N := N) out q).evalOut X Y = out
  | 0, _, _ => rfl
  | q + 1, X, Y => by
    unfold RowOracleAlg.evalOut padRowOracle RowOracleAlg.evalTranscript RowOracleAlg.outOfLeaf
    simp only [Fin.tail_cons]
    exact padRowOracle_evalOut out q X Y

lemma padSingleRowOracle_evalOut {n N : ℕ} {α : Type} (out : α) :
    ∀ (q : ℕ) (X : Fin N → Fin n → ℝ),
      (padSingleRowOracle (n := n) (N := N) out q).evalOut X = out
  | 0, _ => rfl
  | q + 1, X => by
    unfold SingleRowOracleAlg.evalOut padSingleRowOracle
      SingleRowOracleAlg.evalTranscript SingleRowOracleAlg.outOfLeaf
    simp only [Fin.tail_cons]
    exact padSingleRowOracle_evalOut out q X

theorem compileMembershipToRow_evalOut {n N : ℕ} {α : Type} :
    ∀ (q : ℕ) (alg : MembershipAlg (n + 1) α) (hq : alg.depth ≤ q)
      (X Y : Fin N → Fin n → ℝ),
      (compileMembershipToRow q alg hq).evalOut X Y = (alg.run (twoBlockPolytopeVec X Y)).1
  | q, .done out, _, X, Y => by
    simp [compileMembershipToRow, MembershipAlg.run, padRowOracle_evalOut]
  | 0, .query _ _, hq, _, _ => absurd hq (by simp [MembershipAlg.depth])
  | q + 1, .query y next, hq, X, Y => by
    classical
    unfold compileMembershipToRow RowOracleAlg.evalOut RowOracleAlg.evalTranscript
      RowOracleAlg.outOfLeaf MembershipAlg.run
    simp only [Fin.cons_zero, Fin.tail_cons]
    have hiff : y ∈ twoBlockPolytopeVec X Y ↔
        (twoBlockOracle X Y (vecToPair y).1 (vecToPair y).2).1.val = 0 ∧
        (twoBlockOracle X Y (vecToPair y).1 (vecToPair y).2).2.val = 0 := by
      change vecToPair y ∈ twoBlockPolytope X Y ↔ _
      rw [show vecToPair y = ((vecToPair y).1, (vecToPair y).2) from rfl,
        in_twoBlockPolytope_iff_twoBlockOracle, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
    have hb : decide ((twoBlockOracle X Y (vecToPair y).1 (vecToPair y).2).1.val = 0 ∧
        (twoBlockOracle X Y (vecToPair y).1 (vecToPair y).2).2.val = 0) =
        @decide (y ∈ twoBlockPolytopeVec X Y) (Classical.propDecidable _) := by
      simp only [hiff]
    change (compileMembershipToRow q (next _) _).evalOut X Y = _
    rw [compileMembershipToRow_evalOut q (next _) _ X Y, hb]

theorem compileSingleMembershipToRow_evalOut {n N : ℕ} {α : Type} :
    ∀ (q : ℕ) (alg : MembershipAlg n α) (hq : alg.depth ≤ q)
      (X : Fin N → Fin n → ℝ),
      (compileSingleMembershipToRow q alg hq).evalOut X = (alg.run (singleBlockPolytope X)).1
  | q, .done out, _, X => by
    simp [compileSingleMembershipToRow, MembershipAlg.run, padSingleRowOracle_evalOut]
  | 0, .query _ _, hq, _ => absurd hq (by simp [MembershipAlg.depth])
  | q + 1, .query x next, hq, X => by
    classical
    unfold compileSingleMembershipToRow SingleRowOracleAlg.evalOut
      SingleRowOracleAlg.evalTranscript SingleRowOracleAlg.outOfLeaf MembershipAlg.run
    simp only [Fin.cons_zero, Fin.tail_cons]
    have hiff : x ∈ singleBlockPolytope X ↔ (firstViolating X x 1).val = 0 := by
      rw [in_singleBlockPolytope_iff_firstViolating, Fin.ext_iff]
    have hb : decide ((firstViolating X x 1).val = 0) =
        @decide (x ∈ singleBlockPolytope X) (Classical.propDecidable _) := by
      simp only [hiff]
    change (compileSingleMembershipToRow q (next _) _).evalOut X = _
    rw [compileSingleMembershipToRow_evalOut q (next _) _ X, hb]

theorem capMembershipAlg_depth {D : ℕ} {α : Type} (d : α) :
    ∀ (q : ℕ) (alg : MembershipAlg D α), (capMembershipAlg d q alg).depth ≤ q
  | q, .done _ => by cases q <;> exact Nat.zero_le _
  | 0, .query _ _ => le_refl 0
  | q + 1, .query _ next => by
    simp only [capMembershipAlg, MembershipAlg.depth]
    have h1 := capMembershipAlg_depth d q (next true)
    have h2 := capMembershipAlg_depth d q (next false)
    omega

theorem capMembershipAlg_run_eq {D : ℕ} {α : Type} (d : α) :
    ∀ (q : ℕ) (alg : MembershipAlg D α) (K : Set (Fin D → ℝ)),
      alg.queryCount K ≤ q → (capMembershipAlg d q alg).run K = alg.run K
  | q, .done _, _, _ => by cases q <;> rfl
  | 0, .query x next, K, hq => by
    exfalso
    simp [MembershipAlg.queryCount, MembershipAlg.run] at hq
  | q + 1, .query x next, K, hq => by
    classical
    simp only [MembershipAlg.queryCount, MembershipAlg.run, List.length_cons] at hq
    unfold capMembershipAlg MembershipAlg.run
    dsimp only
    rw [capMembershipAlg_run_eq d q (next _) K (by unfold MembershipAlg.queryCount; omega)]

/-! ### Lemma 4.1 (`lem:cond-indep`): Borel Polyhedral Product-Leaf Factorization -/

lemma continuous_dotProduct_right {n : ℕ} (x : Fin n → ℝ) :
    Continuous (fun v : Fin n → ℝ => dotProduct v x) := by
  unfold dotProduct
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

lemma rowStepSet_measurable {n N : ℕ} (x : Fin n → ℝ) (rhs : ℝ)
    (a : Fin (N + 1)) (i : Fin N) :
    MeasurableSet (rowStepSet x rhs a i) := by
  unfold rowStepSet
  split_ifs
  · exact measurableSet_le (continuous_dotProduct_right x).measurable measurable_const
  · exact measurableSet_lt measurable_const (continuous_dotProduct_right x).measurable
  · exact MeasurableSet.univ

lemma leafRegionX_measurable {n N : ℕ} {α : Type} :
    ∀ {q : ℕ} (alg : RowOracleAlg n N α q) (ℓ : TwoBlockLeaf N q) (i : Fin N),
      MeasurableSet (leafRegionX alg ℓ i)
  | 0, .done _, _, _ => MeasurableSet.univ
  | _ + 1, .query x t next, ℓ, i =>
    (rowStepSet_measurable x (1 + t) (ℓ 0).1 i).inter
      (leafRegionX_measurable (next (ℓ 0)) (Fin.tail ℓ) i)

lemma leafRegionY_measurable {n N : ℕ} {α : Type} :
    ∀ {q : ℕ} (alg : RowOracleAlg n N α q) (ℓ : TwoBlockLeaf N q) (j : Fin N),
      MeasurableSet (leafRegionY alg ℓ j)
  | 0, .done _, _, _ => MeasurableSet.univ
  | _ + 1, .query x t next, ℓ, j =>
    (rowStepSet_measurable x (1 - t) (ℓ 0).2 j).inter
      (leafRegionY_measurable (next (ℓ 0)) (Fin.tail ℓ) j)

lemma singleLeafRegion_measurable {n N : ℕ} {α : Type} :
    ∀ {q : ℕ} (alg : SingleRowOracleAlg n N α q) (ℓ : SingleBlockLeaf N q) (i : Fin N),
      MeasurableSet (singleLeafRegion alg ℓ i)
  | 0, .done _, _, _ => MeasurableSet.univ
  | _ + 1, .query x next, ℓ, i =>
    (rowStepSet_measurable x 1 (ℓ 0) i).inter
      (singleLeafRegion_measurable (next (ℓ 0)) (Fin.tail ℓ) i)

theorem evalTranscript_eq_iff {n N : ℕ} {α : Type} :
    ∀ {q : ℕ} (alg : RowOracleAlg n N α q) (ℓ : TwoBlockLeaf N q)
      (X Y : Fin N → Fin n → ℝ),
      alg.evalTranscript X Y = ℓ ↔
        (∀ i : Fin N, X i ∈ leafRegionX alg ℓ i) ∧
        (∀ j : Fin N, Y j ∈ leafRegionY alg ℓ j)
  | 0, .done _, ℓ, _, _ => by
    constructor
    · intro _; exact ⟨fun _ => trivial, fun _ => trivial⟩
    · intro _; funext i; exact Fin.elim0 i
  | _ + 1, .query x t next, ℓ, X, Y => by
    constructor
    · intro heq
      have h0 : twoBlockOracle X Y x t = ℓ 0 := by
        have := congrFun heq 0; simpa [RowOracleAlg.evalTranscript] using this
      have htail : (next (ℓ 0)).evalTranscript X Y = Fin.tail ℓ := by
        rw [← h0]; funext k; have := congrFun heq k.succ; simpa [RowOracleAlg.evalTranscript, Fin.tail] using this
      have h1 : firstViolating X x (1 + t) = (ℓ 0).1 := congrArg Prod.fst h0
      have h2 : firstViolating Y x (1 - t) = (ℓ 0).2 := congrArg Prod.snd h0
      have hrec := (evalTranscript_eq_iff (next (ℓ 0)) (Fin.tail ℓ) X Y).mp htail
      exact ⟨fun i => ⟨(firstViolating_eq_iff_rowStepSet X x (1 + t) (ℓ 0).1).mp h1 i, hrec.1 i⟩,
             fun j => ⟨(firstViolating_eq_iff_rowStepSet Y x (1 - t) (ℓ 0).2).mp h2 j, hrec.2 j⟩⟩
    · rintro ⟨hX, hY⟩
      have h1 : firstViolating X x (1 + t) = (ℓ 0).1 :=
        (firstViolating_eq_iff_rowStepSet X x (1 + t) (ℓ 0).1).mpr (fun i => (hX i).1)
      have h2 : firstViolating Y x (1 - t) = (ℓ 0).2 :=
        (firstViolating_eq_iff_rowStepSet Y x (1 - t) (ℓ 0).2).mpr (fun j => (hY j).1)
      have h0 : twoBlockOracle X Y x t = ℓ 0 := Prod.ext h1 h2
      have htail : (next (ℓ 0)).evalTranscript X Y = Fin.tail ℓ :=
        (evalTranscript_eq_iff (next (ℓ 0)) (Fin.tail ℓ) X Y).mpr
          ⟨fun i => (hX i).2, fun j => (hY j).2⟩
      change Fin.cons (twoBlockOracle X Y x t) ((next (twoBlockOracle X Y x t)).evalTranscript X Y) = ℓ
      rw [h0, htail]
      exact Fin.cons_self_tail ℓ

theorem singleEvalTranscript_eq_iff {n N : ℕ} {α : Type} :
    ∀ {q : ℕ} (alg : SingleRowOracleAlg n N α q) (ℓ : SingleBlockLeaf N q)
      (X : Fin N → Fin n → ℝ),
      alg.evalTranscript X = ℓ ↔ ∀ i : Fin N, X i ∈ singleLeafRegion alg ℓ i
  | 0, .done _, ℓ, _ => by
    constructor
    · intro _ _; trivial
    · intro _; funext i; exact Fin.elim0 i
  | _ + 1, .query x next, ℓ, X => by
    constructor
    · intro heq
      have h0 : firstViolating X x 1 = ℓ 0 := by
        have := congrFun heq 0; simpa [SingleRowOracleAlg.evalTranscript] using this
      have htail : (next (ℓ 0)).evalTranscript X = Fin.tail ℓ := by
        rw [← h0]; funext k; have := congrFun heq k.succ; simpa [SingleRowOracleAlg.evalTranscript, Fin.tail] using this
      have hrec := (singleEvalTranscript_eq_iff (next (ℓ 0)) (Fin.tail ℓ) X).mp htail
      exact fun i => ⟨(firstViolating_eq_iff_rowStepSet X x 1 (ℓ 0)).mp h0 i, hrec i⟩
    · intro hX
      have h0 : firstViolating X x 1 = ℓ 0 :=
        (firstViolating_eq_iff_rowStepSet X x 1 (ℓ 0)).mpr (fun i => (hX i).1)
      have htail : (next (ℓ 0)).evalTranscript X = Fin.tail ℓ :=
        (singleEvalTranscript_eq_iff (next (ℓ 0)) (Fin.tail ℓ) X).mpr (fun i => (hX i).2)
      change Fin.cons (firstViolating X x 1) ((next (firstViolating X x 1)).evalTranscript X) = ℓ
      rw [h0, htail]
      exact Fin.cons_self_tail ℓ

lemma measurable_shiftedRows_eval {n N : ℕ} (lam : ℝ) (i : Fin N) :
    Measurable (fun bs : BlockState n N => shiftedRows lam bs i) := by
  unfold shiftedRows
  exact ((measurable_pi_apply i).comp measurable_snd).add (measurable_fst.const_smul lam)

lemma blockLeafEvent_measurable {n N : ℕ} (lam : ℝ)
    (reg : Fin N → Set (Fin n → ℝ)) (hreg : ∀ i, MeasurableSet (reg i)) :
    MeasurableSet (blockLeafEvent lam reg) := by
  have heq : blockLeafEvent lam reg = ⋂ i : Fin N, (fun bs => shiftedRows lam bs i) ⁻¹' reg i := by
    ext bs; simp [blockLeafEvent]
  rw [heq]
  exact MeasurableSet.iInter fun i => (measurable_shiftedRows_eval lam i) (hreg i)

lemma twoBlockLeafEvent_eq_prod {n N q : ℕ} {α : Type} (lam : ℝ)
    (alg : RowOracleAlg n N α q) (ℓ : TwoBlockLeaf N q) :
    twoBlockLeafEvent lam alg ℓ =
      blockLeafEvent lam (leafRegionX alg ℓ) ×ˢ blockLeafEvent lam (leafRegionY alg ℓ) := by
  ext st
  simp only [twoBlockLeafEvent, Set.mem_ofPred_eq, Set.mem_prod, blockLeafEvent]
  exact evalTranscript_eq_iff alg ℓ (shiftedRows lam st.1) (shiftedRows lam st.2)

lemma twoBlockLeafEvent_measurable {n N q : ℕ} {α : Type} (lam : ℝ)
    (alg : RowOracleAlg n N α q) (ℓ : TwoBlockLeaf N q) :
    MeasurableSet (twoBlockLeafEvent lam alg ℓ) := by
  rw [twoBlockLeafEvent_eq_prod]
  exact (blockLeafEvent_measurable lam _ (leafRegionX_measurable alg ℓ)).prod
    (blockLeafEvent_measurable lam _ (leafRegionY_measurable alg ℓ))

lemma twoBlockLeafEvent_pairwiseDisjoint {n N q : ℕ} {α : Type} (lam : ℝ)
    (alg : RowOracleAlg n N α q) :
    Pairwise (fun ℓ₁ ℓ₂ => Disjoint (twoBlockLeafEvent lam alg ℓ₁) (twoBlockLeafEvent lam alg ℓ₂)) := by
  intro ℓ₁ ℓ₂ hne
  rw [Set.disjoint_left]
  intro st h1 h2
  exact hne (h1.symm.trans h2)

lemma twoBlockLeafEvent_iUnion_univ {n N q : ℕ} {α : Type} (lam : ℝ)
    (alg : RowOracleAlg n N α q) :
    (⋃ ℓ : TwoBlockLeaf N q, twoBlockLeafEvent lam alg ℓ) = Set.univ := by
  ext st
  simp only [Set.mem_iUnion, twoBlockLeafEvent, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact ⟨alg.evalTranscript (shiftedRows lam st.1) (shiftedRows lam st.2), rfl⟩

lemma singleBlockLeafEvent_pairwiseDisjoint {n N q : ℕ} {α : Type} (lam : ℝ)
    (alg : SingleRowOracleAlg n N α q) :
    Pairwise (fun ℓ₁ ℓ₂ =>
      Disjoint (blockLeafEvent lam (singleLeafRegion alg ℓ₁))
               (blockLeafEvent lam (singleLeafRegion alg ℓ₂))) := by
  intro ℓ₁ ℓ₂ hne
  rw [Set.disjoint_left]
  intro bs h1 h2
  have e1 := (singleEvalTranscript_eq_iff alg ℓ₁ (shiftedRows lam bs)).mpr h1
  have e2 := (singleEvalTranscript_eq_iff alg ℓ₂ (shiftedRows lam bs)).mpr h2
  exact hne (e1.symm.trans e2)

lemma singleBlockLeafEvent_iUnion_univ {n N q : ℕ} {α : Type} (lam : ℝ)
    (alg : SingleRowOracleAlg n N α q) :
    (⋃ ℓ : SingleBlockLeaf N q, blockLeafEvent lam (singleLeafRegion alg ℓ)) = Set.univ := by
  ext bs
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨alg.evalTranscript (shiftedRows lam bs),
    (singleEvalTranscript_eq_iff alg _ (shiftedRows lam bs)).mp rfl⟩

lemma rowsMeasure_pi_eq_prod {n N : ℕ} (lam : ℝ)
    (reg : Fin N → Set (Fin n → ℝ)) (_hreg : ∀ i : Fin N, MeasurableSet (reg i))
    (G : Fin n → ℝ) :
    rowsMeasure n N {Z | ∀ i : Fin N, Z i + lam • G ∈ reg i} =
      ∏ i : Fin N, stdVecMeasure n ((fun z => z + lam • G) ⁻¹' reg i) := by
  have hset : {Z : Fin N → Fin n → ℝ | ∀ i : Fin N, Z i + lam • G ∈ reg i} =
      Set.univ.pi (fun i => (fun z => z + lam • G) ⁻¹' reg i) := by
    ext Z; simp [Set.mem_pi]
  rw [hset]
  unfold rowsMeasure
  exact Measure.pi_pi _ _

lemma twoBlockMeasure_leaf_eq_mul {n N q : ℕ} {α : Type} (lam : ℝ)
    (alg : RowOracleAlg n N α q) (ℓ : TwoBlockLeaf N q) :
    twoBlockMeasure n N (twoBlockLeafEvent lam alg ℓ) =
      singleBlockMeasure n N (blockLeafEvent lam (leafRegionX alg ℓ)) *
      singleBlockMeasure n N (blockLeafEvent lam (leafRegionY alg ℓ)) := by
  rw [twoBlockLeafEvent_eq_prod]
  unfold twoBlockMeasure
  exact Measure.prod_prod _ _

lemma twoBlockMeasure_restrict_leaf {n N q : ℕ} {α : Type} (lam : ℝ)
    (alg : RowOracleAlg n N α q) (ℓ : TwoBlockLeaf N q) :
    (twoBlockMeasure n N).restrict (twoBlockLeafEvent lam alg ℓ) =
      ((singleBlockMeasure n N).restrict (blockLeafEvent lam (leafRegionX alg ℓ))).prod
        ((singleBlockMeasure n N).restrict (blockLeafEvent lam (leafRegionY alg ℓ))) := by
  rw [twoBlockLeafEvent_eq_prod]
  unfold twoBlockMeasure
  exact (Measure.prod_restrict _ _).symm

end SuperquadVolLB
