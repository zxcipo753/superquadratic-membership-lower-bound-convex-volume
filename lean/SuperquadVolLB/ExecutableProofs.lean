module

public import SuperquadVolLB.Defs
public import SuperquadVolLB.SpecDefs
public import SuperquadVolLB.SpecGate
public import SuperquadVolLB.OracleModel

@[expose] public section

/-!
# SuperquadVolLB.ExecutableProofs

Soundness proofs for all genuinely computable (`Lean.isNoncomputable == false`) rational
(`ℚ`) oracle simulations, adaptive compiler equivalence, four-corner cancellation verifier,
sixth-moment SOS remainder verifier, and exact rational constant certificates defined in
`SuperquadVolLB.SpecDefs`.
-/

namespace SuperquadVolLB

open scoped BigOperators
open SuperquadVolLB.SpecDefs SuperquadVolLB.SpecGate

lemma firstViolatingQ_eq_zero_iff {n N : ℕ} (X : Fin N → Fin n → ℚ)
    (x : Fin n → ℚ) (rhs : ℚ) :
    firstViolatingQ X x rhs = ⟨0, Nat.zero_lt_succ N⟩ ↔
      ∀ i : Fin N, dotQ (X i) x ≤ rhs := by
  unfold firstViolatingQ
  cases hfind : (List.finRange N).find? (fun i => decide (rhs < dotQ (X i) x)) with
  | none =>
    simp only [true_iff]
    intro i
    have hnot := List.find?_eq_none.mp hfind i (List.mem_finRange i)
    simp only [decide_eq_true_eq, not_lt] at hnot
    exact hnot
  | some i =>
    have hmem := List.find?_some hfind
    simp only [decide_eq_true_eq] at hmem
    constructor
    · intro h
      have hv : i.val + 1 = 0 := congrArg Fin.val h
      omega
    · intro hall
      exact absurd hmem (not_lt.mpr (hall i))

theorem inTwoBlockQ_iff_twoBlockOracleQ {n N : ℕ}
    (X Y : Fin N → Fin n → ℚ) (y : Fin (n + 1) → ℚ) :
    inTwoBlockQ X Y y = true ↔
      twoBlockOracleQ X Y (Fin.init y) (y (Fin.last n)) =
        (⟨0, Nat.zero_lt_succ N⟩, ⟨0, Nat.zero_lt_succ N⟩) := by
  unfold inTwoBlockQ twoBlockOracleQ
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, Prod.mk.injEq, firstViolatingQ_eq_zero_iff]

lemma padRowOracleQ_evalOut {n N q : ℕ} {α : Type} (out : α)
    (X Y : Fin N → Fin n → ℚ) :
    outOfLeafQ (padRowOracleQ (n := n) (N := N) out q)
      (evalRowTranscriptQ (padRowOracleQ out q) X Y) = out := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [padRowOracleQ, evalRowTranscriptQ, outOfLeafQ, Fin.tail_cons]
    exact ih

theorem compileMembershipToRowQ_sound {n N q : ℕ} {α : Type}
    (alg : MembershipAlgQ (n + 1) α) (hq : alg.depth ≤ q)
    (X Y : Fin N → Fin n → ℚ) :
    let ralg := compileMembershipToRowQ q alg hq
    outOfLeafQ ralg (evalRowTranscriptQ ralg X Y) = (evalMembershipQ alg X Y).1 := by
  induction q generalizing alg with
  | zero =>
    cases alg with
    | done out => rfl
    | query y next => exact absurd hq (by simp [MembershipAlgQ.depth])
  | succ q ih =>
    cases alg with
    | done out =>
      simp only [compileMembershipToRowQ, evalMembershipQ]
      exact padRowOracleQ_evalOut out X Y
    | query y next =>
      simp only [compileMembershipToRowQ, evalRowTranscriptQ, outOfLeafQ, Fin.cons_zero,
        Fin.tail_cons, evalMembershipQ]
      have hb : decide ((twoBlockOracleQ X Y (Fin.init y) (y (Fin.last n))).1.val = 0 ∧
          (twoBlockOracleQ X Y (Fin.init y) (y (Fin.last n))).2.val = 0) =
          inTwoBlockQ X Y y := by
        apply Bool.eq_iff_iff.mpr
        rw [inTwoBlockQ_iff_twoBlockOracleQ]
        simp only [decide_eq_true_eq, Prod.ext_iff, Fin.ext_iff]
      have hrec := ih (next (decide ((twoBlockOracleQ X Y (Fin.init y) (y (Fin.last n))).1.val = 0 ∧
        (twoBlockOracleQ X Y (Fin.init y) (y (Fin.last n))).2.val = 0))) (by
        simp only [MembershipAlgQ.depth] at hq
        cases decide ((twoBlockOracleQ X Y (Fin.init y) (y (Fin.last n))).1.val = 0 ∧
          (twoBlockOracleQ X Y (Fin.init y) (y (Fin.last n))).2.val = 0) <;> omega)
      rw [hrec, hb]

theorem fourCornerCheckQ_sound {n : ℕ} (g1 g2 h1 h2 : Fin n → ℚ) :
    fourCornerCheckQ g1 g2 h1 h2 = true := by
  unfold fourCornerCheckQ sqNormQ dotQ
  simp only [decide_eq_true_eq, Pi.add_apply, Pi.sub_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem sixthMomentSOSQ_sound (x s : ℚ) :
    sixthMomentSOSQ x s = true := by
  unfold sixthMomentSOSQ
  simp only [decide_eq_true_eq]
  refine ⟨by ring, ?_⟩
  have h : 15 * x ^ 2 + 6 * x * s + s ^ 2 = (s + 3 * x) ^ 2 + 6 * x ^ 2 := by ring
  rw [h]
  positivity

theorem coreRationalCertificatesQ_sound : coreRationalCertificatesQ = true := by
  unfold coreRationalCertificatesQ
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- `4^510 * 65536^2 < 18^255`, proved algebraically without huge-integer kernel unfolding!
    -- Notice `4^510 = 16^255` and `18^255 / 16^255 = (9/8)^255`;
    -- `9^255 > 8^255 * 65536^2` since `9^15 > 8^15 * 5` and `5^17 > 65536^2`!
    have hstep : (8 : ℕ) ^ 15 * 5 < 9 ^ 15 := by norm_num
    have hpow : ((8 : ℕ) ^ 15 * 5) ^ 17 < (9 ^ 15) ^ 17 := Nat.pow_lt_pow_left hstep (by norm_num)
    have h5 : (65536 : ℕ) ^ 2 < 5 ^ 17 := by norm_num
    have hmul : (8 : ℕ) ^ 255 * 65536 ^ 2 < 9 ^ 255 := by
      calc (8 : ℕ) ^ 255 * 65536 ^ 2
          < (8 : ℕ) ^ 255 * 5 ^ 17 := Nat.mul_lt_mul_of_pos_left h5 (by positivity)
        _ = ((8 : ℕ) ^ 15 * 5) ^ 17 := by rw [mul_pow, ← pow_mul]
        _ < (9 ^ 15) ^ 17 := hpow
        _ = 9 ^ 255 := by rw [← pow_mul]
    calc (4 : ℕ) ^ 510 * 65536 ^ 2
        = 2 ^ 255 * (8 ^ 255 * 65536 ^ 2) := by
          have h1 : (4 : ℕ) ^ 510 = (2 * 8) ^ 255 := by
            rw [show (4 : ℕ) ^ 510 = (4 ^ 2) ^ 255 by rw [← pow_mul]]
            rfl
          rw [h1, mul_pow, mul_assoc]
      _ < 2 ^ 255 * 9 ^ 255 := Nat.mul_lt_mul_of_pos_left hmul (by positivity)
      _ = 18 ^ 255 := by rw [← mul_pow]; rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

lemma dotQ_cast {n : ℕ} (x y : Fin n → ℚ) :
    (dotQ x y : ℝ) = dotProduct (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) := by
  simp [dotQ, dotProduct]

lemma firstViolatingQ_cast {n N : ℕ} (X : Fin N → Fin n → ℚ) (x : Fin n → ℚ) (b : ℚ) :
    firstViolatingQ X x b =
      firstViolating (fun i j => (X i j : ℝ)) (fun j => (x j : ℝ)) (b : ℝ) := by
  classical
  unfold firstViolatingQ firstViolating
  have h : (fun i => decide (b < dotQ (X i) x)) =
      (fun i => decide ((b : ℝ) < dotProduct (fun j => (X i j : ℝ)) (fun j => (x j : ℝ)))) := by
    funext i
    simp only [← dotQ_cast, Rat.cast_lt]
  rw [h]
  cases (List.finRange N).find?
    (fun i => decide ((b : ℝ) < dotProduct ((fun i j => (X i j : ℝ)) i) (fun j => (x j : ℝ)))) <;>
    rfl

theorem inTwoBlockQ_iff_twoBlockPolytopeVec {n N : ℕ}
    (X Y : Fin N → Fin n → ℚ) (y : Fin (n + 1) → ℚ) :
    inTwoBlockQ X Y y = true ↔
      (fun i => (y i : ℝ)) ∈
        twoBlockPolytopeVec (fun i j => (X i j : ℝ)) (fun i j => (Y i j : ℝ)) := by
  rw [inTwoBlockQ_iff_twoBlockOracleQ]
  change _ ↔ (vecToPair (fun i => (y i : ℝ))) ∈ twoBlockPolytope _ _
  rw [in_twoBlockPolytope_iff_twoBlockOracle]
  unfold twoBlockOracleQ twoBlockOracle
  rw [firstViolatingQ_cast, firstViolatingQ_cast]
  simp only [vecToPair, Fin.init, Rat.cast_add, Rat.cast_sub, Rat.cast_one]
  rfl

/-- Master Part 7 theorem matching `SpecGate.computableOracleAndCertsSoundStmt`. -/
theorem computable_oracle_and_certs_sound : computableOracleAndCertsSoundStmt :=
  ⟨fun X Y y => inTwoBlockQ_iff_twoBlockOracleQ X Y y,
   fun alg hq X Y => compileMembershipToRowQ_sound alg hq X Y,
   fun g1 g2 h1 h2 => fourCornerCheckQ_sound g1 g2 h1 h2,
   fun x s => sixthMomentSOSQ_sound x s,
   fun X Y y => inTwoBlockQ_iff_twoBlockPolytopeVec X Y y,
   coreRationalCertificatesQ_sound⟩

end SuperquadVolLB
