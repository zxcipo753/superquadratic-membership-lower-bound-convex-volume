module

public import SuperquadVolLB.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# SuperquadVolLB.SpecDefs

Additional pure specification objects and genuinely computable rational (`ℚ`) routines
for `SuperquadVolLB`.

**Pure-Specification Import Firewall**: This module imports ONLY `SuperquadVolLB.Defs`
and Mathlib (zero proof modules). Every registered executable rational routine defined here
is verified present in the Lean environment (`env.contains`), satisfies
`Lean.isNoncomputable == false`, passes concrete `#eval` assertions, and has its specified
properties proved in `SuperquadVolLB.ExecutableProofs`.
-/

namespace SuperquadVolLB.SpecDefs

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory SuperquadVolLB

/-! ### 1. Exact Geometric Events, Clipped Radial Function & Inverse Statistic -/

/-- Norm-bound event `E_norm`: `‖G‖, ‖H‖, ‖Z_i‖, ‖W_j‖ ≤ 2√n`. -/
def EventNorm {n N : ℕ} (st : TwoBlockState n N) : Prop :=
  eucNorm st.1.1 ≤ 2 * Real.sqrt (n : ℝ) ∧
  eucNorm st.2.1 ≤ 2 * Real.sqrt (n : ℝ) ∧
  (∀ i : Fin N, eucNorm (st.1.2 i) ≤ 2 * Real.sqrt (n : ℝ)) ∧
  (∀ j : Fin N, eucNorm (st.2.2 j) ≤ 2 * Real.sqrt (n : ℝ))

/-- Lower-support event `E_sup(a)`: `min_{‖u‖=1} max_i Z_i ⬝ᵥ u ≥ a` and same for `W`. -/
def EventSup {n N : ℕ} (hN : 0 < N) (a : ℝ) (st : TwoBlockState n N) : Prop :=
  (∀ u : Fin n → ℝ, eucNorm u = 1 → a ≤ supportMax hN st.1.2 u) ∧
  (∀ u : Fin n → ℝ, eucNorm u = 1 → a ≤ supportMax hN st.2.2 u)

/-- Single-block norm + shift-magnitude + lower-support event `E_rnd` (Section 5). -/
def EventRnd {n N : ℕ} (hN : 0 < N) (a : ℝ) (bs : BlockState n N) : Prop :=
  (9 / 10 : ℝ) * Real.sqrt (n : ℝ) ≤ eucNorm bs.1 ∧
  eucNorm bs.1 ≤ (11 / 10 : ℝ) * Real.sqrt (n : ℝ) ∧
  (∀ i : Fin N, eucNorm (bs.2 i) ≤ 2 * Real.sqrt (n : ℝ)) ∧
  (∀ u : Fin n → ℝ, eucNorm u = 1 → a ≤ supportMax hN bs.2 u)

/-- Exact shifted-ellipsoid radial weight `φ_s(z) = z^(-n) * (1 - s / z^2)^(-(n+1)/2)`
appearing in Lemma 3.1 (`eq:F-def`). -/
noncomputable def ellipsoidWeight (n : ℕ) (s z : ℝ) : ℝ :=
  z ^ (-(n : ℝ)) * (1 - s / z ^ 2) ^ (-((n + 1 : ℝ) / 2))

/-- Candidate shifted-ellipsoid mean formula `m_z = -ξ / (z² - r²)` (Section 5, Lemma 5.1;
geometric/uniform-body interpretation requires `z > ‖ξ‖` and remains analytic). -/
noncomputable def ellipsoidMean {n : ℕ} (z : ℝ) (xi : Fin n → ℝ) : Fin n → ℝ :=
  (-(1 / (z ^ 2 - sqNorm xi))) • xi

/-- Candidate shifted-ellipsoid covariance matrix formula
`C_z = ((I_n - ξ ξᵀ / z²)⁻¹) / ((n + 2)(z² - r²))`
(using the Woodbury inverse `(I_n - w wᵀ)⁻¹ = I_n + (1 - ‖w‖²)⁻¹ w wᵀ`; geometric/uniform-body
interpretation requires `z > ‖ξ‖` and identifying `C_z` with the uniform covariance remains
analytic). -/
noncomputable def ellipsoidCov {n : ℕ} (z : ℝ) (xi : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let r2 := sqNorm xi
  let c := (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * (z ^ 2 - r2))
  c • ((1 : Matrix (Fin n) (Fin n) ℝ) + (1 / (z ^ 2 - r2)) • outerProd xi xi)

/-- Inverse squared-norm statistic `Ψ(Vhat) ∈ [0, 16n]` (Proposition 3.3): given any
strictly increasing continuous function `f : ℝ → ℝ` on `[0, 16n]` and normalization
constant `alpha > 0` (`alpha = 2 v_n / (n + 1)`), projects `log (Vhat / alpha)` onto
`[f 0, f (16n)]` and returns its unique preimage in `[0, 16n]` (or `0` when `Vhat ≤ 0`). -/
noncomputable def volumeToNormStat (n : ℕ) (alpha : ℝ) (f : ℝ → ℝ) (Vhat : ℝ) : ℝ :=
  open Classical in
  if 0 < Vhat then
    let y := max (f 0) (min (f (16 * (n : ℝ))) (Real.log (Vhat / alpha)))
    if h : ∃ z ∈ Set.Icc (0 : ℝ) (16 * (n : ℝ)), f z = y then Classical.choose h else 0
  else 0

/-! ### 2. Query Capping, Median Amplification & Randomized Adaptive Policies -/

/-- Hard-cap any deterministic `MembershipAlg D α` to at most `q` queries, returning
`defaultOut` on any branch that attempts a `(q + 1)`-st query. -/
def capMembershipAlg {D : ℕ} {α : Type} (defaultOut : α) :
    ℕ → MembershipAlg D α → MembershipAlg D α
  | _, .done out => .done out
  | 0, .query _ _ => .done defaultOut
  | q + 1, .query x next => .query x (fun b => capMembershipAlg defaultOut q (next b))

/-- Positive constant `c_0 > 0` exported in the conditional squared-norm recovery bound
`thmVolumeAmplificationAndQueryLBStmt`:
`c_0 = 1 / (4 * 65536 * 255 * 32 * 1024 * 202 * 101 * 6)` (> 0). -/
noncomputable def thm1UniversalConst : ℝ :=
  (1 : ℝ) / (4 * 65536 * 255 * 32 * 1024 * 202 * 101 * 6)

/-- Positive constant `c_1 > 0` exported in the conditional cubic direction-recovery bound
`thmRoundingCubicLBStmt`: `c_1 = 1 / (6 * 128 * 32 * 202 * 101 * 2)` (> 0). -/
noncomputable def thm2UniversalConst : ℝ :=
  (1 : ℝ) / (6 * 128 * 32 * 202 * 101 * 2)

/-- Randomized adaptive membership-query policy on `ℝ^D` indexed by a finite discrete
random-seed distribution `(Seed, weight)` (`weight ω ≥ 0`, `∑ ω, weight ω = 1`), where
expectations and failure probabilities are finite sums over `Seed` (state-level measurability
of any event is proved separately where needed). -/
structure FiniteRandMembershipAlg (D : ℕ) (α : Type) where
  Seed : Type
  instFintype : Fintype Seed
  instDecEq : DecidableEq Seed
  weight : Seed → ℝ
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  weight_sum_one : ∑ ω : Seed, weight ω = 1
  policy : Seed → MembershipAlg D α

attribute [instance] FiniteRandMembershipAlg.instFintype FiniteRandMembershipAlg.instDecEq

/-- Expected number of membership queries made by a randomized algorithm on body `K`. -/
noncomputable def FiniteRandMembershipAlg.expectedQueries {D : ℕ} {α : Type}
    (R : FiniteRandMembershipAlg D α) (K : Set (Fin D → ℝ)) : ℝ :=
  ∑ ω : R.Seed, R.weight ω * ((R.policy ω).queryCount K : ℝ)

/-- Failure probability of a randomized algorithm on body `K` against predicate `good`. -/
noncomputable def FiniteRandMembershipAlg.failProb {D : ℕ} {α : Type}
    (R : FiniteRandMembershipAlg D α) (K : Set (Fin D → ℝ)) (good : α → Prop) : ℝ :=
  open Classical in
  ∑ ω : R.Seed, if good ((R.policy ω).run K).1 then 0 else R.weight ω

/-- Hard-capped version of a randomized membership algorithm (each seed capped to `q` queries). -/
def FiniteRandMembershipAlg.cap {D : ℕ} {α : Type} (defaultOut : α) (q : ℕ)
    (R : FiniteRandMembershipAlg D α) : FiniteRandMembershipAlg D α where
  Seed := R.Seed
  instFintype := R.instFintype
  instDecEq := R.instDecEq
  weight := R.weight
  weight_nonneg := R.weight_nonneg
  weight_sum_one := R.weight_sum_one
  policy := fun ω => capMembershipAlg defaultOut q (R.policy ω)

/-- Auxiliary median definition on a list of real numbers (not connected to an independent
255-run amplification theorem inside `SpecGate`; kept as a helper definition). -/
noncomputable def medianReal (xs : List ℝ) : ℝ :=
  open Classical in
  let sorted := xs.mergeSort (fun a b => decide (a ≤ b))
  (sorted[xs.length / 2]?).getD 0

/-! ### 3. Section 6: Finite Discrete KL Divergence & Annealed Overlap Helpers -/

/-- Discrete scalar term `p * log (p / q)` with `0` for `p ≤ 0`.
Mathematical interpretation as a KL summand requires `0 < q` whenever `0 < p`
(enforced by the strict positivity hypotheses of `lemKLToolsStmt`). -/
noncomputable def klTerm (p q : ℝ) : ℝ :=
  if p ≤ 0 then 0 else p * Real.log (p / q)

/-- Discrete KL divergence `D_KL(p ‖ q) = ∑ i, p i * log (p i / q i)` on a `Fintype`. -/
noncomputable def finKL {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i : ι, klTerm (p i) (q i)

/-! ### 4. Genuinely Computable Rational (`ℚ`) Routines (`Lean.isNoncomputable == false`) -/

/-- Exact rational dot product on `Fin n → ℚ`. -/
def dotQ {n : ℕ} (u v : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, u i * v i

/-- Exact rational squared Euclidean norm on `Fin n → ℚ`. -/
def sqNormQ {n : ℕ} (u : Fin n → ℚ) : ℚ :=
  dotQ u u

/-- Exact computable rational first-violating-row oracle (`Fin (N + 1)`). -/
def firstViolatingQ {n N : ℕ} (X : Fin N → Fin n → ℚ)
    (x : Fin n → ℚ) (rhs : ℚ) : Fin (N + 1) :=
  match (List.finRange N).find? (fun i => decide (rhs < dotQ (X i) x)) with
  | none => ⟨0, Nat.zero_lt_succ N⟩
  | some i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Exact computable rational two-block strengthened oracle. -/
def twoBlockOracleQ {n N : ℕ} (X Y : Fin N → Fin n → ℚ)
    (x : Fin n → ℚ) (t : ℚ) : Fin (N + 1) × Fin (N + 1) :=
  (firstViolatingQ X x (1 + t), firstViolatingQ Y x (1 - t))

/-- Exact computable rational membership test for the two-block polytope. -/
def inTwoBlockQ {n N : ℕ} (X Y : Fin N → Fin n → ℚ) (y : Fin (n + 1) → ℚ) : Bool :=
  let x : Fin n → ℚ := Fin.init y
  let t : ℚ := y (Fin.last n)
  (List.finRange N).all (fun i => decide (dotQ (X i) x ≤ 1 + t)) &&
  (List.finRange N).all (fun j => decide (dotQ (Y j) x ≤ 1 - t))

/-- Computable rational adaptive membership decision tree. -/
inductive MembershipAlgQ (D : ℕ) (α : Type) where
  | done (out : α) : MembershipAlgQ D α
  | query (x : Fin D → ℚ) (next : Bool → MembershipAlgQ D α) : MembershipAlgQ D α

/-- Computable depth of `MembershipAlgQ`. -/
def MembershipAlgQ.depth {D : ℕ} {α : Type} : MembershipAlgQ D α → ℕ
  | .done _ => 0
  | .query _ next => 1 + max (next true).depth (next false).depth

/-- Computable execution of `MembershipAlgQ` on a rational two-block polytope `(X, Y)`. -/
def evalMembershipQ {n N : ℕ} {α : Type} :
    MembershipAlgQ (n + 1) α → (Fin N → Fin n → ℚ) → (Fin N → Fin n → ℚ) →
      α × List (Fin (n + 1) → ℚ)
  | .done out, _, _ => (out, [])
  | .query y next, X, Y =>
    let ans := inTwoBlockQ X Y y
    let res := evalMembershipQ (next ans) X Y
    (res.1, y :: res.2)

/-- Computable rational fixed-depth `q`-query first-violating-row tree. -/
inductive RowOracleAlgQ (n N : ℕ) (α : Type) : ℕ → Type where
  | done (out : α) : RowOracleAlgQ n N α 0
  | query {q : ℕ} (x : Fin n → ℚ) (t : ℚ)
      (next : Fin (N + 1) × Fin (N + 1) → RowOracleAlgQ n N α q) :
      RowOracleAlgQ n N α (q + 1)

/-- Computable transcript evaluation of `RowOracleAlgQ`. -/
def evalRowTranscriptQ {n N : ℕ} {α : Type} :
    ∀ {q : ℕ}, RowOracleAlgQ n N α q → (Fin N → Fin n → ℚ) → (Fin N → Fin n → ℚ) →
      TwoBlockLeaf N q
  | 0, .done _, _, _ => Fin.elim0
  | _ + 1, .query x t next, X, Y =>
    let ab := twoBlockOracleQ X Y x t
    Fin.cons ab (evalRowTranscriptQ (next ab) X Y)

/-- Computable output extraction from transcript leaf. -/
def outOfLeafQ {n N : ℕ} {α : Type} :
    ∀ {q : ℕ}, RowOracleAlgQ n N α q → TwoBlockLeaf N q → α
  | 0, .done out, _ => out
  | _ + 1, .query _ _ next, ℓ => outOfLeafQ (next (ℓ 0)) (Fin.tail ℓ)

/-- Computable padding of a rational row-oracle tree. -/
def padRowOracleQ {n N : ℕ} {α : Type} (out : α) : ∀ q : ℕ, RowOracleAlgQ n N α q
  | 0 => .done out
  | q + 1 => .query 0 0 (fun _ => padRowOracleQ out q)

/-- Computable compiler from `MembershipAlgQ` to `RowOracleAlgQ`. -/
def compileMembershipToRowQ {n N : ℕ} {α : Type} :
    ∀ (q : ℕ) (alg : MembershipAlgQ (n + 1) α), alg.depth ≤ q → RowOracleAlgQ n N α q
  | q, .done out, _ => padRowOracleQ out q
  | 0, .query _ _, hq => absurd hq (by simp [MembershipAlgQ.depth])
  | q + 1, .query y next, hq =>
    .query (Fin.init y) (y (Fin.last n)) fun ab =>
      let b : Bool := decide (ab.1.val = 0 ∧ ab.2.val = 0)
      compileMembershipToRowQ q (next b) (by
        simp only [MembershipAlgQ.depth] at hq
        cases b <;> omega)

/-- Computable exact four-corner cancellation identity check on rational vectors:
`‖g1+h1‖² + ‖g2+h2‖² - ‖g1+h2‖² - ‖g2+h1‖² == 2 (g1 - g2) ⬝ᵥ (h1 - h2)`. -/
def fourCornerCheckQ {n : ℕ} (g1 g2 h1 h2 : Fin n → ℚ) : Bool :=
  let lhs := sqNormQ (g1 + h1) + sqNormQ (g2 + h2) - sqNormQ (g1 + h2) - sqNormQ (g2 + h1)
  let rhs := 2 * dotQ (g1 - g2) (h1 - h2)
  decide (lhs = rhs)

/-- Computable exact sixth-moment degree-4..6 SOS remainder check:
`15 x² + 6 x s + s² == (s + 3 x)² + 6 x²` and `≥ 0`. -/
def sixthMomentSOSQ (x s : ℚ) : Bool :=
  let rem := 15 * x ^ 2 + 6 * x * s + s ^ 2
  let sos := (s + 3 * x) ^ 2 + 6 * x ^ 2
  decide (rem = sos ∧ 0 ≤ rem)

/-- Computable exact rational certificate for the scalar margins appearing in Sections 3–5:
`4^510 * 65536^2 < 18^255`, `2 / 65536 < 1 / 6144`, `(202/180)^2 < 4/3`, and five Section 5
scalar margin inequalities. -/
def coreRationalCertificatesQ : Bool :=
  decide ((4 : ℕ) ^ 510 * 65536 ^ 2 < 18 ^ 255) &&
  decide ((2 : ℚ) / 65536 < 1 / 6144) &&
  decide (((202 : ℚ) / 180) ^ 2 < 4 / 3) &&
  decide ((44 : ℚ) / 10 * (202 / 180) < 51 / 10) &&
  decide ((12 : ℚ) / 10 + ((11 : ℚ) / 10) ^ 2 < 3) &&
  decide (((51 : ℚ) / 10) ^ 2 < 27) &&
  decide (((35 : ℚ) / 10) ^ 2 / 4 - 13 / 10 > 27 / 25) &&
  decide ((6 : ℚ) * (35 / 10 - 1 / 5 * (35 / 10)) ^ 2 > (3 / 2) * (1 + 1 / 5) ^ 2 * 6)

end SuperquadVolLB.SpecDefs
