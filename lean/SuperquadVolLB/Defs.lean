module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Matrix.Basic

@[expose] public section

/-!
# SuperquadVolLB.Defs

Pure mathematical definitions for *Superquadratic Membership Query Lower Bounds
for Convex Body Volume Estimation* (`v1.1.0`, `10.5281/zenodo.25541002`).

**Pure-Specification Import Firewall**: This module imports ONLY Mathlib (zero proof modules).
Defines Euclidean geometry, spectral eigenvalue deficits, two-block and single-block Gaussian
polar polytopes, genuine strategy-first adaptive membership and first-violating-row oracle
algorithms, the exact real multivariate Gaussian product probability measures, finite-leaf
conditional statistics, and the annealed hit-and-run sixth-moment potential.
-/

namespace SuperquadVolLB

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Euclidean Geometry & Spectral Matrix Deficits -/

/-- Squared Euclidean norm `‖x‖₂² = ∑ i, (x i)²` on `Fin n → ℝ`. -/
def sqNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i) ^ 2

/-- Euclidean norm `‖x‖₂ = √(∑ i, (x i)²)` on `Fin n → ℝ`. -/
noncomputable def eucNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (sqNorm x)

/-- Rank-one outer product `u vᵀ` as an `n × n` real matrix. -/
def outerProd {n : ℕ} (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => u i * v j

/-- Loewner positive semidefinite order `A ⪯ B` (`(B - A).PosSemidef`). -/
def LoewnerLE {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (B - A).PosSemidef

/-- Euclidean closed ball `{x : Fin n → ℝ | eucNorm x ≤ r}` of radius `r`. -/
def eucBall (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | eucNorm x ≤ r}

/-- Closed Euclidean ball in `(Fin n → ℝ) × ℝ` of radius `r`:
`{(x, t) | sqNorm x + t² ≤ r²}` (with `0 ≤ r`). -/
def eucBallProd (n : ℕ) (r : ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {p : (Fin n → ℝ) × ℝ | Real.sqrt (sqNorm p.1 + p.2 ^ 2) ≤ r}

/-- Convert `(x, t) ∈ (Fin n → ℝ) × ℝ` to a single vector in `Fin (n + 1) → ℝ`. -/
def pairToVec {n : ℕ} (p : (Fin n → ℝ) × ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc p.1 p.2

/-- Convert `y : Fin (n + 1) → ℝ` to `(Fin.init y, y (Fin.last n))`. -/
def vecToPair {n : ℕ} (y : Fin (n + 1) → ℝ) : (Fin n → ℝ) × ℝ :=
  (Fin.init y, y (Fin.last n))

/-- Spectral positive-part eigenvalue deficit `Δ(A) = tr((I_n - A)_+) = ∑ i, max(0, 1 - λ_i(A))`
for any symmetric (`IsHermitian`) matrix `A : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def psdDeficit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  open Classical in
  if hA : A.IsHermitian then ∑ i : Fin n, max 0 (1 - hA.eigenvalues i) else 0

/-- Spectral positive part `(I_n - A)_+ = U diag(max(0, 1 - λ_i)) Uᵀ` for Hermitian `A`. -/
noncomputable def psdDeficitMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  open Classical in
  if hA : A.IsHermitian then
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun i : Fin n => max 0 (1 - hA.eigenvalues i)) *
      (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))
  else 0

/-- Eigenvalue-clipped matrix `Ã = I_n - (I_n - A)_+ = U diag(min(1, λ_i)) Uᵀ`. -/
noncomputable def psdClipMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) - psdDeficitMat A

/-- Orthogonal projection `P_A` onto the span of eigenvectors of `A` with eigenvalues `< 1`. -/
noncomputable def psdLowProj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  open Classical in
  if hA : A.IsHermitian then
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun i : Fin n => if hA.eigenvalues i < 1 then (1 : ℝ) else 0) *
      (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))
  else 0

/-! ### 2. Two-Block and Single-Block Polytopes (Sections 2 and 5) -/

/-- Support function `h_X(x) = max_{i : Fin N} X_i ⬝ᵥ x` for nonempty row family `0 < N`. -/
noncomputable def supportMax {n N : ℕ} (hN : 0 < N)
    (X : Fin N → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i => dotProduct (X i) x)

/-- Two-block lifted polyhedron in `(Fin n → ℝ) × ℝ` (Section 2, two-block family):
`K = {(x, t) | ∀ i, X_i ⬝ᵥ x ≤ 1 + t ∧ ∀ j, Y_j ⬝ᵥ x ≤ 1 - t}`. -/
def twoBlockPolytope {n N : ℕ} (X Y : Fin N → Fin n → ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {p | (∀ i : Fin N, dotProduct (X i) p.1 ≤ 1 + p.2) ∧
       (∀ j : Fin N, dotProduct (Y j) p.1 ≤ 1 - p.2)}

/-- Same two-block lifted polyhedron in ambient `Fin (n + 1) → ℝ` (`D = n + 1`). -/
def twoBlockPolytopeVec {n N : ℕ} (X Y : Fin N → Fin n → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {y | vecToPair y ∈ twoBlockPolytope X Y}

/-- Single-block Gaussian polar polyhedron in `Fin n → ℝ` (Section 5):
`K = {x | ∀ i, X_i ⬝ᵥ x ≤ 1}`. -/
def singleBlockPolytope {n N : ℕ} (X : Fin N → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin N, dotProduct (X i) x ≤ 1}

/-- General two-block body generated by two support functions `hX, hY`:
`{(x, t) | hX x ≤ 1 + t ∧ hY x ≤ 1 - t}`. -/
def twoBlockBodyOfSupport {n : ℕ} (hX hY : (Fin n → ℝ) → ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {p | hX p.1 ≤ 1 + p.2 ∧ hY p.1 ≤ 1 - p.2}

/-- Unit sublevel set `B_h = {x | h x ≤ 1}` of a gauge `h`. -/
def gaugeBall {n : ℕ} (h : (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  {x | h x ≤ 1}

/-- Shifted ellipsoid `E_w = {y : Fin n → ℝ | ‖y‖₂ + w ⬝ᵥ y ≤ 1}` (Section 3, Lemma 3.1). -/
def shiftedEllipsoid {n : ℕ} (w : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | eucNorm y + dotProduct w y ≤ 1}

/-- Scaled shifted ellipsoid `E_{z,ξ} = {x : Fin n → ℝ | z * ‖x‖₂ + ξ ⬝ᵥ x ≤ 1}`. -/
def scaledEllipsoid {n : ℕ} (z : ℝ) (xi : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | z * eucNorm x + dotProduct xi x ≤ 1}

/-! ### 3. Genuine Strategy-First Adaptive Oracle Algorithms (Section 4) -/

/-- Genuine deterministic adaptive membership-query decision tree in `ℝ^D` returning `α`:
fixed prior to observing the convex body `K ⊆ ℝ^D`, with each query chosen purely from
prior Boolean membership replies. -/
inductive MembershipAlg (D : ℕ) (α : Type) where
  | done (out : α) : MembershipAlg D α
  | query (x : Fin D → ℝ) (next : Bool → MembershipAlg D α) : MembershipAlg D α

/-- Coupled execution of a membership algorithm on a target body `K ⊆ ℝ^D`, returning both
the output and the exact chronological list of queried points. -/
noncomputable def MembershipAlg.run {D : ℕ} {α : Type} :
    MembershipAlg D α → Set (Fin D → ℝ) → α × List (Fin D → ℝ)
  | .done out, _ => (out, [])
  | .query x next, K =>
    open Classical in
    let ans : Bool := decide (x ∈ K)
    let res := (next ans).run K
    (res.1, x :: res.2)

/-- Worst-case query depth of a `MembershipAlg`. -/
def MembershipAlg.depth {D : ℕ} {α : Type} : MembershipAlg D α → ℕ
  | .done _ => 0
  | .query _ next => 1 + max (next true).depth (next false).depth

/-- Exact number of membership queries made by `alg` on body `K`. -/
noncomputable def MembershipAlg.queryCount {D : ℕ} {α : Type}
    (alg : MembershipAlg D α) (K : Set (Fin D → ℝ)) : ℕ :=
  (alg.run K).2.length

/-- First-violating-row oracle (Section 4): returns `0` if `∀ i, X_i ⬝ᵥ x ≤ rhs`, else
returns `i.val + 1` for the LEAST index `i : Fin N` such that `X_i ⬝ᵥ x > rhs`. -/
noncomputable def firstViolating {n N : ℕ} (X : Fin N → Fin n → ℝ)
    (x : Fin n → ℝ) (rhs : ℝ) : Fin (N + 1) :=
  open Classical in
  match (List.finRange N).find? (fun i => decide (rhs < dotProduct (X i) x)) with
  | none => ⟨0, Nat.zero_lt_succ N⟩
  | some i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Strengthened two-block first-violating-row oracle on query `(x, t)`: returns
`(firstViolating X x (1 + t), firstViolating Y x (1 - t)) ∈ (Fin (N + 1))²`. -/
noncomputable def twoBlockOracle {n N : ℕ} (X Y : Fin N → Fin n → ℝ)
    (x : Fin n → ℝ) (t : ℝ) : Fin (N + 1) × Fin (N + 1) :=
  (firstViolating X x (1 + t), firstViolating Y x (1 - t))

/-- Answer-leaf space `((Fin (N + 1))²)^q` of a `q`-query two-block first-violating-row tree. -/
abbrev TwoBlockLeaf (N q : ℕ) : Type := Fin q → Fin (N + 1) × Fin (N + 1)

/-- Answer-leaf space `(Fin (N + 1))^q` of a `q`-query single-block first-violating-row tree. -/
abbrev SingleBlockLeaf (N q : ℕ) : Type := Fin q → Fin (N + 1)

/-- Genuine adaptive `q`-query strengthened first-violating-row algorithm for two blocks:
fixed deterministically prior to observing `(X, Y)`. -/
inductive RowOracleAlg (n N : ℕ) (α : Type) : ℕ → Type where
  | done (out : α) : RowOracleAlg n N α 0
  | query {q : ℕ} (x : Fin n → ℝ) (t : ℝ)
      (next : Fin (N + 1) × Fin (N + 1) → RowOracleAlg n N α q) :
      RowOracleAlg n N α (q + 1)

/-- Execute a `RowOracleAlg` on row families `(X, Y)`, returning the exact length-`q`
oracle answer transcript `t_ans : TwoBlockLeaf N q`. -/
noncomputable def RowOracleAlg.evalTranscript {n N : ℕ} {α : Type} :
    ∀ {q : ℕ}, RowOracleAlg n N α q → (Fin N → Fin n → ℝ) → (Fin N → Fin n → ℝ) →
      TwoBlockLeaf N q
  | 0, .done _, _, _ => Fin.elim0
  | _ + 1, .query x t next, X, Y =>
    let ab := twoBlockOracle X Y x t
    Fin.cons ab ((next ab).evalTranscript X Y)

/-- Output produced by `RowOracleAlg` along a transcript `ℓ : TwoBlockLeaf N q`
(depends ONLY on the transcript `ℓ`, zero hidden access to `(X, Y)`!). -/
def RowOracleAlg.outOfLeaf {n N : ℕ} {α : Type} :
    ∀ {q : ℕ}, RowOracleAlg n N α q → TwoBlockLeaf N q → α
  | 0, .done out, _ => out
  | _ + 1, .query _ _ next, ℓ => (next (ℓ 0)).outOfLeaf (Fin.tail ℓ)

/-- Coupled output of `RowOracleAlg` on `(X, Y)`: strictly `outOfLeaf` applied to
`evalTranscript`. -/
noncomputable def RowOracleAlg.evalOut {n N q : ℕ} {α : Type}
    (alg : RowOracleAlg n N α q) (X Y : Fin N → Fin n → ℝ) : α :=
  alg.outOfLeaf (alg.evalTranscript X Y)

/-- Genuine adaptive `q`-query strengthened first-violating-row algorithm for a single block. -/
inductive SingleRowOracleAlg (n N : ℕ) (α : Type) : ℕ → Type where
  | done (out : α) : SingleRowOracleAlg n N α 0
  | query {q : ℕ} (x : Fin n → ℝ) (next : Fin (N + 1) → SingleRowOracleAlg n N α q) :
      SingleRowOracleAlg n N α (q + 1)

/-- Exact length-`q` answer transcript of `SingleRowOracleAlg`. -/
noncomputable def SingleRowOracleAlg.evalTranscript {n N : ℕ} {α : Type} :
    ∀ {q : ℕ}, SingleRowOracleAlg n N α q → (Fin N → Fin n → ℝ) → SingleBlockLeaf N q
  | 0, .done _, _ => Fin.elim0
  | _ + 1, .query x next, X =>
    let a := firstViolating X x 1
    Fin.cons a ((next a).evalTranscript X)

/-- Output of `SingleRowOracleAlg` purely as a function of the transcript leaf `ℓ`. -/
def SingleRowOracleAlg.outOfLeaf {n N : ℕ} {α : Type} :
    ∀ {q : ℕ}, SingleRowOracleAlg n N α q → SingleBlockLeaf N q → α
  | 0, .done out, _ => out
  | _ + 1, .query _ next, ℓ => (next (ℓ 0)).outOfLeaf (Fin.tail ℓ)

/-- Coupled output of `SingleRowOracleAlg` on `X`. -/
noncomputable def SingleRowOracleAlg.evalOut {n N q : ℕ} {α : Type}
    (alg : SingleRowOracleAlg n N α q) (X : Fin N → Fin n → ℝ) : α :=
  alg.outOfLeaf (alg.evalTranscript X)

/-- Deterministic padding of an output `out` with `q` dummy zero queries. -/
def padRowOracle {n N : ℕ} {α : Type} (out : α) : ∀ q : ℕ, RowOracleAlg n N α q
  | 0 => .done out
  | q + 1 => .query 0 0 (fun _ => padRowOracle out q)

/-- Deterministic padding for single-block trees. -/
def padSingleRowOracle {n N : ℕ} {α : Type} (out : α) : ∀ q : ℕ, SingleRowOracleAlg n N α q
  | 0 => .done out
  | q + 1 => .query 0 (fun _ => padSingleRowOracle out q)

/-- Compile any adaptive `MembershipAlg (n + 1) α` of depth `≤ q` into a `q`-query
two-block `RowOracleAlg n N α q` returning the exact same output on every `(X, Y)`. -/
def compileMembershipToRow {n N : ℕ} {α : Type} :
    ∀ (q : ℕ) (alg : MembershipAlg (n + 1) α), alg.depth ≤ q → RowOracleAlg n N α q
  | q, .done out, _ => padRowOracle out q
  | 0, .query _ _, hq => absurd hq (by simp [MembershipAlg.depth])
  | q + 1, .query y next, hq =>
    let p := vecToPair y
    .query p.1 p.2 fun ab =>
      let b : Bool := decide (ab.1.val = 0 ∧ ab.2.val = 0)
      compileMembershipToRow q (next b) (by
        simp only [MembershipAlg.depth] at hq
        cases b <;> omega)

/-- Compile any adaptive `MembershipAlg n α` of depth `≤ q` into a `q`-query
single-block `SingleRowOracleAlg n N α q`. -/
def compileSingleMembershipToRow {n N : ℕ} {α : Type} :
    ∀ (q : ℕ) (alg : MembershipAlg n α), alg.depth ≤ q → SingleRowOracleAlg n N α q
  | q, .done out, _ => padSingleRowOracle out q
  | 0, .query _ _, hq => absurd hq (by simp [MembershipAlg.depth])
  | q + 1, .query x next, hq =>
    .query x fun a =>
      let b : Bool := decide (a.val = 0)
      compileSingleMembershipToRow q (next b) (by
        simp only [MembershipAlg.depth] at hq
        cases b <;> omega)

/-- Halfspace constraint imposed on row `i : Fin N` by query `(x, rhs)` returning `a : Fin (N + 1)`:
`a = 0` or `i < a - 1` imposes `v ⬝ᵥ x ≤ rhs`; `i = a - 1` imposes `v ⬝ᵥ x > rhs`;
`i > a - 1` leaves row `i` unconstrained (`Set.univ`). -/
def rowStepSet {n N : ℕ} (x : Fin n → ℝ) (rhs : ℝ) (a : Fin (N + 1)) (i : Fin N) :
    Set (Fin n → ℝ) :=
  if a.val = 0 ∨ i.val + 1 < a.val then {v | dotProduct v x ≤ rhs}
  else if i.val + 1 = a.val then {v | rhs < dotProduct v x}
  else Set.univ

/-- Explicit Borel polyhedral region imposed on `X`-row `i` along transcript `ℓ` of `alg`. -/
def leafRegionX {n N : ℕ} {α : Type} :
    ∀ {q : ℕ}, RowOracleAlg n N α q → TwoBlockLeaf N q → Fin N → Set (Fin n → ℝ)
  | 0, .done _, _, _ => Set.univ
  | _ + 1, .query x t next, ℓ, i =>
    rowStepSet x (1 + t) (ℓ 0).1 i ∩ leafRegionX (next (ℓ 0)) (Fin.tail ℓ) i

/-- Explicit Borel polyhedral region imposed on `Y`-row `j` along transcript `ℓ` of `alg`. -/
def leafRegionY {n N : ℕ} {α : Type} :
    ∀ {q : ℕ}, RowOracleAlg n N α q → TwoBlockLeaf N q → Fin N → Set (Fin n → ℝ)
  | 0, .done _, _, _ => Set.univ
  | _ + 1, .query x t next, ℓ, j =>
    rowStepSet x (1 - t) (ℓ 0).2 j ∩ leafRegionY (next (ℓ 0)) (Fin.tail ℓ) j

/-- Explicit Borel polyhedral region imposed on row `i` along transcript `ℓ` of single-block `alg`. -/
def singleLeafRegion {n N : ℕ} {α : Type} :
    ∀ {q : ℕ}, SingleRowOracleAlg n N α q → SingleBlockLeaf N q → Fin N → Set (Fin n → ℝ)
  | 0, .done _, _, _ => Set.univ
  | _ + 1, .query x next, ℓ, i =>
    rowStepSet x 1 (ℓ 0) i ∩ singleLeafRegion (next (ℓ 0)) (Fin.tail ℓ) i

/-! ### 4. Real Multivariate Gaussian Product Measures & Leaf Posterior Statistics -/

/-- Standard multivariate Gaussian measure `N(0, I_n)` on `Fin n → ℝ`. -/
noncomputable def stdVecMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

/-- Product measure of `N` i.i.d. standard Gaussian row vectors on `Fin N → Fin n → ℝ`. -/
noncomputable def rowsMeasure (n N : ℕ) : Measure (Fin N → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin N => stdVecMeasure n)

/-- One Gaussian polar block state `(G, Z)` with shift `G : Fin n → ℝ` and `N` unshifted rows `Z`. -/
abbrev BlockState (n N : ℕ) : Type := (Fin n → ℝ) × (Fin N → Fin n → ℝ)

/-- Unconditioned probability law of one Gaussian polar block `(G, Z)`. -/
noncomputable def singleBlockMeasure (n N : ℕ) : Measure (BlockState n N) :=
  (stdVecMeasure n).prod (rowsMeasure n N)

/-- Two-block state `((G, Z), (H, W))`. -/
abbrev TwoBlockState (n N : ℕ) : Type := BlockState n N × BlockState n N

/-- Unconditioned probability law of two independent Gaussian polar blocks `((G, Z), (H, W))`. -/
noncomputable def twoBlockMeasure (n N : ℕ) : Measure (TwoBlockState n N) :=
  (singleBlockMeasure n N).prod (singleBlockMeasure n N)

/-- Shifted row family `X_i = Z_i + λ G` (or `Y_j = W_j + λ H`). -/
def shiftedRows {n N : ℕ} (lam : ℝ) (bs : BlockState n N) : Fin N → Fin n → ℝ :=
  fun i => bs.2 i + lam • bs.1

/-- Scaled unshifted row sum `S_G = λ ∑_i Z_i`. -/
def scaledRowSum {n N : ℕ} (lam : ℝ) (Z : Fin N → Fin n → ℝ) : Fin n → ℝ :=
  lam • ∑ i : Fin N, Z i

/-- Block leaf event `E_block(reg) = {(G, Z) | ∀ i, Z_i + λ G ∈ reg i}` in `BlockState n N`. -/
def blockLeafEvent {n N : ℕ} (lam : ℝ) (reg : Fin N → Set (Fin n → ℝ)) :
    Set (BlockState n N) :=
  {bs | ∀ i : Fin N, shiftedRows lam bs i ∈ reg i}

/-- Full two-block leaf event `{st | evalTranscript alg (shiftedX st) (shiftedY st) = ℓ}`. -/
def twoBlockLeafEvent {n N q : ℕ} {α : Type} (lam : ℝ)
    (alg : RowOracleAlg n N α q) (ℓ : TwoBlockLeaf N q) : Set (TwoBlockState n N) :=
  {st | alg.evalTranscript (shiftedRows lam st.1) (shiftedRows lam st.2) = ℓ}

/-- Posterior mean `m(E) = P(E)⁻¹ ∫_{(G,Z) ∈ E} G dμ` of the shift vector given event `E`. -/
noncomputable def blockCondMean {n N : ℕ} (E : Set (BlockState n N)) : Fin n → ℝ :=
  let p := (singleBlockMeasure n N E).toReal
  fun r => p⁻¹ * ∫ bs in E, bs.1 r ∂(singleBlockMeasure n N)

/-- Posterior covariance matrix `C(E) = P(E)⁻¹ ∫_{(G,Z) ∈ E} (G - m)(G - m)ᵀ dμ` given `E`. -/
noncomputable def blockCondCov {n N : ℕ} (E : Set (BlockState n N)) :
    Matrix (Fin n) (Fin n) ℝ :=
  let p := (singleBlockMeasure n N E).toReal
  let m := blockCondMean E
  fun r s => p⁻¹ * ∫ bs in E, (bs.1 r - m r) * (bs.1 s - m s) ∂(singleBlockMeasure n N)

/-- Conditional mean of a single row `Z_i` restricted to shifted region `S` (`E[Z_i | Z_i ∈ S]`). -/
noncomputable def vecCondMean {n : ℕ} (S : Set (Fin n → ℝ)) : Fin n → ℝ :=
  let p := (stdVecMeasure n S).toReal
  fun r => p⁻¹ * ∫ z in S, z r ∂(stdVecMeasure n)

/-- Conditional mean `B(G, reg) = λ ∑_i E[Z_i | Z_i + λ G ∈ reg i]` given `(G, leaf)` (Section 4.1). -/
noncomputable def blockCondRowSumMean {n N : ℕ} (lam : ℝ)
    (reg : Fin N → Set (Fin n → ℝ)) (G : Fin n → ℝ) : Fin n → ℝ :=
  lam • ∑ i : Fin N, vecCondMean ((fun z => z + lam • G) ⁻¹' reg i)

/-! ### 5. Parameters for Theorems 1, 2, and 3 -/

/-- Theorem 1 parameters (Section 2, two-block parameterization): `M = n / ε`, `N = ⌈M^100⌉`,
`a = √(180 log M)`, `b = √(202 log M)`, `λ = 32 b √ε n^(-3/4)`. -/
noncomputable def thm1M (n : ℕ) (eps : ℝ) : ℝ := (n : ℝ) / eps
noncomputable def thm1N (n : ℕ) (eps : ℝ) : ℕ := Nat.ceil ((thm1M n eps) ^ 100)
noncomputable def thm1a (n : ℕ) (eps : ℝ) : ℝ := Real.sqrt (180 * Real.log (thm1M n eps))
noncomputable def thm1b (n : ℕ) (eps : ℝ) : ℝ := Real.sqrt (202 * Real.log (thm1M n eps))
noncomputable def thm1Lam (n : ℕ) (eps : ℝ) : ℝ :=
  32 * thm1b n eps * Real.sqrt eps * ((n : ℝ) ^ (-(3 / 4 : ℝ)))

/-- Theorem 2 parameters (Section 5): `N = ⌈n^100⌉`, `a = √(180 log n)`,
`b = √(202 log n)`, `λ = 4 b / n`. -/
noncomputable def thm2N (n : ℕ) : ℕ := Nat.ceil ((n : ℝ) ^ 100)
noncomputable def thm2a (n : ℕ) : ℝ := Real.sqrt (180 * Real.log (n : ℝ))
noncomputable def thm2b (n : ℕ) : ℝ := Real.sqrt (202 * Real.log (n : ℝ))
noncomputable def thm2Lam (n : ℕ) : ℝ := 4 * thm2b n / (n : ℝ)

/-- Theorem 3 scale-invariant sixth-moment potential `F_6(x) = (∑ x_i^6) / max(1/8, E(x)/n)^3`
(Section 6, Lemma 6.4). -/
noncomputable def F6 {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (x i) ^ 6) / (max (1 / 8 : ℝ) (sqNorm x / (n : ℝ))) ^ 3

/-- Theorem 3 orthogonalized fifth-power vector `w_i = x_i^5 - (r_6 / r_2) x_i`
(Section 6, Lemma 6.2/6.4). -/
noncomputable def orthFifthVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  let r2 := sqNorm x / (n : ℝ)
  let r6 := (∑ i : Fin n, (x i) ^ 6) / (n : ℝ)
  fun i => (x i) ^ 5 - (r6 / r2) * x i

/-- Clipping function `clip(t, [-R0, R0]) = max (-R0) (min R0 t)`. -/
def clipSym (R0 t : ℝ) : ℝ :=
  max (-R0) (min R0 t)

end SuperquadVolLB
