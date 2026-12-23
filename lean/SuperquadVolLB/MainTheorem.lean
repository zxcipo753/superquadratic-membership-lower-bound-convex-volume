module

public import SuperquadVolLB.Defs
public import SuperquadVolLB.SpecDefs
public import SuperquadVolLB.SpecGate
public import SuperquadVolLB.OracleModel
public import SuperquadVolLB.GaussianAndGeometry
public import SuperquadVolLB.EllipsoidAndVolumeStat
public import SuperquadVolLB.PSDAndEnergy
public import SuperquadVolLB.RegressionAndFourCorner
public import SuperquadVolLB.RoundingCubicLB
public import SuperquadVolLB.AISAndKL
public import SuperquadVolLB.ExecutableProofs

@[expose] public section

/-!
# SuperquadVolLB.MainTheorem

Main theorem bridge, native `rfl` Spec-Gate readbacks (`*_rfl`), and master
`verified_bundle` for the scoped Lean 4 companion to *Superquadratic Membership Query
Lower Bounds for Convex Body Volume Estimation* (`v1.1.0`, `10.5281/zenodo.25541002`).
See `SuperquadVolLB.SpecGate` and `VERIFICATION_SUMMARY.md` for the exact verified scope
and explicit analytic boundaries.
-/

namespace SuperquadVolLB.MainTheorem

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory InformationTheory
open SuperquadVolLB SuperquadVolLB.SpecDefs SuperquadVolLB.SpecGate

theorem oracleCongruenceAndCompile : SuperquadVolLB.SpecGate.oracleCongruenceAndCompileStmt :=
  ⟨fun alg K₁ K₂ h => membershipAlg_run_congr alg K₁ K₂ h, fun X Y x t => in_twoBlockPolytope_iff_twoBlockOracle X Y x t, fun X x => in_singleBlockPolytope_iff_firstViolating X x, fun alg hq X Y => compileMembershipToRow_evalOut _ alg hq X Y, fun alg hq X => compileSingleMembershipToRow_evalOut _ alg hq X, fun d q alg K => ⟨capMembershipAlg_depth d q alg, fun h => capMembershipAlg_run_eq d q alg K h⟩⟩

theorem oracleCongruenceAndCompile_rfl : SuperquadVolLB.SpecGate.oracleCongruenceAndCompileStmt =
    ((∀ {D : ℕ} {α : Type} (alg : MembershipAlg D α) (K₁ K₂ : Set (Fin D → ℝ)),
        (∀ x ∈ (alg.run K₁).2, x ∈ K₁ ↔ x ∈ K₂) →
        alg.run K₁ = alg.run K₂) ∧
      (∀ {n N : ℕ} (X Y : Fin N → Fin n → ℝ) (x : Fin n → ℝ) (t : ℝ),
        (x, t) ∈ twoBlockPolytope X Y ↔
          twoBlockOracle X Y x t = (⟨0, Nat.zero_lt_succ N⟩, ⟨0, Nat.zero_lt_succ N⟩)) ∧
      (∀ {n N : ℕ} (X : Fin N → Fin n → ℝ) (x : Fin n → ℝ),
        x ∈ singleBlockPolytope X ↔ firstViolating X x 1 = ⟨0, Nat.zero_lt_succ N⟩) ∧
      (∀ {n N q : ℕ} {α : Type} (alg : MembershipAlg (n + 1) α) (hq : alg.depth ≤ q)
        (X Y : Fin N → Fin n → ℝ),
        (compileMembershipToRow q alg hq).evalOut X Y = (alg.run (twoBlockPolytopeVec X Y)).1) ∧
      (∀ {n N q : ℕ} {α : Type} (alg : MembershipAlg n α) (hq : alg.depth ≤ q)
        (X : Fin N → Fin n → ℝ),
        (compileSingleMembershipToRow q alg hq).evalOut X = (alg.run (singleBlockPolytope X)).1) ∧
      (∀ {D : ℕ} {α : Type} (d : α) (q : ℕ) (alg : MembershipAlg D α) (K : Set (Fin D → ℝ)),
        (capMembershipAlg d q alg).depth ≤ q ∧
        (alg.queryCount K ≤ q → (capMembershipAlg d q alg).run K = alg.run K))) := rfl

theorem lemCondIndepProductLeaf : SuperquadVolLB.SpecGate.lemCondIndepProductLeafStmt :=
  ⟨fun alg ℓ => ⟨leafRegionX_measurable alg ℓ, leafRegionY_measurable alg ℓ, evalTranscript_eq_iff alg ℓ, fun lam => ⟨twoBlockLeafEvent_eq_prod lam alg ℓ, twoBlockLeafEvent_measurable lam alg ℓ, twoBlockMeasure_leaf_eq_mul lam alg ℓ, twoBlockMeasure_restrict_leaf lam alg ℓ⟩⟩, fun lam reg hreg G => rowsMeasure_pi_eq_prod lam reg hreg G, fun alg ℓ => ⟨singleLeafRegion_measurable alg ℓ, singleEvalTranscript_eq_iff alg ℓ⟩⟩

theorem lemCondIndepProductLeaf_rfl : SuperquadVolLB.SpecGate.lemCondIndepProductLeafStmt =
    ((∀ {n N q : ℕ} {α : Type} (alg : RowOracleAlg n N α q) (ℓ : TwoBlockLeaf N q),
        (∀ i : Fin N, MeasurableSet (leafRegionX alg ℓ i)) ∧
        (∀ j : Fin N, MeasurableSet (leafRegionY alg ℓ j)) ∧
        (∀ X Y : Fin N → Fin n → ℝ,
          alg.evalTranscript X Y = ℓ ↔
            (∀ i : Fin N, X i ∈ leafRegionX alg ℓ i) ∧ (∀ j : Fin N, Y j ∈ leafRegionY alg ℓ j)) ∧
        (∀ lam : ℝ,
          twoBlockLeafEvent lam alg ℓ =
            blockLeafEvent lam (leafRegionX alg ℓ) ×ˢ blockLeafEvent lam (leafRegionY alg ℓ) ∧
          MeasurableSet (twoBlockLeafEvent lam alg ℓ) ∧
          twoBlockMeasure n N (twoBlockLeafEvent lam alg ℓ) =
            singleBlockMeasure n N (blockLeafEvent lam (leafRegionX alg ℓ)) *
            singleBlockMeasure n N (blockLeafEvent lam (leafRegionY alg ℓ)) ∧
          (twoBlockMeasure n N).restrict (twoBlockLeafEvent lam alg ℓ) =
            ((singleBlockMeasure n N).restrict (blockLeafEvent lam (leafRegionX alg ℓ))).prod
              ((singleBlockMeasure n N).restrict (blockLeafEvent lam (leafRegionY alg ℓ))))) ∧
      (∀ {n N : ℕ} (lam : ℝ) (reg : Fin N → Set (Fin n → ℝ)),
        (∀ i : Fin N, MeasurableSet (reg i)) →
        ∀ G : Fin n → ℝ,
          rowsMeasure n N {Z | ∀ i : Fin N, Z i + lam • G ∈ reg i} =
            ∏ i : Fin N, stdVecMeasure n ((fun z => z + lam • G) ⁻¹' reg i)) ∧
      (∀ {n N q : ℕ} {α : Type} (alg : SingleRowOracleAlg n N α q) (ℓ : SingleBlockLeaf N q),
        (∀ i : Fin N, MeasurableSet (singleLeafRegion alg ℓ i)) ∧
        (∀ X : Fin N → Fin n → ℝ,
          alg.evalTranscript X = ℓ ↔ ∀ i : Fin N, X i ∈ singleLeafRegion alg ℓ i))) := rfl

theorem lemGaussBasic : SuperquadVolLB.SpecGate.lemGaussBasicStmt :=
  ⟨gauss_tail_upper, gauss_tail_lower, fun n _ hs => (gauss_vec_sq_mgf n hs).2, gauss_vec_norm_tail, gauss_inner_fourth_moment⟩

theorem lemGaussBasic_rfl : SuperquadVolLB.SpecGate.lemGaussBasicStmt =
    ((∀ z : ℝ, 0 ≤ z → (gaussianReal 0 1 (Set.Ioi z)).toReal ≤ Real.exp (-(z ^ 2) / 2)) ∧
      (∀ z : ℝ, 1 ≤ z →
        Real.exp (-(3 / 2 : ℝ)) / Real.sqrt (2 * Real.pi) * z⁻¹ * Real.exp (-(z ^ 2) / 2) ≤
          (gaussianReal 0 1 (Set.Ioi z)).toReal) ∧
      (∀ (n : ℕ) (s : ℝ), s < 1 / 2 →
        ∫ x, Real.exp (s * sqNorm x) ∂(stdVecMeasure n) = (1 - 2 * s) ^ (-(n : ℝ) / 2)) ∧
      (∀ n : ℕ,
        (stdVecMeasure n {x | 2 * Real.sqrt (n : ℝ) < eucNorm x}).toReal ≤
          Real.exp (-(1 - (1 / 2 : ℝ) * Real.log 2) * (n : ℝ))) ∧
      (∀ n : ℕ,
        ∫ p : (Fin n → ℝ) × (Fin n → ℝ), (dotProduct p.1 p.2) ^ 4
          ∂((stdVecMeasure n).prod (stdVecMeasure n)) = 3 * (n : ℝ) * ((n : ℝ) + 2))) := rfl

theorem lemPromiseGeom : SuperquadVolLB.SpecGate.lemPromiseGeomStmt :=
  ⟨lem_promise_two_block, lem_promise_single_block, lem_promise_norm_union_bound⟩

theorem lemPromiseGeom_rfl : SuperquadVolLB.SpecGate.lemPromiseGeomStmt =
    ((∀ {n N : ℕ} (hN : 0 < N) {a lam : ℝ},
        1 ≤ n → 2 ≤ a → 0 ≤ lam →
        2 * lam * Real.sqrt (n : ℝ) ≤ a / 2 →
        2 * lam * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) / 2 →
        ∀ st : TwoBlockState n N, EventNorm st → EventSup hN a st →
          let X := shiftedRows lam st.1
          let Y := shiftedRows lam st.2
          (∀ x : Fin n → ℝ, (a / 2) * eucNorm x ≤ supportMax hN X x) ∧
          (∀ x : Fin n → ℝ, (a / 2) * eucNorm x ≤ supportMax hN Y x) ∧
          eucBallProd n (1 / (4 * Real.sqrt (n : ℝ))) ⊆ twoBlockPolytope X Y ∧
          twoBlockPolytope X Y ⊆ eucBallProd n 2) ∧
      (∀ {n N : ℕ} (hN : 0 < N) {a lam : ℝ},
        1 ≤ n → 0 < a → 0 ≤ lam →
        (11 / 10 : ℝ) * lam * Real.sqrt (n : ℝ) ≤ a / 2 →
        (11 / 10 : ℝ) * lam * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) →
        ∀ bs : BlockState n N, EventRnd hN a bs →
          let X := shiftedRows lam bs
          eucBall n (1 / (4 * Real.sqrt (n : ℝ))) ⊆ singleBlockPolytope X ∧
          singleBlockPolytope X ⊆ eucBall n (2 / a)) ∧
      (∀ (n N : ℕ),
        (twoBlockMeasure n N {st | ¬ EventNorm st}).toReal ≤
          (2 * (N : ℝ) + 2) * Real.exp (-(1 - (1 / 2 : ℝ) * Real.log 2) * (n : ℝ)))) := rfl

theorem lemExtraCoordVolume : SuperquadVolLB.SpecGate.lemExtraCoordVolumeStmt :=
  fun hX hY hmX hmY hnnX hnnY hhomX hhomY => lem_extra_coord_volume hX hY hmX hmY hnnX hnnY hhomX hhomY

theorem lemExtraCoordVolume_rfl : SuperquadVolLB.SpecGate.lemExtraCoordVolumeStmt =
    (∀ {n : ℕ} (hX hY : (Fin n → ℝ) → ℝ),
        Measurable hX → Measurable hY →
        (∀ x : Fin n → ℝ, 0 ≤ hX x) →
        (∀ x : Fin n → ℝ, 0 ≤ hY x) →
        (∀ (c : ℝ) (x : Fin n → ℝ), 0 ≤ c → hX (c • x) = c * hX x) →
        (∀ (c : ℝ) (x : Fin n → ℝ), 0 ≤ c → hY (c • x) = c * hY x) →
        volume (twoBlockBodyOfSupport hX hY) =
          ENNReal.ofReal (2 / ((n : ℝ) + 1)) *
            volume (gaugeBall (fun x => (hX x + hY x) / 2))) := rfl

theorem lemEllipsoidGeometryAndVolume : SuperquadVolLB.SpecGate.lemEllipsoidGeometryAndVolumeStmt :=
  lem_ellipsoid_geometry_and_volume

theorem lemEllipsoidGeometryAndVolume_rfl : SuperquadVolLB.SpecGate.lemEllipsoidGeometryAndVolumeStmt =
    (∀ {n : ℕ} (w : Fin n → ℝ), eucNorm w < 1 →
        let B : Matrix (Fin n) (Fin n) ℝ := 1 - outerProd w w
        let c := (1 - sqNorm w)⁻¹
        B.PosDef ∧
        B.det = 1 - sqNorm w ∧
        shiftedEllipsoid w =
          {y | dotProduct (y + c • w) (B.mulVec (y + c • w)) ≤ c} ∧
        volume (shiftedEllipsoid w) =
          ENNReal.ofReal ((1 - sqNorm w) ^ (-(((n : ℝ) + 1) / 2))) * volume (eucBall n 1)) := rfl

theorem lemAngularDerivAndTilting : SuperquadVolLB.SpecGate.lemAngularDerivAndTiltingStmt :=
  lem_angular_deriv_and_tilting

theorem lemAngularDerivAndTilting_rfl : SuperquadVolLB.SpecGate.lemAngularDerivAndTiltingStmt =
    ((∀ {n : ℕ} {s z : ℝ}, 0 < z → s < z ^ 2 →
        HasDerivAt (fun t => ellipsoidWeight n t z)
          ((((n : ℝ) + 1) / 2) * (z ^ 2 - s)⁻¹ * ellipsoidWeight n s z) s) ∧
      (∀ {n : ℕ} {s z₁ z₂ : ℝ}, 1 ≤ n → 0 ≤ s → 0 < z₁ → s < z₁ ^ 2 → z₁ < z₂ →
        ellipsoidWeight n s z₂ < ellipsoidWeight n s z₁) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Λ : Ω → ℝ) (φ : ℝ → ℝ) (b : ℝ),
        Measurable Λ → Measurable φ →
        (∀ x, 0 ≤ φ x) → Antitone φ →
        Integrable (fun ω => φ (Λ ω)) μ →
        0 < ∫ ω, φ (Λ ω) ∂μ →
        (μ {ω | Λ ω ≤ b}).toReal ≤
          (∫ ω in {ω | Λ ω ≤ b}, φ (Λ ω) ∂μ) / (∫ ω, φ (Λ ω) ∂μ)) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {n : ℕ} (Λ : Ω → ℝ) {a b s : ℝ},
        1 ≤ n → 0 < a → a ≤ b → 0 ≤ s → s < a ^ 2 →
        Measurable Λ → (∀ ω, a ≤ Λ ω) →
        (1 / 2 : ℝ) ≤ (μ {ω | Λ ω ≤ b}).toReal →
        (((n : ℝ) + 1) / (4 * b ^ 2)) ≤
          (((n : ℝ) + 1) / 2) *
            ((∫ ω, ((Λ ω) ^ 2 - s)⁻¹ * ellipsoidWeight n s (Λ ω) ∂μ) /
             (∫ ω, ellipsoidWeight n s (Λ ω) ∂μ)))) := rfl

theorem lemVarianceCoreTools : SuperquadVolLB.SpecGate.lemVarianceCoreToolsStmt :=
  lem_variance_core_tools

theorem lemVarianceCoreTools_rfl : SuperquadVolLB.SpecGate.lemVarianceCoreToolsStmt =
    ((∀ {n : ℕ} {a z w ζ : ℝ}, 1 ≤ n → 0 < a → |ζ| < a → a ≤ z → a ≤ w →
        ((z + w) / 2 + ζ) ^ (-(n : ℝ)) =
          ∫ y in Set.Ioi z, ∫ y' in Set.Ioi w,
            ((n : ℝ) * ((n : ℝ) + 1) / 4) * ((y + y') / 2 + ζ) ^ (-((n : ℝ) + 2))) ∧
      (∀ (N : ℕ) (η : ℝ), (N : ℝ) * |η| ≤ 1 / 2 → |(1 + η) ^ N - 1| ≤ 2 * (N : ℝ) * |η|) ∧
      (Real.log (202 / 180 : ℝ) < (1 / 2 : ℝ) * Real.log (4 / 3 : ℝ)) ∧
      (∀ {n : ℕ} (hn : 1 ≤ n),
        (stdVecMeasure n {Γ | ∑ j : Fin n, (if j.val = 0 then (0 : ℝ) else (Γ j) ^ 2) <
            3 * (Γ ⟨0, hn⟩) ^ 2}).toReal ≤
          2 * (3 / 4 : ℝ) ^ (((n : ℝ) - 1) / 2))) := rfl

theorem propInverseReduction : SuperquadVolLB.SpecGate.propInverseReductionStmt :=
  prop_inverse_reduction

theorem propInverseReduction_rfl : SuperquadVolLB.SpecGate.propInverseReductionStmt =
    ((∀ x : ℝ, |x| ≤ 1 / 2 → |Real.log (1 + x)| ≤ 2 * |x|) ∧
      (∀ {n : ℕ} {eps alpha R V Vhat : ℝ} {f : ℝ → ℝ},
        1 ≤ n → 0 < eps → eps ≤ 1 / 2 → 0 < alpha →
        ContinuousOn f (Set.Icc 0 (16 * (n : ℝ))) →
        (∀ z ∈ Set.Ioo (0 : ℝ) (16 * (n : ℝ)),
          ∃ d : ℝ, HasDerivAt f d z ∧ 64 * eps / Real.sqrt (n : ℝ) ≤ d) →
        R ∈ Set.Icc (0 : ℝ) (16 * (n : ℝ)) →
        0 < V → 0 < Vhat →
        |V / (alpha * Real.exp (f R)) - 1| ≤ eps / 2 →
        |Vhat / V - 1| ≤ eps →
        |volumeToNormStat n alpha f Vhat - R| ≤ (3 / 64 : ℝ) * Real.sqrt (n : ℝ) ∧
        (3 / 64 : ℝ) * Real.sqrt (n : ℝ) < Real.sqrt (n : ℝ) / 8)) := rfl

theorem psdEigenvalueClipping : SuperquadVolLB.SpecGate.psdEigenvalueClippingStmt :=
  ⟨fun hA hB => psd_trace_mul_nonneg hA hB, fun hA hB => psd_eigenvalue_clipping hA hB⟩

theorem psdEigenvalueClipping_rfl : SuperquadVolLB.SpecGate.psdEigenvalueClippingStmt =
    ((∀ {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ},
        A.PosSemidef → B.PosSemidef → 0 ≤ (A * B).trace) ∧
      (∀ {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ},
        A.PosSemidef → B.PosSemidef →
        (n : ℝ) - psdDeficit A - psdDeficit B ≤ (A * B).trace)) := rfl

theorem lemEnergyBound : SuperquadVolLB.SpecGate.lemEnergyBoundStmt :=
  ⟨fun S hS hp => vecCondMean_sqNorm_le S hS hp, fun p hp hsum => shannon_entropy_le_log_card p hp hsum, fun lam alg => lem_energy_two_block lam alg, fun lam alg => lem_energy_single_block lam alg⟩

theorem lemEnergyBound_rfl : SuperquadVolLB.SpecGate.lemEnergyBoundStmt =
    ((∀ {n : ℕ} (S : Set (Fin n → ℝ)),
        MeasurableSet S → 0 < (stdVecMeasure n S).toReal →
        sqNorm (vecCondMean S) ≤ 2 * Real.log (1 / (stdVecMeasure n S).toReal)) ∧
      (∀ {ι : Type} [Fintype ι] [Nonempty ι] (p : ι → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
        ∑ i, (if 0 < p i then p i * Real.log (1 / p i) else 0) ≤ Real.log (Fintype.card ι)) ∧
      (∀ {n N q : ℕ} {α : Type} (lam : ℝ) (alg : RowOracleAlg n N α q),
        ∑ ℓ : TwoBlockLeaf N q,
          ∫ st in twoBlockLeafEvent lam alg ℓ,
            (sqNorm (blockCondRowSumMean lam (leafRegionX alg ℓ) st.1.1) +
             sqNorm (blockCondRowSumMean lam (leafRegionY alg ℓ) st.2.1))
            ∂(twoBlockMeasure n N) ≤
          4 * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1)) ∧
      (∀ {n N q : ℕ} {α : Type} (lam : ℝ) (alg : SingleRowOracleAlg n N α q),
        ∑ ℓ : SingleBlockLeaf N q,
          ∫ bs in blockLeafEvent lam (singleLeafRegion alg ℓ),
            sqNorm (blockCondRowSumMean lam (singleLeafRegion alg ℓ) bs.1)
            ∂(singleBlockMeasure n N) ≤
          2 * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1))) := rfl

theorem lemRegressionAndTraceBound : SuperquadVolLB.SpecGate.lemRegressionAndTraceBoundStmt :=
  lem_regression_and_trace_bound

theorem lemRegressionAndTraceBound_rfl : SuperquadVolLB.SpecGate.lemRegressionAndTraceBoundStmt =
    ((∀ {n N : ℕ} (lam : ℝ) (reg : Fin N → Set (Fin n → ℝ)),
        (∀ i : Fin N, MeasurableSet (reg i)) →
        let E := blockLeafEvent lam reg
        let p := (singleBlockMeasure n N E).toReal
        0 < p →
          (∀ r s : Fin n,
            p⁻¹ * ∫ bs in E, bs.1 r * (bs.1 s - scaledRowSum lam bs.2 s) ∂(singleBlockMeasure n N) =
              (1 : Matrix (Fin n) (Fin n) ℝ) r s) ∧
          (∀ r s : Fin n,
            blockCondCov E r s - (1 : Matrix (Fin n) (Fin n) ℝ) r s =
              p⁻¹ * ∫ bs in E, (bs.1 r - blockCondMean E r) *
                blockCondRowSumMean lam reg bs.1 s ∂(singleBlockMeasure n N))) ∧
      (∀ {n N q : ℕ} {α : Type} (lam : ℝ) (alg : RowOracleAlg n N α q),
        ∑ ℓ : TwoBlockLeaf N q,
          (twoBlockMeasure n N (twoBlockLeafEvent lam alg ℓ)).toReal *
            (psdDeficit (blockCondCov (blockLeafEvent lam (leafRegionX alg ℓ))) +
             psdDeficit (blockCondCov (blockLeafEvent lam (leafRegionY alg ℓ)))) ≤
          Real.sqrt (8 * (n : ℝ) * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1))) ∧
      (∀ {n N q : ℕ} {α : Type} {lam : ℝ} (alg : RowOracleAlg n N α q),
        0 < lam → 1 ≤ N →
        (q : ℝ) ≤ (n : ℝ) / (32 * lam ^ 2 * Real.log ((N : ℝ) + 1)) →
        (n : ℝ) / 2 ≤
          ∑ ℓ : TwoBlockLeaf N q,
            (twoBlockMeasure n N (twoBlockLeafEvent lam alg ℓ)).toReal *
              ((blockCondCov (blockLeafEvent lam (leafRegionX alg ℓ))) *
               (blockCondCov (blockLeafEvent lam (leafRegionY alg ℓ)))).trace)) := rfl

theorem lemFourCornerImpossibility : SuperquadVolLB.SpecGate.lemFourCornerImpossibilityStmt :=
  lem_four_corner_impossibility

theorem lemFourCornerImpossibility_rfl : SuperquadVolLB.SpecGate.lemFourCornerImpossibilityStmt =
    ((∀ {n : ℕ} (g1 g2 h1 h2 : Fin n → ℝ),
        sqNorm (g1 + h1) + sqNorm (g2 + h2) - sqNorm (g1 + h2) - sqNorm (g2 + h1) =
          2 * dotProduct (g1 - g2) (h1 - h2)) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {n : ℕ} (U : Ω → ℝ),
        0 < n → Measurable U →
        Integrable (fun ω => (U ω) ^ 2) μ → Integrable (fun ω => (U ω) ^ 4) μ →
        2 * (n : ℝ) ≤ ∫ ω, (U ω) ^ 2 ∂μ →
        ∫ ω, (U ω) ^ 4 ∂μ ≤ 1536 * (n : ℝ) ^ 2 →
        (1 / 1536 : ℝ) ≤ (μ {ω | Real.sqrt (n : ℝ) < |U ω|}).toReal) ∧
      (∀ {n N q : ℕ} {α : Type} {lam : ℝ},
        2 ≤ n → 1 ≤ N → 0 < lam →
        (q : ℝ) ≤ (n : ℝ) / (32 * lam ^ 2 * Real.log ((N : ℝ) + 1)) →
        ∀ (alg : RowOracleAlg n N α q) (Rhat : α → ℝ),
          (1 / 6144 : ℝ) ≤
            (twoBlockMeasure n N {st |
              Real.sqrt (n : ℝ) / 8 <
                |Rhat (alg.evalOut (shiftedRows lam st.1) (shiftedRows lam st.2)) -
                  sqNorm (st.1.1 + st.2.1)|}).toReal) ∧
      (∀ {n N q : ℕ} {lam : ℝ},
        2 ≤ n → 1 ≤ N → 0 < lam →
        (q : ℝ) ≤ (n : ℝ) / (32 * lam ^ 2 * Real.log ((N : ℝ) + 1)) →
        ∀ (R : FiniteRandMembershipAlg (n + 1) ℝ),
          (∀ ω : R.Seed, (R.policy ω).depth ≤ q) →
          (1 / 6144 : ℝ) ≤
            ∑ ω : R.Seed, R.weight ω *
              (twoBlockMeasure n N {st |
                Real.sqrt (n : ℝ) / 8 <
                  |((R.policy ω).run
                      (twoBlockPolytopeVec (shiftedRows lam st.1) (shiftedRows lam st.2))).1 -
                    sqNorm (st.1.1 + st.2.1)|}).toReal)) := rfl

theorem thmVolumeAmplificationAndQueryLB : SuperquadVolLB.SpecGate.thmVolumeAmplificationAndQueryLBStmt :=
  thm_volume_amplification_and_query_lb

theorem thmVolumeAmplificationAndQueryLB_rfl : SuperquadVolLB.SpecGate.thmVolumeAmplificationAndQueryLBStmt =
    (((4 / (3 * Real.sqrt 2)) ^ 255 < (1 / 65536 : ℝ) ∧ (2 / 65536 : ℝ) < 1 / 6144) ∧
      (∀ {D : ℕ} {α : Type} (R : FiniteRandMembershipAlg D α) (K : Set (Fin D → ℝ))
        (good : α → Prop) (defaultOut : α) {Q : ℝ} {q : ℕ},
        0 ≤ Q → R.expectedQueries K ≤ Q →
        R.failProb K good ≤ 1 / 65536 →
        max 1 (Nat.ceil (65536 * Q)) ≤ q →
        (∀ ω : R.Seed, ((R.cap defaultOut q).policy ω).depth ≤ q) ∧
        (R.cap defaultOut q).failProb K good ≤ 2 / 65536) ∧
      (∀ {n : ℕ} {eps Q : ℝ},
        2 ≤ n → 0 < eps → eps ≤ 1 / 2 →
        let D := n + 1
        4 ≤ thm1M n eps →
        0 ≤ Q →
        let N := thm1N n eps
        let lam := thm1Lam n eps
        ∀ (R : FiniteRandMembershipAlg D ℝ) (Psi : ℝ → ℝ) (Evol : Set (TwoBlockState n N)),
          MeasurableSet Evol →
          (1 - (1 / 12288 : ℝ)) ≤ (twoBlockMeasure n N Evol).toReal →
          (∀ st ∈ Evol,
            R.expectedQueries (twoBlockPolytopeVec (shiftedRows lam st.1) (shiftedRows lam st.2)) ≤
              255 * Q ∧
            R.failProb (twoBlockPolytopeVec (shiftedRows lam st.1) (shiftedRows lam st.2))
              (fun Vhat => |Psi Vhat - sqNorm (st.1.1 + st.2.1)| ≤ Real.sqrt (n : ℝ) / 8) ≤
              1 / 65536) →
          thm1UniversalConst *
            ((D : ℝ) ^ ((5 : ℝ) / 2) / (eps * (Real.log ((D : ℝ) / eps)) ^ 2)) ≤ Q)) := rfl

theorem lemThm2EllipsoidAndConstants : SuperquadVolLB.SpecGate.lemThm2EllipsoidAndConstantsStmt :=
  lem_thm2_ellipsoid_and_constants

theorem lemThm2EllipsoidAndConstants_rfl : SuperquadVolLB.SpecGate.lemThm2EllipsoidAndConstantsStmt =
    ((∀ {n : ℕ} {z : ℝ} {xi : Fin n → ℝ},
        sqNorm xi < z ^ 2 →
        (ellipsoidCov z xi).PosSemidef ∧
        ∀ v : Fin n → ℝ,
          dotProduct v ((ellipsoidCov z xi).mulVec v) ≤
            (z ^ 2 / (((n + 2 : ℕ) : ℝ) * (z ^ 2 - sqNorm xi) ^ 2)) * sqNorm v) ∧
      ((44 / 10 : ℝ) * (202 / 180) < 51 / 10 ∧
       (12 / 10 : ℝ) + (11 / 10) ^ 2 < 3 ∧
       (51 / 10 : ℝ) ^ 2 < 27 ∧
       (1 / 5 : ℝ) < ((35 / 10 : ℝ) - Real.sqrt (3 / 2)) / ((35 / 10 : ℝ) + Real.sqrt (3 / 2)) ∧
       (1 / 25 : ℝ) < ((35 / 10 : ℝ) ^ 2 / 4 - 13 / 10) / 27)) := rfl

theorem thmRoundingTaskReductions : SuperquadVolLB.SpecGate.thmRoundingTaskReductionsStmt :=
  thm_rounding_task_reductions

theorem thmRoundingTaskReductions_rfl : SuperquadVolLB.SpecGate.thmRoundingTaskReductionsStmt =
    ((∀ {n : ℕ} {A SigmaK : Matrix (Fin n) (Fin n) ℝ} {μ z v : Fin n → ℝ} {σ₀ c δ : ℝ},
        0 < σ₀ → eucNorm v = 1 → (35 / 10 : ℝ) ≤ c → c ≤ 52 / 10 → 0 ≤ δ → δ ≤ 1 / 20 →
        IsUnit A.det →
        LoewnerLE ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (A * SigmaK * Aᵀ) →
        LoewnerLE SigmaK ((3 * σ₀ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) →
        eucNorm (A.mulVec (μ - z)) ≤ 1 / 2 →
        eucNorm (μ + (c * σ₀) • v) ≤ δ * σ₀ →
        0 < eucNorm z ∧
        let w : Fin n → ℝ := (-(eucNorm z)⁻¹) • z
        eucNorm w = 1 ∧ (1 / 5 : ℝ) ≤ dotProduct w v) ∧
      (∀ {n : ℕ} {S Shat : Matrix (Fin n) (Fin n) ℝ} {v w : Fin n → ℝ} {σ₀ δ : ℝ},
        0 < σ₀ → eucNorm v = 1 → eucNorm w = 1 → 0 ≤ δ → δ ≤ 1 / 20 →
        LoewnerLE ((1 / 2 : ℝ) • S) Shat →
        LoewnerLE Shat ((2 : ℝ) • S) →
        LoewnerLE S (σ₀ ^ 2 • ((13 / 10 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
          (27 : ℝ) • outerProd v v)) →
        ((35 / 10 : ℝ) - δ) ^ 2 * σ₀ ^ 2 ≤ dotProduct v (S.mulVec v) →
        dotProduct v (Shat.mulVec v) ≤ dotProduct w (Shat.mulVec w) →
        (1 / 5 : ℝ) ≤ |dotProduct w v|) ∧
      (∀ {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {μ v : Fin n → ℝ} {σ₀ c δ : ℝ},
        0 < σ₀ → eucNorm v = 1 → (35 / 10 : ℝ) ≤ c → δ ≤ 1 / 20 →
        eucNorm (μ + (c * σ₀) • v) ≤ δ * σ₀ →
        LoewnerLE (outerProd μ μ) S →
        ((35 / 10 : ℝ) - δ) ^ 2 * σ₀ ^ 2 ≤ dotProduct v (S.mulVec v))) := rfl

theorem thmRoundingCubicLB : SuperquadVolLB.SpecGate.thmRoundingCubicLBStmt :=
  thm_rounding_cubic_lb

theorem thmRoundingCubicLB_rfl : SuperquadVolLB.SpecGate.thmRoundingCubicLBStmt =
    ((∀ {n N q : ℕ} (lam : ℝ) (alg : SingleRowOracleAlg n N (Fin n → ℝ) q),
        (∀ ℓ : SingleBlockLeaf N q, eucNorm (alg.outOfLeaf ℓ) ≤ 1) →
        ∫ bs, (dotProduct (alg.evalOut (shiftedRows lam bs)) bs.1) ^ 2
          ∂(singleBlockMeasure n N) ≤
          2 + 2 * lam ^ 2 * (q : ℝ) * Real.log ((N : ℝ) + 1)) ∧
      (∀ {n : ℕ} {Q : ℝ},
        400 ≤ n → 0 ≤ Q →
        let N := thm2N n
        let lam := thm2Lam n
        ∀ (R : FiniteRandMembershipAlg n (Fin n → ℝ)) (Ernd : Set (BlockState n N)),
          MeasurableSet Ernd →
          (1 - (1 / 20 : ℝ)) ≤ (singleBlockMeasure n N Ernd).toReal →
          (∀ bs ∈ Ernd,
            (9 / 10 : ℝ) * Real.sqrt (n : ℝ) ≤ eucNorm bs.1 ∧
            R.expectedQueries (singleBlockPolytope (shiftedRows lam bs)) ≤ Q ∧
            (∀ ω : R.Seed, eucNorm ((R.policy ω).run (singleBlockPolytope (shiftedRows lam bs))).1 ≤ 1) ∧
            R.failProb (singleBlockPolytope (shiftedRows lam bs))
              (fun w => (1 / 5 : ℝ) * eucNorm bs.1 ≤ |dotProduct w bs.1|) ≤ 1 / 3) →
          thm2UniversalConst * ((n : ℝ) ^ 3 / (Real.log (n : ℝ)) ^ 2) ≤ Q)) := rfl

theorem lemF6FullChordDrift : SuperquadVolLB.SpecGate.lemF6FullChordDriftStmt :=
  lem_f6_full_chord_drift

theorem lemF6FullChordDrift_rfl : SuperquadVolLB.SpecGate.lemF6FullChordDriftStmt =
    ((∀ x s : ℝ, 15 * x ^ 2 + 6 * x * s + s ^ 2 = (s + 3 * x) ^ 2 + 6 * x ^ 2 ∧
        0 ≤ 15 * x ^ 2 + 6 * x * s + s ^ 2) ∧
      (∀ {n : ℕ} (x : Fin n → ℝ), 0 < n → 0 < sqNorm x →
        dotProduct (orthFifthVec x) x = 0 ∧
        ((∀ i : Fin n, |x i| ≤ 1) → ∀ i : Fin n, |orthFifthVec x i| ≤ 2)) ∧
      (∀ {n : ℕ} (x : Fin n → ℝ), 0 < n → (∀ i : Fin n, |x i| ≤ 1) →
        0 ≤ F6 x ∧ F6 x ≤ 512 * (n : ℝ)) ∧
      (∀ {r2 r4 r6 : ℝ}, (1 / 4 : ℝ) ≤ r2 → r2 ≤ 1 → r6 ≤ r4 → r2 ^ 2 ≤ r4 →
        (3 : ℝ) ≤ (1 / r2 ^ 3) * (15 * r4 - 3 * r6 / r2)) ∧
      (∀ {n : ℕ} {x u : Fin n → ℝ} {t : ℝ},
        0 < n → (∀ i : Fin n, |x i| ≤ 1) → (∀ i : Fin n, |x i + t * u i| ≤ 1) →
        sqNorm u = 1 →
        let r2 := sqNorm x / (n : ℝ)
        let r4 := (∑ i : Fin n, (x i) ^ 4) / (n : ℝ)
        let c := dotProduct x u
        let dE := (2 * c * t + t ^ 2) / (n : ℝ)
        (1 / 4 : ℝ) ≤ r2 →
        |dE| ≤ 1 / 1024 →
        |∑ i : Fin n, (x i) ^ 4 * (u i) ^ 2 - r4| ≤ 1 / 1024 →
        |20 * t * ∑ i : Fin n, (x i) ^ 3 * (u i) ^ 3| ≤ 1 / 1024 →
        |6 * t * (∑ i : Fin n, (x i) ^ 5 * u i) * ((r2 + dE) ^ (-(3 : ℝ)) - r2 ^ (-(3 : ℝ)))| ≤
          t ^ 2 / 64 →
        F6 (x + t • u) - F6 x ≥
          (6 / r2 ^ 3) * dotProduct (orthFifthVec x) u * t + (1 / 8 : ℝ) * t ^ 2) ∧
      (∀ {n : ℕ} (x u : Fin n → ℝ) (t : ℝ),
        sqNorm u = 1 →
        max 0 (sqNorm x - sqNorm (x + t • u)) ≤ 2 * |dotProduct x u| * |t|)) := rfl

theorem lemRademacherAndClippedMonotone : SuperquadVolLB.SpecGate.lemRademacherAndClippedMonotoneStmt :=
  lem_rademacher_and_clipped_monotone

theorem lemRademacherAndClippedMonotone_rfl : SuperquadVolLB.SpecGate.lemRademacherAndClippedMonotoneStmt =
    ((∀ {m : ℕ} (a : Fin m → ℝ),
        let R : (Fin m → Bool) → ℝ := fun ε => ∑ j : Fin m, a j * (if ε j then (1 : ℝ) else -1)
        let N : ℝ := (2 ^ m : ℕ)
        let E2 : ℝ := (∑ ε : Fin m → Bool, (R ε) ^ 2) / N
        let E4 : ℝ := (∑ ε : Fin m → Bool, (R ε) ^ 4) / N
        E2 = ∑ j : Fin m, (a j) ^ 2 ∧
        E4 ≤ 3 * E2 ^ 2 ∧
        (0 < E2 →
          (1 / 12 : ℝ) ≤
            ((Finset.univ.filter (fun ε : Fin m → Bool => E2 / 2 ≤ (R ε) ^ 2)).card : ℝ) / N)) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Ω → ℝ) (g : ℝ → ℝ),
        Monotone g →
        Integrable X μ → Integrable (fun ω => g (X ω)) μ →
        Integrable (fun ω => g (X ω) * X ω) μ →
        (∫ ω, g (X ω) ∂μ) * (∫ ω, X ω ∂μ) ≤ ∫ ω, g (X ω) * X ω ∂μ)) := rfl

theorem lemKLTools : SuperquadVolLB.SpecGate.lemKLToolsStmt :=
  lem_kl_tools

theorem lemKLTools_rfl : SuperquadVolLB.SpecGate.lemKLToolsStmt =
    ((∀ u : ℝ, 0 ≤ u → 2 * (u - Real.sqrt u) ≤ if u = 0 then 0 else u * Real.log u) ∧
      (∀ {ι : Type} [Fintype ι] (μ : ι × ι → ℝ) (ν : ι → ℝ),
        (∀ p, 0 ≤ μ p) → (∑ p, μ p = 1) →
        (∀ x, 0 < ν x) → (∑ x, ν x = 1) →
        let μ₁ : ι → ℝ := fun x => ∑ y, μ (x, y)
        let μ₂ : ι → ℝ := fun y => ∑ x, μ (x, y)
        let A : ℝ := ∑ x, ∑ y, if μ₁ x ≤ 0 then 0 else klTerm (μ (x, y)) (μ₁ x * ν y)
        let B : ℝ := ∑ y, ∑ x, if μ₂ y ≤ 0 then 0 else klTerm (μ (x, y)) (μ₂ y * ν x)
        let klProd : ℝ := finKL μ (fun p => ν p.1 * ν p.2)
        let mi : ℝ := ∑ p : ι × ι, if μ p ≤ 0 then 0 else klTerm (μ p) (μ₁ p.1 * μ₂ p.2)
        A + B = klProd + mi ∧ 0 ≤ mi ∧ klProd ≤ A + B) ∧
      (∀ {E : Type} [MeasurableSpace E] (μ ρ : Measure (E × E))
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
        (g : E × E → ℝ),
        ρ.map Prod.swap = ρ →
        klDiv μ ρ ≠ ⊤ →
        Measurable g →
        (∃ M : ℝ, ∀ p, |g p| ≤ M) →
        (∀ x y : E, g (x, y) = -g (y, x)) →
        ∫ p, g p ∂μ ≤
          4 * Real.sqrt ((∫ p, (max 0 (g p)) ^ 2 ∂μ) * (klDiv μ ρ).toReal))) := rfl

theorem thmAISAndCorollary : SuperquadVolLB.SpecGate.thmAISAndCorollaryStmt :=
  thm_ais_and_corollary

theorem thmAISAndCorollary_rfl : SuperquadVolLB.SpecGate.thmAISAndCorollaryStmt =
    ((∀ {n T : ℕ} {A C_B ell alpha alphaF : ℝ},
        0 < n → 0 < C_B → 0 < ell → 0 < alphaF → alphaF ≤ 1 →
        alpha ≤ (n : ℝ) ^ (-A) + alphaF →
        (n : ℝ) / 20 ≤
          4 * Real.sqrt (C_B * ell * ((n : ℝ) + (T : ℝ) * ell ^ 6 / (n : ℝ)) *
            (2 * Real.log (1 / alphaF) + 2 * Real.log ((T : ℝ) + 2))) →
        alpha ≤
          (n : ℝ) ^ (-A) +
            ((T : ℝ) + 2) *
              Real.exp (-(1 / (2 * 80 ^ 2 * C_B)) * (n : ℝ) ^ 2 /
                (ell * ((n : ℝ) + (T : ℝ) * ell ^ 6 / (n : ℝ))))) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Y : Ω → ℝ) {c : ℝ},
        Measurable Y → (∀ ω, 0 ≤ Y ω) → 0 < c →
        let alpha := ∫ ω, min 1 (Y ω) ∂P
        (P {ω | c ≤ Y ω}).toReal ≤ alpha / min 1 c) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Y : Ω → ℝ),
        Measurable Y → (∀ ω, 0 ≤ Y ω) →
        Integrable Y P → Integrable (fun ω => (Y ω) ^ 2) P →
        ∫ ω, Y ω ∂P = 1 →
        let alpha := ∫ ω, min 1 (Y ω) ∂P
        0 < alpha → alpha ≤ 1 / 2 →
        1 / (4 * alpha) - 1 ≤ (∫ ω, (Y ω) ^ 2 ∂P) - 1) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {m : ℕ} (Y : Fin m → Ω → ℝ) (γ : Fin m → ℝ) {alpha : ℝ},
        (∀ r, Measurable (Y r)) →
        (∀ r, 0 ≤ γ r) → (∑ r, γ r = 1) →
        (∀ r, (P {ω | (1 / 2 : ℝ) ≤ Y r ω}).toReal ≤ 2 * alpha) →
        (P {ω | (1 / 2 : ℝ) ≤ ∑ r, γ r * Y r ω}).toReal ≤ 2 * (m : ℝ) * alpha)) := rfl

theorem computableOracleAndCertsSound : SuperquadVolLB.SpecGate.computableOracleAndCertsSoundStmt :=
  computable_oracle_and_certs_sound

theorem computableOracleAndCertsSound_rfl : SuperquadVolLB.SpecGate.computableOracleAndCertsSoundStmt =
    ((∀ {n N : ℕ} (X Y : Fin N → Fin n → ℚ) (y : Fin (n + 1) → ℚ),
        inTwoBlockQ X Y y = true ↔
          twoBlockOracleQ X Y (Fin.init y) (y (Fin.last n)) =
            (⟨0, Nat.zero_lt_succ N⟩, ⟨0, Nat.zero_lt_succ N⟩)) ∧
      (∀ {n N q : ℕ} {α : Type} (alg : MembershipAlgQ (n + 1) α) (hq : alg.depth ≤ q)
        (X Y : Fin N → Fin n → ℚ),
        let ralg := compileMembershipToRowQ q alg hq
        outOfLeafQ ralg (evalRowTranscriptQ ralg X Y) = (evalMembershipQ alg X Y).1) ∧
      (∀ {n : ℕ} (g1 g2 h1 h2 : Fin n → ℚ), fourCornerCheckQ g1 g2 h1 h2 = true) ∧
      (∀ x s : ℚ, sixthMomentSOSQ x s = true) ∧
      (∀ {n N : ℕ} (X Y : Fin N → Fin n → ℚ) (y : Fin (n + 1) → ℚ),
        inTwoBlockQ X Y y = true ↔
          (fun i => (y i : ℝ)) ∈
            twoBlockPolytopeVec (fun i j => (X i j : ℝ)) (fun i j => (Y i j : ℝ))) ∧
      (coreRationalCertificatesQ = true)) := rfl

theorem verified_bundle :
    SuperquadVolLB.SpecGate.oracleCongruenceAndCompileStmt ∧
    SuperquadVolLB.SpecGate.lemCondIndepProductLeafStmt ∧
    SuperquadVolLB.SpecGate.lemGaussBasicStmt ∧
    SuperquadVolLB.SpecGate.lemPromiseGeomStmt ∧
    SuperquadVolLB.SpecGate.lemExtraCoordVolumeStmt ∧
    SuperquadVolLB.SpecGate.lemEllipsoidGeometryAndVolumeStmt ∧
    SuperquadVolLB.SpecGate.lemAngularDerivAndTiltingStmt ∧
    SuperquadVolLB.SpecGate.lemVarianceCoreToolsStmt ∧
    SuperquadVolLB.SpecGate.propInverseReductionStmt ∧
    SuperquadVolLB.SpecGate.psdEigenvalueClippingStmt ∧
    SuperquadVolLB.SpecGate.lemEnergyBoundStmt ∧
    SuperquadVolLB.SpecGate.lemRegressionAndTraceBoundStmt ∧
    SuperquadVolLB.SpecGate.lemFourCornerImpossibilityStmt ∧
    SuperquadVolLB.SpecGate.thmVolumeAmplificationAndQueryLBStmt ∧
    SuperquadVolLB.SpecGate.lemThm2EllipsoidAndConstantsStmt ∧
    SuperquadVolLB.SpecGate.thmRoundingTaskReductionsStmt ∧
    SuperquadVolLB.SpecGate.thmRoundingCubicLBStmt ∧
    SuperquadVolLB.SpecGate.lemF6FullChordDriftStmt ∧
    SuperquadVolLB.SpecGate.lemRademacherAndClippedMonotoneStmt ∧
    SuperquadVolLB.SpecGate.lemKLToolsStmt ∧
    SuperquadVolLB.SpecGate.thmAISAndCorollaryStmt ∧
    SuperquadVolLB.SpecGate.computableOracleAndCertsSoundStmt :=
  ⟨oracleCongruenceAndCompile, lemCondIndepProductLeaf, lemGaussBasic, lemPromiseGeom, lemExtraCoordVolume, lemEllipsoidGeometryAndVolume, lemAngularDerivAndTilting, lemVarianceCoreTools, propInverseReduction, psdEigenvalueClipping, lemEnergyBound, lemRegressionAndTraceBound, lemFourCornerImpossibility, thmVolumeAmplificationAndQueryLB, lemThm2EllipsoidAndConstants, thmRoundingTaskReductions, thmRoundingCubicLB, lemF6FullChordDrift, lemRademacherAndClippedMonotone, lemKLTools, thmAISAndCorollary, computableOracleAndCertsSound⟩

end SuperquadVolLB.MainTheorem
