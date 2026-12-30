import NT.DynamicalSystems.BasinCrisis.NewtonGaugeUniformDomain
import NT.DynamicalSystems.BasinCrisis.NewtonTubeCauchyJets

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function Filter Metric
open scoped Topology
noncomputable section

def entireLiteralAmbient (m δ ε η : ℝ) : NewtonDeckAmbient :=
  literalReferenceDeckAmbient m δ ε η univ isOpen_univ (mapsTo_univ _ _)

/-- The shared chart, specialized to the literal reference, agrees
with the zero-shear reference along the vertical axis. -/
theorem NewtonGaugeCoordinates.transport_literal_reference_axis
    {m δ : ℝ} (hm : 1 < m) (C : NewtonGaugeCoordinates m δ) (ε η W : ℝ) {S : Set ℝ}
    (hS : ∀ ν∈S, ∀ θ∈fourierStrip W, ∀ z μ : ℂ,
      (((θ,0,z),μ,(ν:ℂ)):NewtonParameterizedState)∈C.source) :
    GaugeAxisReferenceAgreement (C.transport (entireLiteralAmbient m δ ε η)) m ε η W S := by
  intro ν hν θ hθ z μ
  dsimp only
  let p : NewtonParameterizedState := ((θ,0,z),μ,(ν:ℂ))
  let z' := z-(ε:ℂ)*complexReferenceRadial z-(ε:ℂ)*μ
  let y : NewtonParameterizedState := ((θ+ν,0,z'),μ,(ν:ℂ))
  let T := complexReferenceGauge m δ
  let A := entireLiteralAmbient m δ ε η
  let B := C.transport A
  have hpC : p∈C.source := hS ν hν θ hθ z μ
  have hyC : y∈C.source := hS ν hν _ (strip_real_add_mem hθ ν) z' μ
  have hTp : T p=p := complexReferenceGauge_axis _ _ _ _ _ _
  have hTy : T y=y := complexReferenceGauge_axis _ _ _ _ _ _
  have hAp : A.passiveLift (T p)=y := by
    rw [hTp]
    exact complexAugmentedReference_axis_value _ _ _ _ _ _ _ _
  have hp : p∈B.tube := by
    refine ⟨hpC,mem_univ _,?_⟩
    change A.passiveLift (T p)∈T '' C.source
    rw [hAp]
    exact ⟨y,hyC,hTy⟩
  have hFull : B.passiveLift p=y := by
    have ee : C.inverse y=y := (congrArg C.inverse hTy).symm.trans (C.left_inv hyC)
    change ((C.inverse (A.passiveLift (T p))).1,p.2)=y
    rw [hAp,ee]
  have hValue : B.G p=complexLiteralReference m 0 ε η p :=
    (congrArg Prod.fst hFull).trans
      (congrArg Prod.fst (complexAugmentedReference_axis_value m 0 ε η θ z μ ν)).symm
  refine ⟨hp,hValue,?_⟩
  obtain ⟨F,hF₀,hFa,hFd,hFconj⟩ :=
    complex_reference_shear_free_germ m δ ε η θ z μ ν (referenceGaugeD_real_ne_zero hm ν)
  have hFy : F p=y := hF₀.trans (complexAugmentedReference_axis_value m 0 ε η θ z μ ν)
  have hFU : ∀ᶠ q in 𝓝 p, F q∈C.source :=
    hFa.continuousAt.preimage_mem_nhds (hFy.symm ▸ C.open_source.mem_nhds hyC)
  have hEq : B.G =ᶠ[𝓝 p] Prod.fst ∘ F := by
    filter_upwards [B.openTube.mem_nhds hp,hFU,hFconj] with q hq hFq hTF
    change (C.inverse (A.passiveLift (T q))).1=(F q).1
    have he : T (F q)=A.passiveLift (T q) := hTF
    rw [←he,C.left_inv hFq]
  have hJet := ((ContinuousLinearMap.fst ℂ NewtonFrameVec (ℂ × ℂ)).hasFDerivAt.comp p hFd)
  rw [show B.first p=fderiv ℂ B.G p from rfl,hEq.fderiv_eq]
  change fderiv ℂ ((ContinuousLinearMap.fst ℂ NewtonFrameVec (ℂ × ℂ)) ∘ F) p =
    complexReferenceAxisJet m 0 ε θ z
  rw [hJet.fderiv]
  rfl

/-- A positive sup tolerance on a single compact block of the
original map supplies all of the analytic seed errors in one
shared chart. The output controls values, the full first jet,
the angular first and second columns, and the two vertical
Hessian entries required by the literal mesh with shear zero. -/
theorem uniform_gauged_seed_tests_of_original_sup {m : ℝ} (hm : 1 < m)
    (δ ε η : ℝ) {a W lo hi : ℝ} (ha : a<W) :
    ∃ C : NewtonGaugeCoordinates m δ, ∃ r>0, ∃ K : Set NewtonParameterizedState,
      IsCompact K ∧ ∀ e>0, ∃ d>0, ∀ A : NewtonDeckAmbient,
        (∀ p, p+newtonAmbientDeck∈A.tube ↔ p∈A.tube) →
        (∀ p∈K, complexReferenceGauge m δ p∈A.tube) →
        (∀ p∈K, ‖A.G (complexReferenceGauge m δ p)-
          complexLiteralReference m δ ε η (complexReferenceGauge m δ p)‖≤d) →
        let B := C.transport A
        (∀ ν∈Icc lo hi, ∀ θ : ℂ, |θ.im|≤a → closedBall (newtonSeedInput ν θ) r⊆B.tube) ∧
        ∀ ν∈Ioo lo hi, ∀ θ : ℂ, |θ.im|≤a →
          let p := newtonSeedInput ν θ
          ‖B.G p-complexLiteralReference m 0 ε η p‖≤e ∧
          ‖B.first p-complexReferenceAxisJet m 0 ε θ 0‖≤e*(6/r) ∧
          ‖B.first p newtonAmbientAngleUnit-newtonTangentUnit‖≤e*(6/r) ∧
          ‖B.second p newtonAmbientAngleUnit‖≤e*(6/r)^2 ∧
          ‖B.second p ambientSlowDirection ambientFastDirection‖≤e*(6/r)^2 ∧
          ‖B.second p ambientSlowDirection ambientSlowDirection-(0,0,-(2*(ε:ℂ)))‖≤e*(6/r)^2 := by
  obtain ⟨C,hC⟩ := referenceGauge_common_coordinates hm δ W
    (isCompact_Icc (a:=lo) (b:=hi))
  let A₀ := entireLiteralAmbient m δ ε η
  let B₀ := C.transport A₀
  have hAxis : GaugeAxisReferenceAgreement B₀ m ε η W (Icc lo hi) :=
    C.transport_literal_reference_axis hm ε η W hC
  have hBall (ν) (hν : ν∈Icc lo hi) (z) (hz : z∈fourierStrip W) :
      newtonSeedInput ν z∈B₀.tube := (hAxis ν hν z hz 0 0).1
  have hd₀ : ∀ p, p+newtonAmbientDeck∈A₀.tube ↔ p∈A₀.tube := by intro p; exact iff_of_true (mem_univ _) (mem_univ _)
  obtain ⟨r,hr,K,hK,hKR,hUniform⟩ := C.transport_stable_uniform_seed_balls A₀ hd₀ ha
    (isCompact_Icc (a:=lo) (b:=hi)) hBall
  refine ⟨C,r,hr,K,hK,fun e he => ?_⟩
  obtain ⟨d,hd,hD⟩ := hUniform e he
  refine ⟨d,hd,fun A hDeck hA hClose => ?_⟩
  have h := hD A hDeck hA hClose
  dsimp only
  refine ⟨fun ν hν z hz p hp => (h ν hν z hz p hp).1,?_⟩
  intro ν hν θ hθ
  have hν' : ν∈Icc lo hi := Ioo_subset_Icc_self hν
  exact gauged_seed_tests_of_sup_ball hAxis hν (hθ.trans_lt ha) hr he.le
    (fun p hp => (h ν hν' θ hθ p (ball_subset_closedBall hp)).1)
    (fun p hp => (h ν hν' θ hθ p (ball_subset_closedBall hp)).2.1)
    (fun p hp => (h ν hν' θ hθ p (ball_subset_closedBall hp)).2.2)

#print axioms NewtonGaugeCoordinates.transport_literal_reference_axis
#print axioms uniform_gauged_seed_tests_of_original_sup

end
end CoupledNewtonData
end BasinCrisis
