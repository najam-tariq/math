import NT.DynamicalSystems.BasinCrisis.PhysicalSupportFoldApproach
import NT.DynamicalSystems.BasinCrisis.PhysicalFamilyContinuity
import NT.DynamicalSystems.BasinCrisis.MovingBarrierLawTransport

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section

variable {s α D : ℝ} {x : NewtonLimitState s}

theorem physicalQuotientNormalization_joint_continuous
    (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α)≤D) (hSmall : newtonAxisJetFactor 3 s*D≤1/2)
    {g : PhysicalSheetCenter→ℝ} (hg : ContDiff ℝ 3 g)
    (hgDeck : ∀ z, g (z+physicalSheetPhaseDeck)=g z) :
    Continuous (fun q : ℝ×State => Y.physicalQuotientNormalization hs hd hReal hRoom hSmall hg hgDeck q.1 q.2) := by
  let A (μ : ℝ) := Y.normalizedToPhysicalLift hs hd hRoom g μ
  let P (μ : ℝ) := Y.physicalQuotientNormalization hs hd hReal hRoom hSmall hg hgDeck μ
  have hDeck (μ : ℝ) : ExactPhysicalDeck (A μ) 1 :=
    (Y.actual_physical_coordinate_maps hs hd hReal hRoom hSmall hg hgDeck μ).2.2.1
  have hJ : Continuous (fun q : ℝ×LiftState => A q.1 q.2) := by
    obtain ⟨_,⟨hH,_⟩,⟨hu,_⟩⟩ := Y.real_axis_displacement_bounds hs hRoom 0
    let φ := Y.phaseHomeomorph hs hd hRoom
    let N := phaseHeightHomeomorph φ Y.criticalHeight Y.criticalLogScale hH.continuous hu.continuous
    let Z := sheetZeroHomeomorph g hg.continuous
    let J (q : ℝ×LiftState) := barrierFixedInput (q.1,Y.criticalAngleParameter) q.2
    have hIn : Continuous J := by unfold J barrierFixedInput; fun_prop
    have hOut : Continuous barrierFixedOutput := by unfold barrierFixedOutput; fun_prop
    change Continuous (barrierFixedOutput ∘ Z.symm ∘ N ∘ J)
    exact hOut.comp (Z.continuous_invFun.comp (N.continuous.comp hIn))
  change Continuous (fun q : ℝ×State => P q.1 q.2)
  have hQ := (IsOpenQuotientMap.id : IsOpenQuotientMap (id : ℝ→ℝ)).prodMap liftProjection_openQuotient
  apply hQ.continuous_comp_iff.mp
  have he : (fun q : ℝ×State => P q.1 q.2) ∘ Prod.map (id : ℝ→ℝ) liftProjection =
      liftProjection ∘ (fun q : ℝ×LiftState => A q.1 q.2) :=
    funext fun q => (quotientPhysicalLift_semiconj (hDeck q.1) q.2).symm
  rw [he]
  exact liftProjection_openQuotient.continuous.comp hJ

set_option maxHeartbeats 2400000 in
/-- The selected ergodic supports in original physical coordinates
approach each phase of the critical contact along the full sequence.
Each member uses its own normalization; the hypotheses are the
already isolated trapping and fold tests. -/
theorem actual_physical_selected_support_approaches_contact
    (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α)≤D) (hSmall : newtonAxisJetFactor 3 s*D≤1/2)
    (L : PhysicalSheetInput→LiftState) (hLC : Continuous L)
    {g : PhysicalSheetCenter→ℝ} (hg : ContDiff ℝ 3 g)
    (hgDeck : ∀ z, g (z+physicalSheetPhaseDeck)=g z)
    (degree : ℤ) (hD : ∀ μ, ExactPhysicalDeck (Y.frozenNormalizedLift hs hd hRoom L g μ) degree)
    (hα : Irrational α) (μ : ℕ→ℝ) (hμ : Tendsto μ atTop (𝓝 Y.criticalHeightParameter))
    (hRot : ∀ θ : ℝ,
      Y.frozenNormalizedLift hs hd hRoom L g Y.criticalHeightParameter (0,θ,0)=(0,θ+α,0))
    {l : ℝ→ℝ} (hl : Periodic l 1) (hls : ContDiff ℝ 2 l)
    (m : ℕ→ProbabilityMeasure State) (r d c M a : ℕ→ℝ) :
    let Ln (n : ℕ) := Y.frozenNormalizedLift hs hd hRoom L g (μ n)
    let F (n : ℕ) := quotientPhysicalLift (Ln n)
    let A (u : ℝ) := Y.physicalQuotientNormalization hs hd hReal hRoom hSmall hg hgDeck u
    (∀ n, MeasurePreserving (F n) (m n : Measure State) (m n : Measure State)) →
    (∀ n, MapsTo (F n) (movingUpperBand l) (movingUpperBand l)) →
    (∀ n, (m n : Measure State).support ⊆ movingUpperBand l) →
    (∀ n, ∃ p∈(m n : Measure State).support, p.1=0) →
    (∀ n θ z, z∈Icc (-2:ℝ) 2 → (Ln n (0,θ,z)).1=0) →
    (∀ n, 0<d n ∧ 0<c n ∧ 0<M n ∧ 0<a n ∧ PostcriticalOuterMargins (Ln n) (r n) (a n)) →
    (∀ n θ z, z∈Icc 0 (r n) → (Ln n (0,θ,z)).2.2≤z+M n*d n-(c n/2)*z^2) →
    (∀ n, Real.sqrt (4*M n/c n)*Real.sqrt (d n)≤r n) →
    Tendsto (fun n => Real.sqrt (4*M n/c n)*Real.sqrt (d n) + M n*d n) atTop (𝓝 0) →
    ∀ (θ : Circle) (ε : ℝ), 0<ε →
      ∀ᶠ n in atTop, ∃ p∈((m n : Measure State).map (A (μ n))).support,
        dist p (A Y.criticalHeightParameter (contact θ))<ε := by
  dsimp only
  intro hErg hTrap hSupp hMeet hAxis hPar hRun hBr hQ θ ε hε
  let Ls (u : ℝ) := Y.frozenNormalizedLift hs hd hRoom L g u
  let Q (n : ℕ) := Real.sqrt (4*M n/c n)*Real.sqrt (d n) + M n*d n
  let A (u : ℝ) := Y.physicalQuotientNormalization hs hd hReal hRoom hSmall hg hgDeck u
  let J (u : ℝ) : C(State,State) := ⟨quotientPhysicalLift (Ls u),
    quotientPhysicalLift_continuous
      (Y.frozenNormalizedLift_continuous_of_lift hs hd hRoom L hLC g hg.continuous u) (hD u)⟩
  have hJ := Y.frozenNormalizedQuotient_compact_open_continuous
    hs hd hRoom L hLC g hg.continuous degree hD
  have hP : ∀ n, let K := (m n : Measure State).support ∩ quotientCentreStrip 0 (Q n)
      K.Nonempty ∧ MapsTo (J (μ n)) K K ∧ ∀ p∈K, dist p (contact p.2.1)≤Q n := by
    intro n
    obtain ⟨hd',hc',hM,ha,hOut⟩ := hPar n
    have hInv := support_mapsTo_map (J (μ n)).continuous (m n : Measure State)
    change MapsTo (J (μ n)) (m n : Measure State).support
      ((m n : Measure State).map (quotientPhysicalLift (Ls (μ n)))).support at hInv
    rw [(hErg n).map_eq] at hInv
    exact precritical_support_positive_fold_piece (hD (μ n)) hl (hTrap n) (hAxis n)
      (hSupp n) ((movingUpperBand_compact hl hls).of_isClosed_subset
        (m n : Measure State).isClosed_support (hSupp n))
      hInv (hMeet n) hd' hc' hM ha hOut (hRun n) (hBr n)
  have hNear (η : ℝ) (hη : 0<η) := precritical_selected_support_approaches_contact
    (fun n => J (μ n)) (hJ.continuousAt.tendsto.comp hμ) hα
    (quotient_axis_rotation (hD Y.criticalHeightParameter) α hRot) m Q hQ hP θ η hη
  let Z (p : ℝ×State) := A p.1 p.2
  have hZ : Continuous Z :=
    Y.physicalQuotientNormalization_joint_continuous hs hd hReal hRoom hSmall hg hgDeck
  obtain ⟨η,hη,hClose⟩ := Metric.continuousAt_iff.mp hZ.continuousAt ε hε
  filter_upwards [hNear η hη, Metric.tendsto_nhds.mp hμ η hη] with n hn hnμ
  obtain ⟨q,hq,hqdist⟩ := hn
  refine ⟨A (μ n) q, support_mapsTo_map (A (μ n)).continuous _ hq,?_⟩
  change dist (Z (μ n,q)) (Z (Y.criticalHeightParameter,contact θ))<ε
  have hDist : dist ((μ n,q) : ℝ×State) (Y.criticalHeightParameter,contact θ)<η := by
    change max (dist (μ n) Y.criticalHeightParameter) (dist q (contact θ))<η
    exact max_lt hnμ hqdist
  exact hClose hDist

#print axioms physicalQuotientNormalization_joint_continuous
#print axioms actual_physical_selected_support_approaches_contact

end
end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end BasinCrisis
