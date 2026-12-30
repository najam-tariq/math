import NT.DynamicalSystems.BasinCrisis.ActualMovingBasinBoundary

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

open Set Function Filter
open scoped Topology
noncomputable section

variable {s α D : ℝ} {x : NewtonLimitState s}

theorem frozenNormalizedLift_joint_continuous
    (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1)
    (hRoom : dist x (newtonActiveSeed s α)≤D) (L : PhysicalSheetInput→LiftState)
    (hL : Continuous L) (g : PhysicalSheetCenter→ℝ) (hg : Continuous g) :
    Continuous (fun q : ℝ×LiftState => Y.frozenNormalizedLift hs hd hRoom L g q.1 q.2) := by
  let J (q : ℝ×LiftState) := barrierFixedInput (q.1,Y.criticalAngleParameter) q.2
  have hIn : Continuous J := by unfold J barrierFixedInput; fun_prop
  have hOut : Continuous barrierFixedOutput := by unfold barrierFixedOutput; fun_prop
  have hM : Continuous (physicalSheetMap L) := by unfold physicalSheetMap physicalSheetForwardCenter; fun_prop
  obtain ⟨_,⟨hH,_⟩,⟨hu,_⟩⟩ := Y.real_axis_displacement_bounds hs hRoom 0
  let φ := Y.phaseHomeomorph hs hd hRoom
  let N := phaseHeightHomeomorph φ Y.criticalHeight Y.criticalLogScale hH.continuous hu.continuous
  let Z := sheetZeroHomeomorph g hg
  change Continuous (barrierFixedOutput ∘ N.symm ∘ (Z ∘ physicalSheetMap L ∘ Z.symm) ∘ N ∘ J)
  exact hOut.comp (N.continuous_invFun.comp
    ((Z.continuous.comp (hM.comp Z.continuous_invFun)).comp (N.continuous.comp hIn)))

/-- The original normalized quotient maps vary continuously in
the compact-open topology as the physical height varies. -/
theorem frozenNormalizedQuotient_compact_open_continuous
    (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1)
    (hRoom : dist x (newtonActiveSeed s α)≤D) (L : PhysicalSheetInput→LiftState)
    (hL : Continuous L) (g : PhysicalSheetCenter→ℝ) (hg : Continuous g) (degree : ℤ)
    (hD : ∀ μ, ExactPhysicalDeck (Y.frozenNormalizedLift hs hd hRoom L g μ) degree) :
    Continuous (fun μ => (⟨quotientPhysicalLift (Y.frozenNormalizedLift hs hd hRoom L g μ),
      quotientPhysicalLift_continuous
        (Y.frozenNormalizedLift_continuous_of_lift hs hd hRoom L hL g hg μ) (hD μ)⟩ : C(State,State))) := by
  let T (q : ℝ×State) := quotientPhysicalLift (Y.frozenNormalizedLift hs hd hRoom L g q.1) q.2
  have hT : Continuous T := by
    have hQ := (IsOpenQuotientMap.id : IsOpenQuotientMap (id : ℝ→ℝ)).prodMap liftProjection_openQuotient
    apply hQ.continuous_comp_iff.mp
    have he : T ∘ Prod.map (id : ℝ→ℝ) liftProjection =
        liftProjection ∘ (fun q : ℝ×LiftState => Y.frozenNormalizedLift hs hd hRoom L g q.1 q.2) :=
      funext fun q => (quotientPhysicalLift_semiconj (hD q.1) q.2).symm
    rw [he]
    exact liftProjection_openQuotient.continuous.comp
      (Y.frozenNormalizedLift_joint_continuous hs hd hRoom L hL g hg)
  exact (⟨T,hT⟩ : C(ℝ×State,State)).curry.continuous

/-- For this actual family the compact-open convergence needed
for the positive centre cores follows from parameter convergence. -/
theorem actual_precritical_centre_cores_approach_contact
    (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1)
    (hRoom : dist x (newtonActiveSeed s α)≤D) (L : PhysicalSheetInput→LiftState)
    (hL : Continuous L) (g : PhysicalSheetCenter→ℝ) (hg : Continuous g)
    (degree : ℤ) (hD : ∀ μ, ExactPhysicalDeck (Y.frozenNormalizedLift hs hd hRoom L g μ) degree)
    (hα : Irrational α) (μ : ℕ→ℝ) (hμ : Tendsto μ atTop (𝓝 Y.criticalHeightParameter))
    (hRot : ∀ θ : ℝ,
      Y.frozenNormalizedLift hs hd hRoom L g Y.criticalHeightParameter (0,θ,0)=(0,θ+α,0))
    {l : ℝ→ℝ} (hl : Periodic l 1) (r d c C m M : ℕ→ℝ) (hr : ∀ n, r n≤1) :
    let Ls (n : ℕ) := Y.frozenNormalizedLift hs hd hRoom L g (μ n)
    (∀ n θ z, z∈Icc (-2:ℝ) 2 → (Ls n (0,θ,z)).1=0) →
    (∀ n, PrecriticalCenterBrackets (centreLiftStep (Ls n)) (r n) (d n) (c n) (C n) (m n) (M n)) →
    (∀ n, Real.sqrt (4*M n/c n)*Real.sqrt (d n)≤highTop) →
    Tendsto (fun n => Real.sqrt (4*M n/c n)*Real.sqrt (d n)) atTop (𝓝 0) →
    ∀ (θ : Circle) (ε : ℝ), 0<ε →
      ∀ᶠ n in atTop, ∃ p∈trapCore (quotientPhysicalLift (Ls n)) (movingUpperBand l), dist p (contact θ)<ε := by
  dsimp only
  intro hAxis hBracket hB hShrink
  have hFam := Y.frozenNormalizedQuotient_compact_open_continuous hs hd hRoom L hL g hg degree hD
  exact precritical_centre_cores_approach_contact
    (fun n => Y.frozenNormalizedLift hs hd hRoom L g (μ n))
    (fun n => Y.frozenNormalizedLift_continuous_of_lift hs hd hRoom L hL g hg (μ n))
    degree (fun n => hD (μ n)) (hFam.continuousAt.tendsto.comp hμ) hα
    (quotient_axis_rotation (hD Y.criticalHeightParameter) α hRot)
    hl r d c C m M hr hAxis hBracket hB hShrink

#print axioms frozenNormalizedLift_joint_continuous
#print axioms frozenNormalizedQuotient_compact_open_continuous
#print axioms actual_precritical_centre_cores_approach_contact

end
end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end BasinCrisis
