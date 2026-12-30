import NT.DynamicalSystems.BasinCrisis.PhysicalSlabExtension

namespace BasinCrisis

open Set Metric Function Filter
open scoped Topology BoundedContinuousFunction
noncomputable section

theorem physicalSlabLocalLift_map_eq_of_inner (k : ℕ) (δ ε η : ℝ)
    {c : PhysicalSheetSlabCoordinates} (b : ContDiffBump c) (L : PhysicalSheetInput→LiftState)
    {p : PhysicalSheetInput} (hp : physicalSheetSlabProjection p ∈ closedBall c b.rIn) :
    physicalSheetMap (physicalSlabLocalLift k δ ε η b L) p=physicalSheetMap L p := by
  have h := physicalSlabLocalLift_eq_of_inner k δ ε η b L hp
  unfold physicalSheetMap physicalSheetForwardCenter
  rw [h]

theorem physicalSlabLocalLift_map_fderiv_of_inner (k : ℕ) (δ ε η : ℝ)
    {c : PhysicalSheetSlabCoordinates} (b : ContDiffBump c) (L : PhysicalSheetInput→LiftState)
    {p : PhysicalSheetInput} (hp : p ∈ physicalLocalCylinder c b.rIn) :
    fderiv ℝ (physicalSheetMap (physicalSlabLocalLift k δ ε η b L)) p =
      fderiv ℝ (physicalSheetMap L) p := by
  have h := physicalSlabLocalLift_eventuallyEq_of_inner k δ ε η b L hp
  have he : physicalSheetMap (physicalSlabLocalLift k δ ε η b L) =ᶠ[𝓝 p] physicalSheetMap L := by
    filter_upwards [h] with q hq
    unfold physicalSheetMap physicalSheetForwardCenter
    rw [hq]
  exact he.fderiv_eq

/-- The actual local lift admits the smooth graph construction
from an open slab bound. The graph is phase-periodic and is locally
invariant for the original map wherever its input is in the inner slab.
Every bounded orbit of the original map that stays there is captured. -/
theorem physical_smooth_sheet_from_local_slab (δ ε η : ℝ)
    (b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)) :
    ∃ (K : ℕ) (A : ℝ), 1 ≤ A ∧ ∀ (c : PhysicalSheetSlabCoordinates) (b : ContDiffBump c),
      b.rIn=b0.rIn → b.rOut=b0.rOut → ∀ R > b.rOut,
      ∀ k ≥ K, ∀ (L : PhysicalSheetInput→LiftState) (w τ σ : ℝ),
      0 < w → w ≤ 1 → 0 ≤ τ → τ ≤ 1 → 0 ≤ σ → 16*A*σ ≤ w → 16*A*σ ≤ τ →
      ContDiffOn ℝ 4 L (physicalLocalCylinder c R) →
      (∀ p ∈ physicalLocalCylinder c R, ∀ j : ℕ, j ≤ 4 →
        ‖iteratedFDeriv ℝ j (L-physicalReferenceFamily k δ ε η) p‖ ≤ σ) →
      (∀ p ∈ physicalLocalCylinder c R, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0)) →
      ∃ S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ,
        (∀ z, S.graph (z+physicalSheetPhaseDeck)=S.graph z) ∧
        (∀ z, let p : PhysicalSheetInput := (z,S.graph z)
          physicalSheetSlabProjection p ∈ closedBall c b.rIn →
          (physicalSheetMap L p).2 = S.graph (physicalSheetMap L p).1) ∧
        (∀ (p : ℕ→PhysicalSheetInput) C,
          (∀ n, p (n+1)=physicalSheetMap L (p n)) →
          (∀ n, physicalSheetSlabProjection (p n) ∈ closedBall c b.rIn) →
          (∀ n, |(p n).2| ≤ C) → ∀ n, (p n).2=S.graph (p n).1) := by
  obtain ⟨K,hK⟩ := physical_smooth_zero_sheet δ ε η
  obtain ⟨A,hA,hJet⟩ := physicalSlabLocalLift_jet_bounds_uniform b0
  refine ⟨K,A,hA,fun c b hi ho R hR k hk L w τ σ hw hw1 ht ht1 hσ hσw hσt hL hBounds hDeck => ?_⟩
  let F := physicalSlabLocalLift k δ ε η b L
  obtain ⟨hF,hP,hY⟩ := hJet c b hi ho k δ ε η R σ L hR hσ hL hBounds
  have hρ : 0 ≤ 16*A*σ := by positivity
  obtain ⟨S⟩ := hK k hk F w τ (16*A*σ) hF hw hw1 ht ht1 hρ hσw hσt hP
    (fun p j _ hj => hY p j hj)
  refine ⟨S,S.phase_periodic (physicalSlabLocalLift_phase_deck k δ ε η b hR L hDeck),?_,?_⟩
  · intro z
    dsimp only
    intro hp
    rw [← physicalSlabLocalLift_map_eq_of_inner k δ ε η b L hp]
    exact S.invariant z
  · intro p C hp hInner hBound
    exact S.captures p C (fun n => (hp n).trans
      (physicalSlabLocalLift_map_eq_of_inner k δ ε η b L (hInner n)).symm) hBound

namespace CoupledNewtonData

private theorem physicalSlabProjection_dist_seed (p : PhysicalSheetInput) (θ α : ℝ) :
    dist (physicalSheetSlabProjection p) (0,(0,α)) ≤
      dist (physicalInputNewton p) (newtonSeedInput α (θ:ℂ)) := by
  rw [dist_eq_norm,dist_eq_norm]
  change max ‖p.1.1.2-0‖ (max ‖p.1.2.1-0‖ ‖p.1.2.2-α‖) ≤
    max (max ‖(p.1.1.1:ℂ)-(θ:ℂ)‖ (max ‖(p.2:ℂ)-0‖ ‖(p.1.1.2:ℂ)-0‖))
      (max ‖(p.1.2.1:ℂ)-0‖ ‖(p.1.2.2:ℂ)-(α:ℂ)‖)
  simp only [sub_zero,← Complex.ofReal_sub,Complex.norm_real]
  exact max_le (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) (le_max_right _ _)

theorem NewtonLimitState.AnalyticRead.physicalCircle_in_local_slab
    {s α D r : ℝ} {x : NewtonLimitState s} (Y : x.AnalyticRead)
    (hs : 0 < s) (hReal : x.Real) (hRoom : dist x (newtonActiveSeed s α) ≤ D)
    (hDr : D < r) (θ : ℝ) :
    Y.physicalCircleInput θ ∈ physicalLocalCylinder (0,(0,α)) r := by
  have h := physicalSlabProjection_dist_seed (Y.physicalCircleInput θ) θ α
  rw [Y.physicalCircleInput_eq_trace hs hReal θ] at h
  exact (h.trans (x.tracePath_seed_dist hRoom (stripRealPoint hs θ))).trans_lt hDr

/-- The physical orbit read from the analytic continuation lies
on the local sheet of the original lift: the extension is irrelevant
throughout its orbit and agrees on real neighborhoods of the orbit. -/
theorem NewtonLimitState.AnalyticRead.on_local_physical_sheet
    {s α D w τ δ ε η : ℝ} {k : ℕ} {x : NewtonLimitState s} (Y : x.AnalyticRead)
    {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState}
    (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates)) (hs : 0 < s)
    (hReal : x.Real) (hRoom : dist x (newtonActiveSeed s α) ≤ D) (hD : D < b.rIn)
    (S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ)
    (hTube : ∀ z : fourierStrip s, x.tracePath z ∈ A.tube)
    (hConj : ∀ z : fourierStrip s, A.G (x.tracePath z)=x.traceLift ((z:ℂ)+(α:ℂ)))
    (hSame : ∀ p : PhysicalSheetInput, physicalInputNewton p ∈ A.tube →
      L p = physicalReadNewton (A.G (physicalInputNewton p))) (θ : ℝ) :
    (Y.physicalCircleInput θ).2=S.graph (Y.physicalCircleInput θ).1 ∧
      (physicalSheetMap (physicalSlabLocalLift k δ ε η b L)) =ᶠ[𝓝 (Y.physicalCircleInput θ)]
        physicalSheetMap L := by
  let F := physicalSlabLocalLift k δ ε η b L
  let f (n : ℕ) : ℝ := θ+(n:ℝ)*α
  let p (n : ℕ) := Y.physicalCircleInput (f n)
  have hf (n : ℕ) : f (n+1)=f n+α := by
    dsimp only [f]
    push_cast
    ring
  have hInner (t : ℝ) : Y.physicalCircleInput t ∈ physicalLocalCylinder (0,(0,α)) b.rIn :=
    Y.physicalCircle_in_local_slab hs hReal hRoom hD t
  have hStep (n : ℕ) : p (n+1)=physicalSheetMap F (p n) := by
    change Y.physicalCircleInput (f (n+1))=physicalSheetMap F (Y.physicalCircleInput (f n))
    rw [hf,physicalSlabLocalLift_map_eq_of_inner k δ ε η b L
      (ball_subset_closedBall (hInner (f n)))]
    exact (Y.physicalCircle_step_full hs hReal hTube hConj hSame (f n)).symm
  have hBound (t : ℝ) : |(Y.physicalCircleInput t).2| ≤ ‖Y.k.2.1.val‖ := by
    have hm : (t:ℂ) ∈ fourierStrip s := (stripRealPoint hs t).property
    change |(stripExtend Y.k.2.1.val (t:ℂ)).re| ≤ _
    rw [stripExtend_apply _ hm]
    exact (Complex.abs_re_le_norm _).trans (Y.k.2.1.val.norm_coe_le_norm _)
  refine ⟨?_,?_⟩
  · simpa only [p,f,Nat.cast_zero,zero_mul,add_zero] using
      S.captures p _ hStep (fun n => hBound (f n)) 0
  · have h := physicalSlabLocalLift_eventuallyEq_of_inner k δ ε η b L (hInner θ)
    filter_upwards [h] with q hq
    unfold physicalSheetMap physicalSheetForwardCenter
    rw [hq]

#print axioms physicalSlabLocalLift_map_fderiv_of_inner
#print axioms physical_smooth_sheet_from_local_slab
#print axioms NewtonLimitState.AnalyticRead.on_local_physical_sheet

end CoupledNewtonData
end
end BasinCrisis
