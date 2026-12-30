import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFirstHigherIntervals

namespace AutonomousStrange.BaseProjective

open Set Function
noncomputable section

/-- The forward iterate has positive angular derivative in its seed
coordinate, for any fixed input phase. -/
theorem forwardSeed_deriv_pos (p : Parameter) (θ : UnitAddCircle) (M : ℕ) (u : ℝ) :
    ∃ d>0, HasCircleDerivAt (fun s : ℝ => (((baseReturn p)^[M]) (θ,(s:UnitAddCircle))).2) d u :=
  ⟨_,fiberJacobian_pos p θ M u,fiberJacobian_hasAngularDeriv p θ M u⟩

/-- The inverse iterate also has positive angular derivative in its
seed coordinate. Every step contributes a positive reciprocal Jacobian. -/
theorem backwardSeed_deriv_pos (p : Parameter) (θ : UnitAddCircle) (M : ℕ) (u : ℝ) :
    ∃ d>0, HasCircleDerivAt (fun s : ℝ => (((baseReturn p).symm^[M]) (θ,(s:UnitAddCircle))).2) d u := by
  rcases p with ⟨α,a,τ⟩
  let p : Parameter := (α,a,τ)
  induction M with
  | zero =>
    exact ⟨1,one_pos,HasCircleDerivAt.of_real (hasDerivAt_id u)⟩
  | succ n ih =>
    obtain ⟨d,hd,hD⟩ := ih
    let q := backPhaseOrbit p θ (n+1)
    obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective q
    let G (s : ℝ) := (((baseReturn p).symm^[n]) (θ,(s:UnitAddCircle))).2
    obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective (fiberBackward p q (G u))
    have hrep : fiberBackward (α,a,τ) (r:UnitAddCircle) (G u)=(v:UnitAddCircle) := by
      rw [show (r:UnitAddCircle)=q from hr]
      exact hv.symm
    have h := firstFiberBackward_curve_deriv α a
      (hasDerivAt_const u r) (hasDerivAt_const u τ) hD hrep
    simp only [mul_zero,add_zero,sub_zero] at h
    have he : (fun s : ℝ => (((baseReturn (α,a,τ)).symm^[n+1]) (θ,(s:UnitAddCircle))).2) =
        (fun s => fiberBackward (α,a,τ) (r:UnitAddCircle) (G s)) := by
      funext s
      rw [baseReturn_symm_succ_fiber,show (r:UnitAddCircle)=q from hr]
    rw [he]
    exact ⟨_,mul_pos (inv_pos.mpr (stretchJacobian_pos a v)) hd,h⟩

def contractingSeedLift (b : ℝ) : Set ℝ :=
  Icc (halfAngleCut b⁻¹) (1-halfAngleCut b⁻¹)

def expandingSeedLift (b : ℝ) : Set ℝ :=
  Icc (-halfAngleCut ((b⁻¹)^3)) (halfAngleCut ((b⁻¹)^3))

/-- The actual forward and inverse strip charts are increasing on
their closed seed intervals. Their extrema therefore come from
specified edge seeds, independent of phase and twist. -/
theorem firstStrip_realLifts_strictMonoOn_seeds (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M)
    {u : ℝ} (hu : (u:UnitAddCircle)∈firstCritical b τ) :
    let a := scaleAnisotropy b (by linarith)
    StrictMonoOn
      (fun s : ℝ => smallAngleLift (firstForwardStripCurve α a id (fun _ => τ) (s:UnitAddCircle) M u))
      (contractingSeedLift b) ∧
    StrictMonoOn
      (fun s : ℝ => smallAngleLift (firstBackwardStripCurve α a id (fun _ => τ) (s:UnitAddCircle) M u))
      (expandingSeedLift b) := by
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let F (s : ℝ) := firstForwardStripCurve α a id (fun _ => τ) (s:UnitAddCircle) M u
  let B (s : ℝ) := firstBackwardStripCurve α a id (fun _ => τ) (s:UnitAddCircle) M u
  have harcs := firstScale_arc_realization b (by linarith)
  have hF (s : ℝ) (hs : s∈contractingSeedLift b) :
      ∃ d>0, HasDerivAt (fun v => smallAngleLift (F v)) d s := by
    obtain ⟨d,hd,hD⟩ := forwardSeed_deriv_pos p
      ((u-((M-1:ℕ):ℝ)*α:ℝ):UnitAddCircle) M s
    change HasCircleDerivAt F d s at hD
    have hs' : (s:UnitAddCircle)∈firstContracting b := harcs.2 ▸ ⟨s,hs,rfl⟩
    exact ⟨d,hd,hD.smallAngleLift
      (firstForwardStripCurve_dist_zero_lt b hb hb₀ α id (fun _ => τ) hs' hM hτ hu hNR)⟩
  have hB (s : ℝ) (hs : s∈expandingSeedLift b) :
      ∃ d>0, HasDerivAt (fun v => smallAngleLift (B v)) d s := by
    obtain ⟨d,hd,hD⟩ := backwardSeed_deriv_pos p
      ((u+((M+1:ℕ):ℝ)*α:ℝ):UnitAddCircle) M s
    change HasCircleDerivAt B d s at hD
    have hs' : (s:UnitAddCircle)∈firstExpanding b := harcs.1 ▸ ⟨s,hs,rfl⟩
    exact ⟨d,hd,hD.smallAngleLift
      (firstBackwardStripCurve_dist_zero_lt b hb hb₀ α id (fun _ => τ) hs' M hu hNR)⟩
  change StrictMonoOn (fun v => smallAngleLift (F v)) (contractingSeedLift b) ∧
    StrictMonoOn (fun v => smallAngleLift (B v)) (expandingSeedLift b)
  constructor
  · exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hF s hs).choose_spec.2.continuousAt.continuousWithinAt)
      (fun s hs => (hF s (interior_subset hs)).choose_spec.2.deriv.symm ▸
        (hF s (interior_subset hs)).choose_spec.1)
  · exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hB s hs).choose_spec.2.continuousAt.continuousWithinAt)
      (fun s hs => (hB s (interior_subset hs)).choose_spec.2.deriv.symm ▸
        (hB s (interior_subset hs)).choose_spec.1)

def firstStripLowerDiff (b α : ℝ) (a : Pos) (r τ : ℝ→ℝ) (M : ℕ) (u : ℝ) : ℝ :=
  firstStripGraphDifference α a r τ (halfAngleCut b⁻¹:UnitAddCircle)
    (halfAngleCut ((b⁻¹)^3):UnitAddCircle) M u

def firstStripUpperDiff (b α : ℝ) (a : Pos) (r τ : ℝ→ℝ) (M : ℕ) (u : ℝ) : ℝ :=
  firstStripGraphDifference α a r τ ((1-halfAngleCut b⁻¹:ℝ):UnitAddCircle)
    ((-halfAngleCut ((b⁻¹)^3):ℝ):UnitAddCircle) M u

/-- The projection condition is exactly the pair of inequalities for
the two extreme strip differences at the four fixed edge seeds. -/
theorem firstOverlap_projection_iff_extreme_signs (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M)
    {u : ℝ} (hu : (u:UnitAddCircle)∈firstCritical b τ) :
    let a := scaleAnisotropy b (by linarith)
    (u:UnitAddCircle)∈Prod.fst '' firstOverlap b (α,a,τ) M ↔
      firstStripLowerDiff b α a id (fun _ => τ) M u ≤ 0 ∧
      0 ≤ firstStripUpperDiff b α a id (fun _ => τ) M u := by
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let lc := halfAngleCut b⁻¹
  let rc := 1-lc
  let re := halfAngleCut ((b⁻¹)^3)
  let le := -re
  let g (xy : UnitAddCircle × UnitAddCircle) :=
    firstStripGraphDifference α a id (fun _ => τ) xy.1 xy.2 M u
  let i : InitialArcLabel := (true,true)
  change _ ↔ g (↑lc,↑re)≤0 ∧ 0≤g (↑rc,↑le)
  have hz : (u:UnitAddCircle)∈Prod.fst '' firstOverlap b (α,a,τ) M ↔
      ∃ x∈firstContracting b, ∃ y∈firstExpanding b, g (x,y)=0 :=
    firstOverlap_projection_iff_graph_zero b α τ hb hτ hM hNR hu
  rw [hz]
  have harr := firstScale_arc_realization b (by linarith)
  have hc (z : UnitAddCircle) : z∈firstContracting b ↔
      ∃ s∈Icc lc rc, (s:UnitAddCircle)=z := by rw [harr.2]; rfl
  have he (z : UnitAddCircle) : z∈firstExpanding b ↔
      ∃ s∈Icc le re, (s:UnitAddCircle)=z := by rw [harr.1]; rfl
  have hcc : lc≤rc := by
    have hp := (halfAngleCut_mem (inv_nonneg.mpr hb₀.le)).2
    change lc≤1-lc
    linarith only [show lc≤1/2 from hp]
  have hee : le≤re := neg_le_self (halfAngleCut_mem (by positivity : 0≤(b⁻¹)^3)).1
  obtain ⟨hfc,hbe⟩ := firstStrip_realLifts_strictMonoOn_seeds b α τ hb hτ hM hNR hu
  constructor
  · rintro ⟨x,hx,y,hy,hxy⟩
    obtain ⟨s,hs,rfl⟩ := (hc x).mp hx
    obtain ⟨t,ht,rfl⟩ := (he y).mp hy
    change g (↑s,↑t)=0 at hxy
    rw [← hxy]
    exact ⟨sub_le_sub (hfc.monotoneOn (left_mem_Icc.mpr hcc) hs hs.1)
      (hbe.monotoneOn ht (right_mem_Icc.mpr hee) ht.2),
      sub_le_sub (hfc.monotoneOn hs (right_mem_Icc.mpr hcc) hs.2)
      (hbe.monotoneOn (left_mem_Icc.mpr hee) ht ht.1)⟩
  · rintro ⟨hlo,hhi⟩
    have hC : IsPreconnected (firstContracting b) := by
      rw [harr.2]
      exact isPreconnected_Icc.image _ (AddCircle.continuous_mk' 1).continuousOn
    have hE : IsPreconnected (firstExpanding b) := by
      rw [harr.1]
      exact isPreconnected_Icc.image _ (AddCircle.continuous_mk' 1).continuousOn
    have hg : Continuous g := by
      simpa only [g,orientedStripDifference,if_pos (show i.2=true from rfl)] using
        orientedStripDifference_continuous_seeds α τ a M i u
    have h₁ : (↑lc,↑re)∈firstContracting b ×ˢ firstExpanding b :=
      ⟨(hc _).mpr ⟨lc,left_mem_Icc.mpr hcc,rfl⟩,(he _).mpr ⟨re,right_mem_Icc.mpr hee,rfl⟩⟩
    have h₂ : (↑rc,↑le)∈firstContracting b ×ˢ firstExpanding b :=
      ⟨(hc _).mpr ⟨rc,right_mem_Icc.mpr hcc,rfl⟩,(he _).mpr ⟨le,left_mem_Icc.mpr hee,rfl⟩⟩
    obtain ⟨⟨x,y⟩,hxy,hz⟩ := (hC.prod hE).intermediate_value h₁ h₂ hg.continuousOn
      (show (0:ℝ)∈Icc (g (↑lc,↑re)) (g (↑rc,↑le)) from ⟨hlo,hhi⟩)
    exact ⟨x,hxy.1,y,hxy.2,hz⟩

#print axioms firstStrip_realLifts_strictMonoOn_seeds
#print axioms firstOverlap_projection_iff_extreme_signs

end
end AutonomousStrange.BaseProjective
