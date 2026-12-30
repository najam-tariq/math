import NT.DynamicalSystems.BasinCrisis.FiniteUnstableItinerary
import NT.DynamicalSystems.BasinCrisis.UnstablePhysicalBasin

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal BasinCrisis

noncomputable section

theorem local_crop_fixed_iterate_close {L : LiftState→LiftState} (hL : Continuous L)
    {p : LiftState} {r ρ : ℝ} (hρ : 0<ρ) (hrρ : r≤ρ)
    {κ : ℝ≥0} {T : LocalLiftGraphSpace p r ρ→LocalLiftGraphSpace p r ρ}
    (hT : ContractingWith κ T) {g : LocalLiftGraphSpace p r ρ} (hg : IsFixedPt T g)
    (k : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ N : ℕ, ∀ n≥N, ∀ (f : LocalLiftGraphSpace p r ρ) (x : LocalGraphBase r),
      dist (forwardLiftGraphPoint L p k ((T^[n]) f,x)) (forwardLiftGraphPoint L p k (g,x))<ε := by
  let S := Metric.closedBall p ρ
  have hS : IsCompact S := isCompact_closedBall _ _
  have hUC := hS.uniformContinuousOn_of_continuous (hL.iterate k).continuousOn
  obtain ⟨d,hd,hD⟩ := Metric.uniformContinuousOn_iff.1 hUC ε hε
  obtain ⟨N,hN⟩ := local_crop_transform_uniform_approach hρ.le hT hg d hd
  have hBall (f : LocalLiftGraphSpace p r ρ) (x : LocalGraphBase r) : liftGraphPoint p f x∈S := by
    change max (dist (p.1+x.val) p.1) (dist (f.val x) p.2)≤ρ
    rw [Real.dist_eq,add_sub_cancel_left]
    exact max_le ((abs_le.mpr x.property).trans hrρ) (f.property.1 x)
  exact ⟨N,fun n hn f x => hD _ (hBall _ _) _ (hBall _ _) (hN n hn f x)⟩

theorem liftProjection_add_deck_pair (q : LiftState) (j l : ℤ) :
    liftProjection (q+deckTranslation j l)=liftProjection q := by
  simp [liftProjection,deckTranslation]

set_option maxHeartbeats 900000 in
/-- One angular deck translation suffices on the whole small base piece.
The cone secants keep it on the same branch of the circle lift. -/
theorem match_small_cone_angle_lift
    (t : Set ℝ) (ht : t.Nonempty) (v z : ℝ→CenterVector)
    {a ε d u : ℝ} (ha : 0<a) (ha' : a≤1/16) (hε : 0≤ε) (hε' : ε≤a)
    (hV : ∀ x∈t, ∀ y∈t, x<y → y-x≤2*a ∧ ‖v y-v x‖≤y-x)
    (hT : t⊆Icc d u) (hLip : LipschitzOnWith 1 z (Icc d u))
    (hNear : ∀ x∈t, dist (liftProjection (x,z x)) (liftProjection (x,v x))≤ε) :
    ∃ l : ℤ, LipschitzOnWith 1 (fun x => z x-((l:ℝ),0)) (Icc d u) ∧
      ∀ x∈t, ‖(z x-((l:ℝ),0))-v x‖≤ε := by
  obtain ⟨x₀,hx₀⟩ := ht
  obtain ⟨u₀,hu₀,hD₀⟩ := nearby_circle_representative (v x₀).1 ((z x₀).1:Circle)
  have hSame : ((((z x₀).1-u₀):ℝ):Circle)=0 := by rw [AddCircle.coe_sub,hu₀,sub_self]
  obtain ⟨l,hl⟩ := (AddCircle.coe_eq_zero_iff _).mp hSame
  rw [zsmul_eq_mul,mul_one] at hl
  let z' (x : ℝ) := z x-((l:ℝ),0)
  have hZ : LipschitzOnWith 1 z' (Icc d u) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h := hLip.dist_le_mul x hx y hy
    rw [dist_eq_norm] at h ⊢
    simpa only [z',sub_sub_sub_cancel_right] using h
  have hPhys (x : ℝ) : liftProjection (x,z' x)=liftProjection (x,z x) := by
    have hEq : (x,z x)=((x,z' x):LiftState)+deckTranslation 0 l := by
      apply Prod.ext
      · simp [deckTranslation]
      · change z x = (z x-((l:ℝ),0))+((l:ℝ),0)
        rw [sub_add_cancel]
    rw [hEq,liftProjection_add_deck_pair]
  have hAngle (x : ℝ) (hx : x∈t) : dist ((z' x).1:Circle) ((v x).1:Circle)≤ε := by
    have h := hNear x hx
    rw [←hPhys x] at h
    exact (le_max_left _ _).trans ((le_max_right _ _).trans h)
  have hHeight (x : ℝ) (hx : x∈t) : |(z' x).2-(v x).2|≤ε := by
    have h := hNear x hx
    rw [←hPhys x] at h
    rw [←Real.dist_eq]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans h)
  have hAt : |(z' x₀).1-(v x₀).1|≤ε := by
    have he : (z' x₀).1=u₀ := by change (z x₀).1-(l:ℝ)=u₀; linarith only [hl]
    rw [he,hD₀]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (hNear x₀ hx₀))
  have hPiece (x : ℝ) (hx : x∈t) : |x-x₀|≤2*a ∧ ‖v x-v x₀‖≤|x-x₀| := by
    rcases lt_trichotomy x₀ x with h|rfl|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
      exact hV x₀ hx₀ x hx h
    · simp [ha.le]
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h.le),norm_sub_rev]
      exact hV x hx x₀ hx₀ h
  refine ⟨l,hZ,fun x hx => ?_⟩
  have hv : |(v x).1-(v x₀).1|≤2*a :=
    (norm_fst_le (v x-v x₀)).trans ((hPiece x hx).2.trans (hPiece x hx).1)
  have hz : |(z' x).1-(z' x₀).1|≤2*a := by
    have h := hZ.dist_le_mul x (hT hx) x₀ (hT hx₀)
    rw [dist_eq_norm,Real.dist_eq,NNReal.coe_one,one_mul] at h
    exact (norm_fst_le (z' x-z' x₀)).trans (h.trans (hPiece x hx).1)
  have hHalf : |(z' x).1-(v x).1|≤1/2 := by
    rw [show (z' x).1-(v x).1=((z' x).1-(z' x₀).1)+
      (((z' x₀).1-(v x₀).1)+((v x₀).1-(v x).1)) by ring]
    have hv' : |(v x₀).1-(v x).1|≤2*a := by rwa [abs_sub_comm]
    exact (abs_add_le _ _).trans ((add_le_add hz ((abs_add_le _ _).trans
      (add_le_add hAt hv'))).trans (by linarith only [ha',hε',hε]))
  have hArc : dist ((z' x).1:Circle) ((v x).1:Circle)=|(z' x).1-(v x).1| := by
    rw [dist_eq_norm,←AddCircle.coe_sub]
    exact (AddCircle.norm_coe_eq_abs_iff (p:=1) one_ne_zero).2 (by simpa only [abs_one] using hHalf)
  change max ‖(z' x).1-(v x).1‖ ‖(z' x).2-(v x).2‖≤ε
  rw [Real.norm_eq_abs,Real.norm_eq_abs,←hArc]
  exact max_le (hAngle x hx) (hHeight x hx)

#print axioms local_crop_fixed_iterate_close
#print axioms match_small_cone_angle_lift

end
end BasinCrisis
