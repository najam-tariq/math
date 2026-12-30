import NT.DynamicalSystems.BasinCrisis.LiftProjectionVolume
import Mathlib.MeasureTheory.Measure.Support

namespace BasinCrisis

open Real Set Function MeasureTheory
open scoped Topology ENNReal BasinCrisis

noncomputable section

theorem nearby_circle_representative (a : ℝ) (θ : Circle) :
    ∃ b : ℝ, (b:Circle)=θ ∧ |b-a|=dist θ (a:Circle) := by
  obtain ⟨t,ht : (t:Circle)=θ⟩ := QuotientAddGroup.mk_surjective θ
  let j := round (t-a)
  let b := t-(j:ℝ)
  have hj : (((j:ℤ):ℝ):Circle)=0 :=
    (AddCircle.coe_eq_zero_iff _).2 ⟨j,by simp [zsmul_eq_mul]⟩
  refine ⟨b,?_,?_⟩
  · rw [show b=t-(j:ℝ) by rfl,AddCircle.coe_sub,hj,sub_zero,ht]
  · rw [←ht,dist_eq_norm,←AddCircle.coe_sub,AddCircle.norm_eq]
    simp only [inv_one,one_mul,mul_one,b,j]
    congr 1
    ring

private theorem circle_distance_of_close_representatives {a b : ℝ} (h : |a-b|≤1/2) :
    dist (a:Circle) (b:Circle)=|a-b| := by
  rw [dist_eq_norm,←AddCircle.coe_sub]
  exact (AddCircle.norm_coe_eq_abs_iff (p:=1) one_ne_zero).2
    (by simpa only [abs_one] using h)

/-- A positive-length set of parameters of a complete unit
plaque contains a positive-length local lift. Its horizontal
coordinate is the original parameter, and the lifted secants
satisfy the unit cone without a smoothness assumption. -/
theorem complete_plaque_local_lift {lo hi : ℝ} (Γ : HistoryCharts (BandState lo hi))
    (hWrap : Γ∈chartWrapSet (bandHorizontal lo hi))
    {K : Set PlaqueInterval} (hK : IsCompact K)
    (hPos : 0<(unitPlaqueLength : Measure PlaqueInterval) K)
    {aRadius : ℝ} (hRadius : 0<aRadius) (hSmall : 4*aRadius≤1) :
    ∃ (t : Set ℝ) (v : ℝ→CenterVector) (z₀ : CenterVector),
      0<(volume : Measure ℝ) t ∧
      (∀ x∈t, ∃ s∈K, s.val=x ∧ liftProjection (x,v x)=((Γ 0).1 s).val) ∧
      (∀ x∈t, ‖v x-z₀‖≤aRadius) ∧
      ∀ x∈t, ∀ y∈t, x<y → y-x≤2*aRadius ∧ ‖v y-v x‖≤y-x := by
  let m : Measure PlaqueInterval := unitPlaqueLength
  let mK := m.restrict K
  have hKm : 0 < mK K := by simpa only [mK,Measure.restrict_apply hK.measurableSet,inter_self] using hPos
  obtain ⟨s₀,hsK,hsSupp⟩ := mK.nonempty_inter_support_of_pos hKm
  have hBall : 0 < mK (Metric.ball s₀ aRadius) := by
    rw [Measure.support_eq_forall_isOpen] at hsSupp
    exact hsSupp _ (Metric.mem_ball_self hRadius) Metric.isOpen_ball
  let J := Metric.ball s₀ aRadius ∩ K
  let t : Set ℝ := Subtype.val '' J
  have hJm : MeasurableSet J := Metric.isOpen_ball.measurableSet.inter hK.measurableSet
  have ht : 0<(volume : Measure ℝ) t := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet] at hBall
    change 0<((volume : Measure ℝ).comap Subtype.val) J at hBall
    rw [comap_subtype_coe_apply measurableSet_Icc] at hBall
    exact hBall
  let z (s : PlaqueInterval) : State := ((Γ 0).1 s).val
  have hLip (s u : PlaqueInterval) : dist (z s) (z u)≤|(s:ℝ)-(u:ℝ)| := by
    have h := (Γ 0).2.dist_le_mul s u
    change dist (z s) (z u)≤(1:ℝ)*dist (s:ℝ) (u:ℝ) at h
    simpa only [one_mul,Real.dist_eq] using h
  have hAng (s u : PlaqueInterval) : dist (z s).2.1 (z u).2.1≤|(s:ℝ)-(u:ℝ)| :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hLip s u))
  have hHeight (s u : PlaqueInterval) : |(z s).2.2-(z u).2.2|≤|(s:ℝ)-(u:ℝ)| := by
    have h : dist (z s).2.2 (z u).2.2≤|(s:ℝ)-(u:ℝ)| :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (hLip s u))
    simpa only [Real.dist_eq] using h
  obtain ⟨a₀,ha₀ : (a₀:Circle)=(z s₀).2.1⟩ := QuotientAddGroup.mk_surjective (z s₀).2.1
  choose a ha haDist using fun s : PlaqueInterval => nearby_circle_representative a₀ (z s).2.1
  let vz (s : PlaqueInterval) : CenterVector := (a s,(z s).2.2)
  let z₀ : CenterVector := (a₀,(z s₀).2.2)
  let v (x : ℝ) := vz (unitize x)
  have hClose {s : PlaqueInterval} (hs : s∈J) : ‖vz s-z₀‖≤aRadius := by
    have h : |(s:ℝ)-(s₀:ℝ)|≤aRadius := by
      have hs' : dist s s₀<aRadius := hs.1
      exact (show |(s:ℝ)-(s₀:ℝ)|<aRadius from hs').le
    change max ‖a s-a₀‖ ‖(z s).2.2-(z s₀).2.2‖≤aRadius
    rw [Real.norm_eq_abs,Real.norm_eq_abs,haDist,ha₀]
    exact max_le ((hAng _ _).trans h) ((hHeight _ _).trans h)
  refine ⟨t,v,z₀,ht,?_,?_,?_⟩
  · rintro x ⟨s,hs,rfl⟩
    refine ⟨s,hs.2,rfl,?_⟩
    have hwrap : (z s).1=((s:ℝ):Circle) := hWrap s
    change (((s:ℝ):Circle),((a (unitize s):ℝ):Circle),(z (unitize s)).2.2)=z s
    rw [unitize_coe,ha,←hwrap]
  · rintro x ⟨s,hs,rfl⟩
    simpa only [v,unitize_coe] using hClose hs
  · rintro x ⟨s,hs,rfl⟩ y ⟨u,hu,rfl⟩ hsu
    have hS : |(s:ℝ)-(s₀:ℝ)|<aRadius := hs.1
    have hU : |(u:ℝ)-(s₀:ℝ)|<aRadius := hu.1
    have hab : |a u-a s|≤1/2 := by
      have h := abs_sub (a u-a₀) (a s-a₀)
      rw [sub_sub_sub_cancel_right] at h
      have hun := norm_fst_le (vz u-z₀)
      have hsn := norm_fst_le (vz s-z₀)
      change ‖a u-a₀‖≤‖vz u-z₀‖ at hun
      change ‖a s-a₀‖≤‖vz s-z₀‖ at hsn
      rw [Real.norm_eq_abs] at hun hsn
      linarith only [h,hun,hsn,hClose hu,hClose hs,hSmall]
    have hA := hAng u s
    rw [←ha u,←ha s,circle_distance_of_close_representatives hab] at hA
    have hDist := abs_sub ((u:ℝ)-(s₀:ℝ)) ((s:ℝ)-(s₀:ℝ))
    rw [sub_sub_sub_cancel_right,abs_of_nonneg (sub_nonneg.mpr hsu.le)] at hDist
    refine ⟨by linarith only [hDist,hS,hU],?_⟩
    have hz := hHeight u s
    rw [abs_of_nonneg (sub_nonneg.mpr hsu.le)] at hA hz
    simp only [v,unitize_coe]
    change max ‖a u-a s‖ ‖(z u).2.2-(z s).2.2‖≤(u:ℝ)-(s:ℝ)
    simpa only [Real.norm_eq_abs] using max_le hA hz

#print axioms complete_plaque_local_lift

end
end BasinCrisis
