import Witness.FlipMultiplierCriterion
import Mathlib.Topology.Order.IntermediateValue

namespace FeigenbaumTangency

open Filter Set
open scoped Topology
noncomputable section

/-- The sign of the fixed point residual on both spatial faces
and strict decrease give a unique continuous branch of interior
fixed points. Opposite multiplier signs at the end faces then
certify a multiplier-minus-one orbit in the parameter interior. -/
theorem marked_orbit_of_return_rectangle
    {R M : ℝ×ℝ→ℝ} {a b l r : ℝ} (hab : a<b) (hlr : l<r)
    (hR : ContinuousOn R (Icc a b ×ˢ Icc l r))
    (hM : ContinuousOn M (Icc a b ×ˢ Icc l r))
    (hFaces : ∀ t∈Icc a b, l<R (t,l) ∧ R (t,r)<r)
    (hAnti : ∀ t∈Icc a b, StrictAntiOn (fun x => R (t,x)-x) (Icc l r))
    (hLower : ∀ x∈Ioo l r, R (a,x)=x → M (a,x)< -1)
    (hUpper : ∀ x∈Ioo l r, R (b,x)=x → -1<M (b,x)) :
    ∃ X : ℝ→ℝ, ContinuousOn X (Icc a b) ∧
      (∀ t∈Icc a b, X t∈Ioo l r ∧ R (t,X t)=X t ∧
        ∀ y∈Icc l r, R (t,y)=y → y=X t) ∧
      ContinuousOn (fun t => M (t,X t)) (Icc a b) ∧
      M (a,X a)< -1 ∧ -1<M (b,X b) ∧ ∃ t∈Ioo a b, M (t,X t)= -1 := by
  let T := Icc a b
  let J := Icc l r
  let U := Ioo l r
  let H := fun z : ℝ×ℝ => R z-z.2
  have hH : ContinuousOn H (T ×ˢ J) := hR.sub continuous_snd.continuousOn
  have hLeft : l∈J := left_mem_Icc.mpr hlr.le
  have hRight : r∈J := right_mem_Icc.mpr hlr.le
  have ex (t : T) : ∃ x∈U, H (t,x)=0 := by
    have hc : ContinuousOn (fun x => H (t,x)) J := hH.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨t.property,hx⟩)
    have h0 : 0∈Icc (H (t,r)) (H (t,l)) := by
      obtain ⟨hy,hz⟩ := hFaces t t.property
      exact ⟨sub_nonpos.mpr hz.le,sub_nonneg.mpr hy.le⟩
    obtain ⟨x,hx,heq⟩ := intermediate_value_Icc' hlr.le hc h0
    refine ⟨x,⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩,heq⟩
    · intro he
      have hh : 0<H (t,l) := sub_pos.mpr (hFaces t t.property).1
      exact hh.ne' (he ▸ heq)
    · intro he
      have hh : H (t,r)<0 := sub_neg.mpr (hFaces t t.property).2
      exact hh.ne (he ▸ heq)
  choose u hu hzero using ex
  have huJ (t : T) : u t∈J := Ioo_subset_Icc_self (hu t)
  have hCont : Continuous u := by
    refine continuous_iff_continuousAt.mpr (fun t => ?_)
    change Tendsto u (𝓝 t) (𝓝 (u t))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let d := min (ε/2) (min ((u t-l)/2) ((r-u t)/2))
    have hd : 0<d := lt_min (half_pos hε)
      (lt_min (half_pos (sub_pos.mpr (hu t).1)) (half_pos (sub_pos.mpr (hu t).2)))
    have hε' : d<ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hL : u t-d∈J := by
      have hh : d≤(u t-l)/2 := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨by linarith only [hh,(hu t).1],by linarith only [hd,(hu t).2]⟩
    have hU : u t+d∈J := by
      have hh : d≤(r-u t)/2 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith only [hd,(hu t).1],by linarith only [hh,(hu t).2]⟩
    have hPos : 0<H (t,u t-d) := by
      have hcmp := hAnti t t.property hL (huJ t) (show u t-d<u t by linarith)
      exact (hzero t) ▸ hcmp
    have hNeg : H (t,u t+d)<0 := by
      have hcmp := hAnti t t.property (huJ t) hU (show u t<u t+d by linarith)
      exact (hzero t) ▸ hcmp
    have hC (x : ℝ) (hx : x∈J) : Continuous (fun y : T => H (y,x)) := by
      exact hH.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        (fun y => ⟨y.property,hx⟩)
    have hEP := ((hC (u t-d) hL).continuousAt (x:=t)).tendsto.eventually (Ioi_mem_nhds hPos)
    have hEN := ((hC (u t+d) hU).continuousAt (x:=t)).tendsto.eventually (Iio_mem_nhds hNeg)
    filter_upwards [hEP,hEN] with v hvP hvN
    have h1 : u t-d<u v := by
      by_contra! hh
      have hh' := (hAnti v v.property).antitoneOn (huJ v) hL hh
      change 0<H (v,u t-d) at hvP
      change H (v,u t-d) ≤ H (v,u v) at hh'
      rw [hzero] at hh'
      exact hvP.not_ge hh'
    have h2 : u v<u t+d := by
      by_contra! hh
      have hh' := (hAnti v v.property).antitoneOn hU (huJ v) hh
      change H (v,u t+d)<0 at hvN
      change H (v,u v) ≤ H (v,u t+d) at hh'
      rw [hzero] at hh'
      exact hvN.not_ge hh'
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [h1,h2,hε']
  let w : ℝ→ℝ := fun t => if h : t∈T then M (t,u ⟨t,h⟩) else 0
  have hwAt (t : ℝ) (ht : t∈T) : w t=M (t,u ⟨t,ht⟩) := dif_pos ht
  have hW : ContinuousOn w T := by
    have hB : Continuous (fun t : T => M (t,u t)) :=
      hM.comp_continuous (continuous_subtype_val.prodMk hCont) (fun t => ⟨t.property,huJ t⟩)
    rw [continuousOn_iff_continuous_restrict]
    have he : T.restrict w=(fun t : T => M (t,u t)) := funext fun t => hwAt t t.property
    rwa [he]
  have ha : a∈T := left_mem_Icc.mpr hab.le
  have hb : b∈T := right_mem_Icc.mpr hab.le
  have hwL : w a< -1 := by
    rw [hwAt a ha]
    exact hLower _ (hu ⟨a,ha⟩) (sub_eq_zero.mp (hzero ⟨a,ha⟩))
  have hwR : -1<w b := by
    rw [hwAt b hb]
    exact hUpper _ (hu ⟨b,hb⟩) (sub_eq_zero.mp (hzero ⟨b,hb⟩))
  obtain ⟨t,ht,hw⟩ := intermediate_value_Icc hab.le hW (show (-1:ℝ)∈Icc (w a) (w b) from
    ⟨hwL.le,hwR.le⟩)
  have hlt : a<t := ht.1.lt_of_ne (fun he => hwL.ne (he ▸ hw))
  have hrt : t<b := ht.2.lt_of_ne (fun he => hwR.ne' (he ▸ hw))
  let X := fun s => if h : s∈T then u ⟨s,h⟩ else 0
  have hX (s : ℝ) (hs : s∈T) : X s=u ⟨s,hs⟩ := dif_pos hs
  have hwX (s : ℝ) (hs : s∈T) : M (s,X s)=w s := by rw [hX s hs,hwAt s hs]
  refine ⟨X,?_,?_,hW.congr (fun s hs => hwX s hs),
    (hwX a ha).trans_lt hwL,hwR.trans_eq (hwX b hb).symm,
    t,⟨hlt,hrt⟩,(hwX t ht).trans hw⟩
  · rw [continuousOn_iff_continuous_restrict]
    have e : T.restrict X=u := funext fun z => hX z z.property
    rwa [e]
  · intro s hs
    rw [hX s hs]
    refine ⟨hu ⟨s,hs⟩,sub_eq_zero.mp (hzero ⟨s,hs⟩),?_⟩
    intro y hy hey
    exact (hAnti s hs).injOn hy (huJ ⟨s,hs⟩) ((sub_eq_zero.mpr hey).trans (hzero ⟨s,hs⟩).symm)

theorem neutral_orbit_of_return_rectangle
    {R M : ℝ×ℝ→ℝ} {a b l r : ℝ} (hab : a<b) (hlr : l<r)
    (hR : ContinuousOn R (Icc a b ×ˢ Icc l r))
    (hM : ContinuousOn M (Icc a b ×ˢ Icc l r))
    (hFaces : ∀ t∈Icc a b, l<R (t,l) ∧ R (t,r)<r)
    (hAnti : ∀ t∈Icc a b, StrictAntiOn (fun x => R (t,x)-x) (Icc l r))
    (hLower : ∀ x∈Ioo l r, R (a,x)=x → M (a,x)< -1)
    (hUpper : ∀ x∈Ioo l r, R (b,x)=x → -1<M (b,x)) :
    ∃ t∈Ioo a b, ∃ x∈Ioo l r, R (t,x)=x ∧ M (t,x)= -1 := by
  obtain ⟨X,_,hX,_,_,_,t,ht,he⟩ :=
    marked_orbit_of_return_rectangle hab hlr hR hM hFaces hAnti hLower hUpper
  have h := hX t (Ioo_subset_Icc_self ht)
  exact ⟨t,ht,X t,h.1,h.2.1,he⟩

#print axioms marked_orbit_of_return_rectangle
#print axioms neutral_orbit_of_return_rectangle
end
end FeigenbaumTangency
