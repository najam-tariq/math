import Witness.BoundaryCollapse

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

/-- Match a reference orbit for k iterates, permitting contact with the
peak in the new orbit so that the relation is closed. -/
def Matches (f : ℝ→ℝ) (c a z : ℝ) (k : ℕ) (t x : ℝ) : Prop :=
  x∈Icc (0:ℝ) 1 ∧ ∀ j<k,
    0≤(physicalCycleReturn f j (t,x)-c)*(physicalCycleReturn f j (a,z)-c)

structure ReversingOrbit (f : ℝ→ℝ) (c a z : ℝ) (k : ℕ) : Prop where
  param : a∈Ioo (0:ℝ) 1
  start : z∈Icc (0:ℝ) 1
  period : minimalPeriod (fun y => a*f y) z=k
  avoids : ∀ j<k, physicalCycleReturn f j (a,z)≠c
  slope : cycleSlope f k (a,z)<0

variable {f : ℝ→ℝ} {c d a z t x y : ℝ} {k : ℕ}

theorem unit_maps (h : AppendixAShape f c d) (ht : t∈Ioo (0:ℝ) 1) :
    MapsTo (fun u => t*f u) (Icc (0:ℝ) 1) (Icc 0 1) := by
  intro u hu
  have h0 : 0≤f u := by
    rcases hu.1.eq_or_lt with e|e
    · rw [←e,h.left_zero]
    rcases hu.2.eq_or_lt with e'|e'
    · rw [e',h.right_zero]
    exact (h.interior_positive _ ⟨e,e'⟩).le
  have h1 : f u≤1 := by
    by_cases e : u=c
    · rw [e,h.peak_value]
    exact (h.strict_peak _ hu e).le
  exact ⟨mul_nonneg ht.1.le h0,(mul_le_of_le_one_right ht.1.le h1).trans ht.2.le⟩

private theorem order_step (h : AppendixAShape f c d)
    (ht : t∈Ioo (0:ℝ) 1) (ha : a∈Ioo (0:ℝ) 1)
    (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hz : z∈Ioo (0:ℝ) 1)
    (hn : z≠c) (hsx : 0≤(x-c)*(z-c)) (hsy : 0≤(y-c)*(z-c))
    {D : ℝ} (hD : 0≤D*(y-x)) :
    0≤a*deriv f z*D*(t*f y-t*f x) := by
  have hleft (hu : z<c) : 0≤deriv f z := by
    rw [←derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hu)]
    exact h.increasing.monotoneOn.derivWithin_nonneg
  rcases hn.lt_or_gt with hl|hr
  · have dx : x≤c := le_of_not_gt fun hc => hsx.not_gt
      (mul_neg_of_pos_of_neg (sub_pos.mpr hc) (sub_neg.mpr hl))
    have dy : y≤c := le_of_not_gt fun hc => hsy.not_gt
      (mul_neg_of_pos_of_neg (sub_pos.mpr hc) (sub_neg.mpr hl))
    rw [mul_assoc (a*deriv f z)]
    apply mul_nonneg (mul_nonneg ha.1.le (hleft hl))
    rcases mul_nonneg_iff.mp hD with h'|h'
    · exact mul_nonneg h'.1 (sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (h.increasing.monotoneOn ⟨hx.1,dx⟩ ⟨hy.1,dy⟩ (sub_nonneg.mp h'.2)) ht.1.le))
    · exact mul_nonneg_of_nonpos_of_nonpos h'.1 (sub_nonpos.mpr (mul_le_mul_of_nonneg_left
        (h.increasing.monotoneOn ⟨hy.1,dy⟩ ⟨hx.1,dx⟩ (sub_nonpos.mp h'.2)) ht.1.le))
  · have dx : c≤x := le_of_not_gt fun hc => hsx.not_gt
      (mul_neg_of_neg_of_pos (sub_neg.mpr hc) (sub_pos.mpr hr))
    have dy : c≤y := le_of_not_gt fun hc => hsy.not_gt
      (mul_neg_of_neg_of_pos (sub_neg.mpr hc) (sub_pos.mpr hr))
    have hd : deriv f z≤0 := by
      rw [←derivWithin_of_mem_nhds (Icc_mem_nhds hr hz.2)]
      exact h.decreasing.antitoneOn.derivWithin_nonpos
    rw [mul_assoc (a*deriv f z)]
    apply mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.1.le hd)
    rcases mul_nonneg_iff.mp hD with h'|h'
    · exact mul_nonpos_of_nonneg_of_nonpos h'.1 (sub_nonpos.mpr (mul_le_mul_of_nonneg_left
        (h.decreasing.antitoneOn ⟨dx,hx.2⟩ ⟨dy,hy.2⟩ (sub_nonneg.mp h'.2)) ht.1.le))
    · exact mul_nonpos_of_nonpos_of_nonneg h'.1 (sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (h.decreasing.antitoneOn ⟨dy,hy.2⟩ ⟨dx,hx.2⟩ (sub_nonpos.mp h'.2)) ht.1.le))

theorem exact_inside (h : AppendixAShape f c d) (hx : x∈Icc (0:ℝ) 1)
    (hp : 1 < minimalPeriod (fun u => t*f u) x) : x∈Ioo (0:ℝ) 1 := by
  let F := fun u => t*f u
  have hz : IsFixedPt F 0 := by simp [IsFixedPt,F,h.left_zero]
  have hzero := minimalPeriod_eq_one_iff_isFixedPt.mpr hz
  constructor
  · exact hx.1.lt_of_ne (by intro e; subst x; exact hp.ne hzero.symm)
  · refine hx.2.lt_of_ne fun e => ?_
    have hh : minimalPeriod F (F x)=minimalPeriod F x :=
      minimalPeriod_apply (minimalPeriod_pos_iff_mem_periodicPts.mp (zero_lt_one.trans hp))
    rw [show F x=0 by simp [F,e,h.right_zero],hzero] at hh
    exact hp.ne hh

theorem ReversingOrbit.anti (R : ReversingOrbit f c a z k)
    (h : AppendixAShape f c d) (hk : 1<k) (ht : t∈Ioo (0:ℝ) 1) :
    AntitoneOn ((fun u => t*f u)^[k]) {x | Matches f c a z k t x} := by
  intro x hx y hy hxy
  let F := fun u => a*f u
  let G := fun u => t*f u
  have hp : 1 < minimalPeriod F z := hk.trans_eq R.period.symm
  have hmem := minimalPeriod_pos_iff_mem_periodicPts.mp (zero_lt_one.trans hp)
  have hz (j : ℕ) : (F^[j]) z∈Ioo (0:ℝ) 1 :=
    exact_inside (t:=a) h ((unit_maps h R.param).iterate j R.start)
      (hp.trans_eq (minimalPeriod_apply_iterate hmem j).symm)
  have hf : Differentiable ℝ F :=
    (h.smooth.differentiable (by simp [shapeSmoothOrder])).const_mul a
  have step (j : ℕ) :
      deriv (F^[j+1]) z=a*deriv f ((F^[j]) z)*deriv (F^[j]) z := by
    rw [iterate_succ',deriv_comp z (hf _) (hf.iterate j _)]
    exact congrArg (fun u => u*deriv (F^[j]) z) (deriv_const_mul_field a)
  have aux (j : ℕ) (hj : j≤k) :
      0≤deriv (F^[j]) z*((G^[j]) y-(G^[j]) x) := by
    induction j with
    | zero => simpa using sub_nonneg.mpr hxy
    | succ j ih =>
      rw [step,iterate_succ_apply',iterate_succ_apply']
      exact order_step h ht R.param ((unit_maps h ht).iterate j hx.1)
        ((unit_maps h ht).iterate j hy.1) (hz j) (R.avoids j hj)
        (hx.2 j hj) (hy.2 j hj) (ih (by omega))
  exact le_of_not_gt fun hh => (aux k le_rfl).not_gt
    (mul_neg_of_neg_of_pos R.slope (sub_pos.mpr hh))

theorem ReversingOrbit.unique (R : ReversingOrbit f c a z k)
    (h : AppendixAShape f c d) (hk : 1<k) (ht : t∈Ioo (0:ℝ) 1)
    (hx : Matches f c a z k t x) (hy : Matches f c a z k t y)
    (hx' : physicalCycleReturn f k (t,x)=x) (hy' : physicalCycleReturn f k (t,y)=y) :
    x=y := by
  have hm := R.anti h hk ht
  change ((fun u => t*f u)^[k]) x=x at hx'
  change ((fun u => t*f u)^[k]) y=y at hy'
  rcases le_total x y with he|he
  · exact he.antisymm (hy'.symm.trans_le ((hm hx hy he).trans_eq hx'))
  · exact (hx'.symm.trans_le ((hm hy hx he).trans_eq hy')).antisymm he

#print axioms exact_inside
#print axioms ReversingOrbit.anti
#print axioms ReversingOrbit.unique
end
end FeigenbaumTangency.LanfordFlipBox
