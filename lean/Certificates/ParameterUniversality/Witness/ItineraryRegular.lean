import Witness.ItineraryOrder

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

variable {f : ℝ→ℝ} {c d a z t x p b : ℝ} {k : ℕ}

theorem ReversingOrbit.self_match (R : ReversingOrbit f c a z k) :
    Matches f c a z k a z :=
  ⟨R.start,fun _ _ => mul_self_nonneg _⟩

theorem avoids_in_gap (hfirst : firstNewAfter (fun t x => t*f x) c (k*2) p b)
    (hb : minimalPeriod (fun u => b*f u) c=k*2) (hk : 1<k)
    (ht : t∈Ioc p b) (hx : IsPeriodicPt (fun u => t*f u) k x) (j : ℕ) :
    physicalCycleReturn f j (t,x)≠c := by
  intro he
  have hcrit := hx.apply_iterate j
  change ((fun u => t*f u)^[j]) x=c at he
  rw [he] at hcrit
  have htb := ht.2.antisymm (hfirst.2 ⟨ht.1,hcrit.mul_const 2⟩)
  subst t
  have hle := hcrit.minimalPeriod_le (by omega)
  omega

/-- If a strict matching orbit had shorter period, shifting the
reference mark by that period would produce a second fixed point
with the reference itinerary. -/
theorem ReversingOrbit.exact (R : ReversingOrbit f c a z k)
    (h : AppendixAShape f c d) (hk : 1<k)
    (hx : Matches f c a z k t x) (hp : IsPeriodicPt (fun u => t*f u) k x)
    (havoid : ∀ j, physicalCycleReturn f j (t,x)≠c) :
    minimalPeriod (fun u => t*f u) x=k := by
  let T := fun u => t*f u
  let A := fun u => a*f u
  let l := minimalPeriod T x
  have hT : IsPeriodicPt T l x := isPeriodicPt_minimalPeriod _ _
  have hA : IsPeriodicPt A k z := by
    rw [←R.period]; exact isPeriodicPt_minimalPeriod _ _
  have hs (i : ℕ) : 0≤((T^[i]) x-c)*((A^[i]) z-c) := by
    rw [←hp.iterate_mod_apply i,←hA.iterate_mod_apply i]
    exact hx.2 _ (Nat.mod_lt i (by omega))
  have hshift : Matches f c a z k a ((A^[l]) z) := by
    refine ⟨(unit_maps h R.param).iterate l R.start,?_⟩
    intro j hj
    change 0≤((A^[j]) ((A^[l]) z)-c)*((A^[j]) z-c)
    rw [←iterate_add_apply]
    have h1 := hs (j+l)
    rw [iterate_add_apply T,hT.eq] at h1
    have hne : (T^[j]) x-c≠0 := sub_ne_zero.mpr (havoid j)
    have hh := mul_nonneg h1 (hs j)
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero hne)
    convert hh using 1
    ring
  have he : (A^[l]) z=z := R.unique h hk R.param hshift R.self_match (hA.apply_iterate l) hA
  have hle := (show IsPeriodicPt A l z from he).minimalPeriod_le
    (show 0<l from hp.minimalPeriod_pos (by omega))
  exact le_antisymm (hp.minimalPeriod_le (by omega)) (R.period.symm.trans_le hle)

theorem ReversingOrbit.near_match (R : ReversingOrbit f c a z k)
    (h : AppendixAShape f c d) (hk : 1<k)
    (hx : Matches f c a z k t x) (hp : IsPeriodicPt (fun u => t*f u) k x)
    (havoid : ∀ j, physicalCycleReturn f j (t,x)≠c) :
    ∀ᶠ w : ℝ×ℝ in 𝓝 (t,x), Matches f c a z k w.1 w.2 := by
  have hxi := exact_inside (t:=t) h hx.1 (hk.trans_eq (R.exact h hk hx hp havoid).symm)
  have hstep (j : ℕ) (hj : j∈Finset.range k) :
      ∀ᶠ w : ℝ×ℝ in 𝓝 (t,x), 0<(physicalCycleReturn f j w-c)*(physicalCycleReturn f j (a,z)-c) := by
    have hc : Continuous (fun w => (physicalCycleReturn f j w-c)*(physicalCycleReturn f j (a,z)-c)) :=
      ((physicalCycleReturn_smooth h.smooth j).continuous.sub continuous_const).mul continuous_const
    have hlt := (hx.2 j (Finset.mem_range.mp hj)).lt_of_ne
      (mul_ne_zero (sub_ne_zero.mpr (havoid j))
        (sub_ne_zero.mpr (R.avoids j (Finset.mem_range.mp hj)))).symm
    exact hc.continuousAt.tendsto.eventually (lt_mem_nhds hlt)
  filter_upwards [(Filter.eventually_all_finset _).2 hstep,
    (continuous_snd.continuousAt (x:=(t,x))).preimage_mem_nhds (Icc_mem_nhds hxi.1 hxi.2)]
    with w hw hwi
  exact ⟨hwi,fun j hj => (hw j (Finset.mem_range.mpr hj)).le⟩

theorem ReversingOrbit.regular (R : ReversingOrbit f c a z k)
    (h : AppendixAShape f c d) (hk : 1<k) (ht : t∈Ioo (0:ℝ) 1)
    (hx : Matches f c a z k t x) (hp : IsPeriodicPt (fun u => t*f u) k x)
    (havoid : ∀ j, physicalCycleReturn f j (t,x)≠c) :
    cycleSlope f k (t,x)≤0 := by
  have hc : ContinuousAt (fun y => (t,y)) x := continuousAt_const.prodMk continuousAt_id
  have hm : {y | Matches f c a z k t y}∈𝓝 x :=
    hc.tendsto.eventually (R.near_match h hk hx hp havoid)
  unfold cycleSlope
  rw [←derivWithin_of_mem_nhds hm]
  exact (R.anti h hk ht).derivWithin_nonpos

#print axioms avoids_in_gap
#print axioms ReversingOrbit.exact
#print axioms ReversingOrbit.regular
end
end FeigenbaumTangency.LanfordFlipBox
