import Witness.FlipMultiplierCriterion

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

def contactSlope (f : ℝ→ℝ) (k : ℕ) (u z : ℝ) : ℝ :=
  let R := physicalCycleReturn f k
  planePartial (1,0) (planePartial (0,1) R) (u,z) +
    planePartial (1,0) R (u,z)/2 * planePartial (0,1) (planePartial (0,1) R) (u,z)

theorem marked_contact_deriv {f X : ℝ→ℝ} {p u w : ℝ} {k : ℕ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hp : p<u) (hw : u<w)
    (hX : ContinuousOn X (Icc p w))
    (hper : ∀ a∈Icc p w, minimalPeriod (fun x => a*f x) (X a)=k)
    (hflip : deriv ((fun x => u*f x)^[k]) (X u)= -1) :
    HasDerivAt (fun a => deriv ((fun x => a*f x)^[k]) (X a)) (contactSlope f k u (X u)) u := by
  let R := physicalCycleReturn f k
  let D := fun a => deriv ((fun x => a*f x)^[k]) (X a)
  have hR := physicalCycleReturn_smooth hf k
  have hD (a : ℝ) : D a=planePartial (0,1) R (a,X a) := by
    simpa only [iteratedDeriv_one,iterate_one] using
      spaceSlice_iteratedDeriv_eq_planePartial hR 1 a (X a)
  have hfix (a : ℝ) (ha : a∈Icc p w) : R (a,X a)=X a := by
    change IsPeriodicPt (fun x => a*f x) k (X a)
    rw [←hper a ha]
    exact isPeriodicPt_minimalPeriod _ _
  have hI := Icc_mem_nhds hp hw
  obtain ⟨Y,_,_,hunique,_,hd⟩ := local_flip_multiplier_criterion hR
    (hfix u (mem_of_mem_nhds hI)) ((hD u).symm.trans hflip)
  have hC : ContinuousAt (fun a => (a,X a)) u :=
    continuousAt_id.prodMk (hX.continuousAt hI)
  have hs : HasDerivAt D (contactSlope f k u (X u)) u := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [hI,hC.tendsto.eventually hunique] with a ha he
    have hY : Y a=X a := he.mp (hfix a ha)
    exact (hD a).trans (congrArg (fun x => planePartial (0,1) R (a,x)) hY.symm)
  exact hs

/-- At a first neutral contact in the interior of a marked orbit graph,
the marking agrees locally with the smooth implicit branch. A positive
multiplier derivative is impossible, but zero is not excluded. -/
theorem first_contact_slope {f X : ℝ→ℝ} {p u w : ℝ} {k : ℕ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hp : p<u) (hw : u<w)
    (hX : ContinuousOn X (Icc p w))
    (hper : ∀ a∈Icc p w, minimalPeriod (fun x => a*f x) (X a)=k)
    (hatt : ∀ a∈Ico p u, |deriv ((fun x => a*f x)^[k]) (X a)|<1)
    (hflip : deriv ((fun x => u*f x)^[k]) (X u)= -1) :
    HasDerivAt (fun a => deriv ((fun x => a*f x)^[k]) (X a)) (contactSlope f k u (X u)) u ∧
      contactSlope f k u (X u)≤0 := by
  let D := fun a => deriv ((fun x => a*f x)^[k]) (X a)
  have hs : HasDerivAt D (contactSlope f k u (X u)) u := marked_contact_deriv hf hp hw hX hper hflip
  refine ⟨hs,?_⟩
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hs).1
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp),self_mem_nhdsWithin] with a ha hlt
  rw [slope_def_field,show D u= -1 from hflip]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (abs_lt.mp (hatt a ⟨le_of_lt ha,hlt⟩)).1.le)
    (sub_nonpos.mpr (le_of_lt hlt))

theorem last_contact_slope {f X : ℝ→ℝ} {p u w : ℝ} {k : ℕ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hp : p<u) (hw : u<w)
    (hX : ContinuousOn X (Icc p w))
    (hper : ∀ a∈Icc p w, minimalPeriod (fun x => a*f x) (X a)=k)
    (hrep : ∀ a∈Ioo u w, deriv ((fun x => a*f x)^[k]) (X a)< -1)
    (hflip : deriv ((fun x => u*f x)^[k]) (X u)= -1) :
    HasDerivAt (fun a => deriv ((fun x => a*f x)^[k]) (X a)) (contactSlope f k u (X u)) u ∧
      contactSlope f k u (X u)≤0 := by
  let D := fun a => deriv ((fun x => a*f x)^[k]) (X a)
  have hs : HasDerivAt D (contactSlope f k u (X u)) u := marked_contact_deriv hf hp hw hX hper hflip
  refine ⟨hs,?_⟩
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hs).2
  filter_upwards [Ioo_mem_nhdsGT hw] with t ht
  rw [slope_def_field,show D u= -1 from hflip]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hrep t ht).le) (sub_nonneg.mpr ht.1.le)

#print axioms marked_contact_deriv
#print axioms last_contact_slope
#print axioms first_contact_slope
end
end FeigenbaumTangency.LanfordFlipBox
