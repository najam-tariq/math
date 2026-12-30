import NT.DynamicalSystems.BasinCrisis.PhysicalSupportPlaques
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Dynamics.PeriodicPts.Defs

namespace BasinCrisis

open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

/-- A complete chart in the actual physical support has an
injective horizontal projection on its middle half. -/
theorem RealizedBandCenterLaw.physical_support_infinite
    {L : LiftState→LiftState} {F : State→State} {lo hi : ℝ}
    {hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi)}
    (D : RealizedBandCenterLaw L F lo hi hIn) :
    ((D.law.map measurable_subtype_coe.aemeasurable : ProbabilityMeasure State) :
      Measure State).support.Infinite := by
  obtain ⟨Γ,hWrap,_,hSupp⟩ := D.exists_complete_chart_in_physical_support
  obtain ⟨v,_,hv⟩ := complete_chart_middle_lift Γ hWrap
  let I := Ioo (1/4:ℝ) (3/4)
  let f (x : ℝ) := ((Γ 0).1 (unitize x)).val
  have hI : I.Infinite := Ioo_infinite (by norm_num)
  have hSub : I⊆Icc (1/4:ℝ) (3/4) := Ioo_subset_Icc_self
  have hInj : InjOn f I := by
    intro x hx y hy h
    unfold f at h
    rw [←hv x (hSub hx),←hv y (hSub hy)] at h
    have hc := congrArg Prod.fst h
    change (x:Circle)=(y:Circle) at hc
    have hxy : |x-y|≤1/2 := abs_le.mpr
      ⟨by linarith only [hx.1,hy.2],by linarith only [hy.1,hx.2]⟩
    have hnorm : ‖((x-y:ℝ):Circle)‖=|x-y| :=
      (AddCircle.norm_coe_eq_abs_iff (p:=1) one_ne_zero).2 (by simpa only [abs_one] using hxy)
    rw [AddCircle.coe_sub,hc,sub_self,norm_zero] at hnorm
    exact sub_eq_zero.mp (abs_eq_zero.mp hnorm.symm)
  exact (hI.image hInj).mono (by rintro _ ⟨x,_,rfl⟩; exact hSupp (unitize x))

/-- No positive period is possible when the orbit is dense in an
infinite support. -/
theorem not_periodic_of_dense_infinite_orbit
    {X : Type*} [TopologicalSpace X] [T1Space X]
    {F : X→X} {p : X} {S : Set X} (hS : S.Infinite)
    (hDense : closure (range fun n : ℕ => (F^[n]) p)=S) {n : ℕ} (hn : 0<n) :
    (F^[n]) p≠p := by
  intro hnEq
  have hnP : IsPeriodicPt F n p := hnEq
  let f (k : ℕ) := (F^[k]) p
  have hfin : (f '' (Iio n)).Finite := (finite_Iio n).image _
  have hsub : range f ⊆ f '' (Iio n) := by
    rintro _ ⟨k,rfl⟩
    exact ⟨k%n,Nat.mod_lt _ hn,hnP.iterate_mod_apply k⟩
  have he := closure_minimal hsub hfin.isClosed
  rw [hDense] at he
  exact hS (hfin.subset he)

#print axioms RealizedBandCenterLaw.physical_support_infinite
#print axioms not_periodic_of_dense_infinite_orbit

end
end BasinCrisis
