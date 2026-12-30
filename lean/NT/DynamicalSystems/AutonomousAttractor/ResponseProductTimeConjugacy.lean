import NT.DynamicalSystems.AutonomousAttractor.ResponseProductIdentification

namespace AutonomousStrange.BaseProjective

open Function Filter Set
open scoped Topology
noncomputable section

open ResponseTriangular

variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) {B : ℝ} (hB : 0≤B)
  (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹)

local notation "C" => productRoof p β i hQ c hB hR
local notation "D" => liftedReturnClock p β i hQ c hB hR
local notation "M" => RoofClock.RoofSpace (C)

theorem productRoof_reduce (v : V) : (C).roof (reduceSection v)=cosineRoof Q c v.1.2 :=
  circleRoof_coe Q c v.1.2

theorem liftedSectionReturn_inv_projects (v : V) :
    reduceSection ((liftedSectionReturn p β i).symm v)=sectionBackward p β i (reduceSection v) := by
  have h := liftedSectionReturn_projects p β i ((liftedSectionReturn p β i).symm v)
  rw [Homeomorph.apply_symm_apply] at h
  rw [h,sectionBackward_return]

/-- The entire signed lifted section orbit projects to the actual section
orbit in the abstract suspension. -/
theorem liftedClock_iterate_projects (v : V) (n : ℤ) :
    reduceSection ((D).iterate n v)=(C).iterate n (reduceSection v) := by
  induction n using Int.induction_on with
  | zero => rw [RoofClock.iterate_zero,RoofClock.iterate_zero]
  | succ k ih =>
    rw [RoofClock.iterate_add,RoofClock.iterate_add]
    have hD (w : V) : (D).iterate 1 w=liftedSectionReturn p β i w := by
      simp [RoofClock.iterate,liftedReturnClock]
    have hC (w : SectionState) : (C).iterate 1 w=sectionReturn p β i w := by
      simp [RoofClock.iterate,productRoof,responseRoofClock,sectionHomeomorph]
    rw [hD,hC,liftedSectionReturn_projects,ih]
  | pred k ih =>
    rw [sub_eq_add_neg,RoofClock.iterate_add,RoofClock.iterate_add]
    have hD (w : V) : (D).iterate (-1) w=(liftedSectionReturn p β i).symm w := by
      simp [RoofClock.iterate,liftedReturnClock,Equiv.Perm.inv_def]
    have hC (w : SectionState) : (C).iterate (-1) w=sectionBackward p β i w := by
      simp [RoofClock.iterate,productRoof,responseRoofClock,sectionHomeomorph,Equiv.Perm.inv_def]
    rw [hD,hC,liftedSectionReturn_inv_projects,ih]

theorem liftedClock_height_projects (v : V) (n : ℤ) :
    (C).height (reduceSection v) n=(D).height v n := by
  induction n using Int.induction_on with
  | zero => rw [RoofClock.height_zero,RoofClock.height_zero]
  | succ k ih =>
    rw [RoofClock.height_succ,RoofClock.height_succ,ih,← liftedClock_iterate_projects,
      productRoof_reduce]
    rfl
  | pred k ih =>
    have hc := (C).height_succ (reduceSection v) (-(k:ℤ)-1)
    have hd := (D).height_succ v (-(k:ℤ)-1)
    rw [sub_add_cancel,← liftedClock_iterate_projects,productRoof_reduce] at hc
    rw [sub_add_cancel] at hd
    change (D).height v (-↑k)=(D).height v (-↑k-1)+cosineRoof Q c ((D).iterate (-↑k-1) v).1.2 at hd
    linarith only [hc,hd,ih]

theorem liftedClock_index_projects (v : V) (a : ℝ) :
    (C).indexAt (reduceSection v) a=(D).indexAt v a := by
  apply (C).indexAt_eq
  · rw [liftedClock_height_projects]
    exact ((D).indexAt_spec v a).1
  · rw [liftedClock_height_projects]
    exact ((D).indexAt_spec v a).2

theorem liftedClock_move_projects (v : V) (a t : ℝ) :
    reduceClock ((D).move t (v,a))=(C).move t (reduceSection v,a) := by
  unfold RoofClock.move
  change reduceClock ((D).branch t ((D).indexAt v (a+t)) (v,a)) =
    (C).branch t ((C).indexAt (reduceSection v) (a+t)) (reduceSection v,a)
  rw [liftedClock_index_projects]
  apply Prod.ext
  · exact liftedClock_iterate_projects p β i hQ c hB hR v _
  · change a+t-(D).height v _=a+t-(C).height (reduceSection v) _
    rw [liftedClock_height_projects]

theorem clockAt_reduce (v : V) :
    clockAt p β i hQ c hB hPulse hR (reduceSection v) =
      passageTimeHomeomorph hB hPulse (hR v.1.2) := by
  apply Homeomorph.ext
  intro s
  rw [clockAt_apply,productRoof_reduce]
  rfl

theorem roofToProduct_normalize_of_passage (v : V) (a : ℝ)
    (ha : 0≤a ∧ a<cosineRoof Q c v.1.2) :
    roofToProduct p β i hQ c hB hPulse hR ((C).normalize (reduceSection v,a)) =
      passageProject (passageSolution p β i Q c hB hPulse hR v a) := by
  have hb : InRoof (C).roof (reduceSection v,a) := by
    change 0≤a ∧ a<(C).roof (reduceSection v)
    rwa [productRoof_reduce]
  have he : (C).normalize (reduceSection v,a) = ⟨(reduceSection v,a),hb⟩ :=
    RoofClock.RoofSpace.ext ((C).move_zero _ hb)
  rw [he]
  let g := passageTimeHomeomorph hB hPulse (hR v.1.2)
  change (isotopyForward p β i ((clockAt p β i hQ c hB hPulse hR (reduceSection v)).symm a)
    (reduceSection v), ((clockAt p β i hQ c hB hPulse hR (reduceSection v)).symm a:UnitAddCircle)) =
    (reduceSection (isoLiftForward p β i (g.symm a) v),(g.symm a:UnitAddCircle))
  rw [clockAt_reduce,isoLiftForward_projects]

theorem productToRoof_value_lift (z : ℝ×V) :
    (productToRoof p β i hQ c hB hPulse hR (passageProject z)).val =
      (reduceSection (initialSectionLift p β i z),initialPassageAge p β i (Q := Q) c z) := by
  change (isotopyBackward p β i (unitPhase (z.1:UnitAddCircle)) (reduceSection z.2),
    clockAt p β i hQ c hB hPulse hR
      (isotopyBackward p β i (unitPhase (z.1:UnitAddCircle)) (reduceSection z.2)) (unitPhase (z.1:UnitAddCircle))) = _
  rw [unitPhase_eq_fract,← isoLiftBackward_projects,clockAt_apply,productRoof_reduce]
  rfl

theorem passageProject_shiftPhase (m : ℤ) (z : ℝ×V) :
    passageProject (shiftPhase m z)=passageProject z := by
  apply Prod.ext
  · change reduceSection (z.2+0)=_
    rw [add_zero]
    rfl
  · change ((z.1+(m:ℝ):ℝ):UnitAddCircle)=(z.1:UnitAddCircle)
    exact circle_add_deck z.1 (BaseSine.coe_int_circle m)

/-- The explicit global product trajectory is the abstract suspension
time action expressed through the product identification, with the same
elapsed physical time, including negative times. -/
theorem completePassageTrajectory_conjugate (z : ℝ×V) (t : ℝ) :
    passageProject (completePassageTrajectory p β i hQ c hB hPulse hR z t) =
      roofToProduct p β i hQ c hB hPulse hR
        ((C).topologicalTime t (productToRoof p β i hQ c hB hPulse hR (passageProject z))) := by
  let x := initialSectionLift p β i z
  let a := initialPassageAge p β i (Q := Q) c z
  let n := (D).indexAt x (a+t)
  let w := (D).move t (x,a)
  have hw : w=((D).iterate n x,a+t-(D).height x n) := rfl
  have hAge : 0≤w.2 ∧ w.2<cosineRoof Q c w.1.1.2 := (D).move_inRoof t (x,a)
  have hv : ((C).topologicalTime t
      (productToRoof p β i hQ c hB hPulse hR (passageProject z))).val=reduceClock w := by
    change (C).move t (productToRoof p β i hQ c hB hPulse hR (passageProject z)).val=_
    rw [productToRoof_value_lift]
    exact (liftedClock_move_projects p β i hQ c hB hR x a t).symm
  have he : (C).topologicalTime t (productToRoof p β i hQ c hB hPulse hR (passageProject z)) =
      (C).normalize (reduceSection w.1,w.2) := by
    apply RoofClock.RoofSpace.ext
    rw [hv]
    symm
    apply (C).move_zero
    change 0≤w.2 ∧ w.2<(C).roof (reduceSection w.1)
    rwa [productRoof_reduce]
  rw [he,roofToProduct_normalize_of_passage p β i hQ c hB hPulse hR w.1 w.2 hAge,hw]
  exact passageProject_shiftPhase (⌊z.1⌋+n) _

#print axioms liftedClock_height_projects
#print axioms liftedClock_move_projects
#print axioms completePassageTrajectory_conjugate

end
end AutonomousStrange.BaseProjective
