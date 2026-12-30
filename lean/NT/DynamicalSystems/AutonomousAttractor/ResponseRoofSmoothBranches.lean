import NT.DynamicalSystems.AutonomousAttractor.ResponseSectionSmoothLifts

namespace AutonomousStrange.BaseProjective

open Function Filter Set
open scoped Topology
noncomputable section

open ResponseTriangular

variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) (hRoof : ∀ x, cosineRoof Q c x ∈ Icc (1/2:ℝ) (3/2))

local notation "C" => responseRoofClock p β i hQ c hRoof

def branchNextLift (Q : ℕ→ℕ) (p : Parameter) (β c : ℝ) (i : SmoothResponseChoice)
    (q v : VT) : VT :=
  (sectionLift p β i q.1 v.1,v.2-cosineRoof Q c v.1.1.2)

def branchPrevLift (Q : ℕ→ℕ) (p : Parameter) (β c : ℝ) (i : SmoothResponseChoice)
    (q v : VT) : VT :=
  (sectionUndoLift p β i q.1 v.1,v.2+cosineRoof Q c (v.1.1.2-β))

include hQ in
theorem branchNextLift_contDiffAt (q : VT) :
    ContDiffAt ℝ chartSmoothOrder (branchNextLift Q p β c i q) q := by
  have hs : ContDiffAt ℝ chartSmoothOrder (fun v => sectionLift p β i q.1 v.1) q :=
    (sectionLift_contDiffAt p β i q.1).comp q contDiffAt_fst
  have hρ : ContDiff ℝ chartSmoothOrder (fun v : VT => cosineRoof Q c v.1.1.2) :=
    (cosineRoof_smooth hQ c).comp contDiff_fst.fst.snd
  exact hs.prodMk (contDiffAt_snd.sub hρ.contDiffAt)

include hQ in
theorem branchPrevLift_contDiffAt (q : VT) :
    ContDiffAt ℝ chartSmoothOrder (branchPrevLift Q p β c i q) q := by
  have hs : ContDiffAt ℝ chartSmoothOrder (fun v => sectionUndoLift p β i q.1 v.1) q :=
    (sectionUndoLift_contDiffAt p β i q.1).comp q contDiffAt_fst
  have hρ : ContDiff ℝ chartSmoothOrder (fun v : VT => cosineRoof Q c (v.1.1.2-β)) :=
    (cosineRoof_smooth hQ c).comp (contDiff_fst.fst.snd.sub contDiff_const)
  exact hs.prodMk (contDiffAt_snd.add hρ.contDiffAt)

theorem responseClock_iterate_neg_one (q : SectionState) :
    (C).iterate (-1) q = sectionBackward p β i q := by
  rw [RoofClock.iterate,zpow_neg_one,Equiv.Perm.inv_def]
  rfl

theorem responseClock_height_neg_one (q : SectionState) :
    (C).height q (-1) = -(C).roof (sectionBackward p β i q) := by
  have hh := (C).height_succ q (-1)
  rw [show (-1:ℤ)+1=0 by norm_num,RoofClock.height_zero,responseClock_iterate_neg_one] at hh
  linarith only [hh]

theorem branchNextLift_represents (q : VT) :
    ∀ᶠ v : VT in 𝓝 q, reduceClock (branchNextLift Q p β c i q v) =
      (C).branch 0 1 (reduceClock v) := by
  have ht : Tendsto (Prod.fst : VT→V) (𝓝 q) (𝓝 q.1) := continuous_fst.continuousAt
  filter_upwards [ht.eventually (sectionLift_represents p β i q.1)] with v hv
  apply Prod.ext
  · change reduceSection (sectionLift p β i q.1 v.1)=(C).iterate (1:ℤ) (reduceSection v.1)
    rw [show (1:ℤ)=((1:ℕ):ℤ) from rfl,responseClock_iterate_nat,iterate_one]
    exact hv
  · change v.2-cosineRoof Q c v.1.1.2=v.2+0-(C).height (reduceSection v.1) 1
    rw [RoofClock.height_one,add_zero]
    change v.2-cosineRoof Q c v.1.1.2=v.2-circleRoof Q c (v.1.1.2:UnitAddCircle)
    rw [circleRoof_coe]

theorem branchPrevLift_represents (q : VT) :
    ∀ᶠ v : VT in 𝓝 q, reduceClock (branchPrevLift Q p β c i q v) =
      (C).branch 0 (-1) (reduceClock v) := by
  have ht : Tendsto (Prod.fst : VT→V) (𝓝 q) (𝓝 q.1) := continuous_fst.continuousAt
  filter_upwards [ht.eventually (sectionUndoLift_represents p β i q.1)] with v hv
  apply Prod.ext
  · change reduceSection (sectionUndoLift p β i q.1 v.1)=(C).iterate (-1) (reduceSection v.1)
    rw [responseClock_iterate_neg_one]
    exact hv
  · change v.2+cosineRoof Q c (v.1.1.2-β)=v.2+0-(C).height (reduceSection v.1) (-1)
    rw [responseClock_height_neg_one,add_zero,sub_neg_eq_add]
    change v.2+cosineRoof Q c (v.1.1.2-β)=v.2+circleRoof Q c ((v.1.1.2:UnitAddCircle)-(β:UnitAddCircle))
    rw [← AddCircle.coe_sub,circleRoof_coe]

/-- Every signed integer return branch has a smooth real lift around any
input, including branches going backwards through the section. -/
theorem responseClock_branch_has_smoothLift (n : ℤ) (q : VT) :
    ∃ L : VT→VT, ContDiffAt ℝ chartSmoothOrder L q ∧
      ∀ᶠ v : VT in 𝓝 q, reduceClock (L v)=(C).branch 0 n (reduceClock v) := by
  induction n using Int.induction_on with
  | zero =>
    exact ⟨id,contDiffAt_id,Eventually.of_forall fun _ => ((C).branch_zero_zero _).symm⟩
  | succ n ih =>
    obtain ⟨F,hF,hRep⟩ := ih
    let G := branchNextLift Q p β c i (F q)
    refine ⟨G ∘ F,(branchNextLift_contDiffAt p β i hQ c (F q)).comp q hF,?_⟩
    filter_upwards [hRep,hF.continuousAt.eventually (branchNextLift_represents p β i hQ c hRoof (F q))]
      with v hv hg
    change reduceClock (G (F v))=_
    rw [show reduceClock (G (F v))=(C).branch 0 1 (reduceClock (F v)) from hg,
      hv,RoofClock.branch_add_time,zero_add]
  | pred n ih =>
    obtain ⟨F,hF,hRep⟩ := ih
    let G := branchPrevLift Q p β c i (F q)
    refine ⟨G ∘ F,(branchPrevLift_contDiffAt p β i hQ c (F q)).comp q hF,?_⟩
    filter_upwards [hRep,hF.continuousAt.eventually (branchPrevLift_represents p β i hQ c hRoof (F q))]
      with v hv hg
    change reduceClock (G (F v))=_
    rw [show reduceClock (G (F v))=(C).branch 0 (-1) (reduceClock (F v)) from hg,
      hv,RoofClock.branch_add_time,zero_add,sub_eq_add_neg]

#print axioms branchNextLift_represents
#print axioms branchPrevLift_represents
#print axioms responseClock_branch_has_smoothLift

end
end AutonomousStrange.BaseProjective
