import NT.DynamicalSystems.AutonomousAttractor.ResponsePassageVector

namespace AutonomousStrange.BaseProjective

open Function Set
open scoped Topology
noncomputable section

open ResponseTriangular

/-- A section deck shift changes only the three real angle representatives
by integers, leaving the real response coordinate fixed. -/
structure SectionDeck (d : V) : Prop where
  theta : (d.1.1:UnitAddCircle)=0
  phi : (d.1.2:UnitAddCircle)=0
  fiber : (d.2.1:UnitAddCircle)=0
  response : d.2.2=0

theorem deck_sub_of_reduceSection_eq {v w : V} (h : reduceSection v=reduceSection w) :
    SectionDeck (w-v) := by
  have hθ : (v.1.1:UnitAddCircle) = (w.1.1:UnitAddCircle) :=
    congrArg (fun q : SectionState => q.1.1) h
  have hφ : (v.1.2:UnitAddCircle) = (w.1.2:UnitAddCircle) :=
    congrArg (fun q : SectionState => q.1.2) h
  have hx : (v.2.1:UnitAddCircle) = (w.2.1:UnitAddCircle) :=
    congrArg (fun q : SectionState => q.2.1) h
  have hu : v.2.2=w.2.2 := congrArg (fun q : SectionState => q.2.2) h
  constructor
  · change ((w.1.1-v.1.1:ℝ):UnitAddCircle)=0
    rw [AddCircle.coe_sub,hθ,sub_self]
  · change ((w.1.2-v.1.2:ℝ):UnitAddCircle)=0
    rw [AddCircle.coe_sub,hφ,sub_self]
  · change ((w.2.1-v.2.1:ℝ):UnitAddCircle)=0
    rw [AddCircle.coe_sub,hx,sub_self]
  · change w.2.2-v.2.2=0
    rw [hu,sub_self]

theorem circle_add_deck (x : ℝ) {d : ℝ} (hd : (d:UnitAddCircle)=0) :
    ((x+d:ℝ):UnitAddCircle)=(x:UnitAddCircle) := by
  rw [AddCircle.coe_add,hd,add_zero]

theorem mobiusAngle_deck (t x : ℝ) {d : ℝ} (hd : (d:UnitAddCircle)=0) :
    mobiusAngle t (x+d)=mobiusAngle t x+d := by
  have he : angleDen t (x+d)=angleDen t x := by
    simp only [angleDen,phaseVector,circle_add_deck x hd]
  rw [mobiusAngle,mobiusAngle,he]
  ring

theorem isoLiftForward_deck (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (s : ℝ) (v d : V) (hd : SectionDeck d) :
    isoLiftForward p β i s (v+d)=isoLiftForward p β i s v+d := by
  have hθ := circle_add_deck v.1.1 hd.theta
  have hx := circle_add_deck v.2.1 hd.fiber
  have hF : forceLift i (v.1.1+d.1.1,v.2.1+d.2.1)=forceLift i (v.1.1,v.2.1) := by
    simp only [forceLift,hθ,hx]
  apply Prod.ext
  · apply Prod.ext
    · change v.1.1+d.1.1+sectionCutoff s*p.1=v.1.1+sectionCutoff s*p.1+d.1.1
      ring
    · change v.1.2+d.1.2+sectionCutoff s*β=v.1.2+sectionCutoff s*β+d.1.2
      ring
  · apply Prod.ext
    · change mobiusAngle (isoParam p s).1 (v.2.1+d.2.1)+
          sectionCutoff s*(BaseSine.sine ((v.1.1+d.1.1:ℝ):UnitAddCircle)+p.2.2)=
        mobiusAngle (isoParam p s).1 v.2.1+
          sectionCutoff s*(BaseSine.sine (v.1.1:UnitAddCircle)+p.2.2)+d.2.1
      rw [mobiusAngle_deck _ _ hd.fiber,hθ]
      ring
    · change isoScale i s*(v.2.2+d.2.2)+sectionCutoff s*forceLift i (v.1.1+d.1.1,v.2.1+d.2.1)=
        isoScale i s*v.2.2+sectionCutoff s*forceLift i (v.1.1,v.2.1)+d.2.2
      rw [hF,hd.response,add_zero,add_zero]

theorem passageLift_deck (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (z : ℝ×V) (d : V) (hd : SectionDeck d) :
    passageLift p β i (z+((0:ℝ),d))=passageLift p β i z+((0:ℝ),d) := by
  change (z.1+0,isoLiftForward p β i (z.1+0) (z.2+d)) =
    (z.1+0,isoLiftForward p β i z.1 z.2+d)
  rw [add_zero,isoLiftForward_deck p β i _ _ _ hd]

theorem passageUnlift_deck (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (z : ℝ×V) (d : V) (hd : SectionDeck d) :
    passageUnlift p β i (z+((0:ℝ),d))=passageUnlift p β i z+((0:ℝ),d) := by
  apply (Function.LeftInverse.injective (passageUnlift_lift p β i))
  rw [passageLift_unlift,passageLift_deck p β i _ _ hd,passageLift_unlift]

theorem passageLift_fderiv_deck (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (z : ℝ×V) (d : V) (hd : SectionDeck d) :
    fderiv ℝ (passageLift p β i) (z+((0:ℝ),d)) = fderiv ℝ (passageLift p β i) z := by
  let delta : ℝ×V := (0,d)
  let F := passageLift p β i
  have hF := (passageLift_contDiff p β i).differentiable (by simp)
  have h₀ := (hF z).hasFDerivAt.add_const delta
  have hI : HasFDerivAt (fun w : ℝ×V => w+delta) (ContinuousLinearMap.id ℝ (ℝ×V)) z :=
    (hasFDerivAt_id z).add_const delta
  have h₁ := (hF (z+delta)).hasFDerivAt.comp z hI
  rw [ContinuousLinearMap.comp_id] at h₁
  have he : (fun w => passageLift p β i w+delta)=(fun w => passageLift p β i (w+delta)) := by
    funext w
    exact (passageLift_deck p β i w d hd).symm
  rw [he] at h₀
  exact h₁.unique h₀

theorem passageVector_deck (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) (z : ℝ×V) (d : V) (hd : SectionDeck d) :
    passageVector p β i Q c (z+((0:ℝ),d))=passageVector p β i Q c z := by
  have hv : passageVelocity p β i (z+((0:ℝ),d))=passageVelocity p β i z := by
    rw [passageVelocity,passageUnlift_deck p β i _ _ hd,passageLift_fderiv_deck p β i _ _ hd]
    rfl
  have hs : passageSpeed p β i Q c (z+((0:ℝ),d))=passageSpeed p β i Q c z := by
    rw [passageSpeed,passageUnlift_deck p β i _ _ hd]
    let x := (passageUnlift p β i z).2.1.2
    change 1+sectionPulse (z.1+0)*(cosineRoof Q c (x+d.1.2)-1) =
      1+sectionPulse z.1*(cosineRoof Q c x-1)
    rw [add_zero,← circleRoof_coe, circle_add_deck x hd.phi,circleRoof_coe]
  rw [passageVector,hv,hs]
  rfl

#print axioms passageLift_deck
#print axioms passageLift_fderiv_deck
#print axioms passageVector_deck

end
end AutonomousStrange.BaseProjective
