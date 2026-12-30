import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory

namespace AKLT.SiteCoordinates

variable {I S : Type*} [MeasurableSpace S]

/-- All coordinates other than the resampled site. -/
abbrev Exterior (v : I) := {i : I // i ≠ v} → S

@[implicit_reducible] private def selected (v : I) : Unique {i : I // ¬ i ≠ v} where
  default := ⟨v,not_not_intro rfl⟩
  uniq j := Subtype.ext (not_ne_iff.mp j.property)

/-- Read the exterior and the selected coordinate of a configuration. -/
noncomputable def split (v : I) : (I → S) ≃ᵐ (Exterior (S:=S) v × S) := by
  classical
  let P := fun i : I => i ≠ v
  letI := selected v
  exact (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => S) P).trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.funUnique {i : I // ¬ P i} S))

theorem split_apply (v : I) (h : I → S) :
    split v h = ((fun i : {i : I // i ≠ v} => h i),h v) := rfl

@[simp] theorem join_here (v : I) (b : Exterior (S:=S) v) (w : S) :
    (split v).symm (b,w) v = w := by
  have h := congrArg Prod.snd ((split v).apply_symm_apply (b,w))
  simpa only [split_apply] using h

theorem join_away (v : I) (b : Exterior (S:=S) v) (w : S) (a : I) (ha : a≠v) :
    (split v).symm (b,w) a = b ⟨a,ha⟩ := by
  have h := congrArg (fun p : Exterior (S:=S) v × S => p.1 ⟨a,ha⟩)
    ((split v).apply_symm_apply (b,w))
  simpa only [split_apply] using h

theorem join_update (v : I) (b : Exterior (S:=S) v) (x w : S) [DecidableEq I] :
    Function.update ((split v).symm (b,x)) v w = (split v).symm (b,w) := by
  funext a
  by_cases ha : a=v
  · subst a; simp
  · rw [Function.update_of_ne ha,join_away _ _ _ _ ha,join_away _ _ _ _ ha]

theorem split_preserving [Fintype I] [DecidableEq I] (ν : Measure S) [IsProbabilityMeasure ν] (v : I) :
    MeasurePreserving (split v) (Measure.pi (fun _ : I => ν))
      ((Measure.pi (fun _ : {i : I // i ≠ v} => ν)).prod ν) := by
  let P := fun i : I => i ≠ v
  letI := selected v
  have hQ := measurePreserving_piEquivPiSubtypeProd (fun _ : I => ν) P
  have hR := measurePreserving_funUnique ν {i : I // ¬P i}
  have hpi : @Measure.pi {i : I // ¬P i} (fun _ => S) (Subtype.fintype _)
      (fun _ => inferInstance) (fun _ => ν) =
      @Measure.pi {i : I // ¬P i} (fun _ => S) Unique.fintype
        (fun _ => inferInstance) (fun _ => ν) :=
    congrArg (fun F => @Measure.pi {i : I // ¬P i} (fun _ => S) F
      (fun _ => inferInstance) (fun _ => ν)) (Subsingleton.elim _ _)
  rw [hpi] at hQ
  have hh := ((MeasurePreserving.id (Measure.pi (fun _ : Subtype P => ν))).prod hR).comp hQ
  convert hh using 1

#print axioms split_preserving
#print axioms join_update

end AKLT.SiteCoordinates
