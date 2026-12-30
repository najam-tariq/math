import NT.KnotTheory.PlanarShadow.SignedDiagram

namespace Kauffman.Flat

def ReversesTurn (f : ℕ → ℕ) (s : String) : Prop :=
  ∀ a∈ends s, ∀ b∈ends s, ∀ c∈ends s, turn (f a) (f b) (f c) = -turn a b c

theorem reversal_link {f : ℕ → ℕ} {s : String} (h : ReversesTurn f s)
    {a b : Arrow} (ha : a∈s) (hb : b∈s) :
    link (mapArrow f a) (mapArrow f b) = -link a b := by
  simp only [link_turn,mapArrow]
  rw [h _ (ends_left ha) _ (ends_left hb) _ (ends_right ha),
      h _ (ends_left ha) _ (ends_right hb) _ (ends_right ha)]
  ring

private theorem sum_map_neg {α : Type*} (l : List α) (f : α → ℤ) :
    (l.map (fun x => -f x)).sum=-(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem reversal_coefficient (d : ℤ) {f : ℕ → ℕ} {s : String} (h : ReversesTurn f s) :
    coefficient d (s.map (mapArrow f)) = -coefficient d s := by
  have hi (a : Arrow) (ha : a∈s) :
      index (s.map (mapArrow f)) (mapArrow f a) = -index s a := by
    unfold index
    rw [List.map_map,← sum_map_neg]
    congr 1
    exact List.map_congr_left fun b hb => reversal_link h ha hb
  unfold coefficient
  rw [List.map_map,← sum_map_neg]
  congr 1
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp_apply,hi a ha,weight_neg]

end Kauffman.Flat

namespace Kauffman.Virtual

/-- The unoriented convention also permits reversing the parametrizing
circle. Both tangents at a crossing change sign, so its tangent ordering
and its writhe stay the same; only the order of the positions reverses. -/
inductive UnorientedMove : Diagram → Diagram → Prop
  | oriented {s t : Diagram} (h : Move s.val t.val) : UnorientedMove s t
  | reverse {s t : Diagram} (f : ℕ → ℕ)
      (hinj : Set.InjOn f {x | x∈Flat.ends (forget s.val)})
      (h : Flat.ReversesTurn f (forget s.val))
      (ht : t.val=s.val.map (relabel f)) : UnorientedMove s t

def UnorientedIsotopic : Diagram → Diagram → Prop := Relation.EqvGen UnorientedMove

theorem absolute_coefficient_invariant (d : ℤ) {s t : Diagram} (h : UnorientedIsotopic s t) :
    |Flat.coefficient d (forget s.val)|=|Flat.coefficient d (forget t.val)| := by
  induction h with
  | rel _ _ h =>
    cases h with
    | oriented h =>
      rw [Flat.homotopy_preserves d h.forget_homotopic]
    | reverse f hi h ht =>
      rw [ht,forget_relabel,Flat.reversal_coefficient d h,abs_neg]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem witness_not_unoriented_isotopic_unknot :
    ¬ UnorientedIsotopic witnessDiagram unknot := by
  intro h
  have hc := absolute_coefficient_invariant 4 h
  change |Flat.coefficient 4 (forget (signedCode diagramVisits (List.range 8)))|=
    |Flat.coefficient 4 []| at hc
  rw [forget_signedCode,Flat.witness_flat_coefficients.1] at hc
  exact (by decide : ¬ |(2:ℤ)|=|Flat.coefficient 4 []|) hc

#print axioms witness_not_unoriented_isotopic_unknot

end Kauffman.Virtual
