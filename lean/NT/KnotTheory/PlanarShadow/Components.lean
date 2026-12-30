import NT.KnotTheory.PlanarShadow.Jones

namespace Kauffman.Bracket

def label (rep : List ℕ) (i : ℕ) : ℕ := rep[i]?.getD i

theorem merge_length (rep : List ℕ) (i j : ℕ) :
    (merge rep i j).length = rep.length := by
  by_cases h : rep[i]?.getD i = rep[j]?.getD j <;> simp [merge,h]

theorem label_merge (rep : List ℕ) (i j x : ℕ) (hx : x < rep.length) :
    label (merge rep i j) x = if label rep x = label rep i then label rep j else label rep x := by
  unfold label
  simp only [merge]
  by_cases h : rep[i]?.getD i = rep[j]?.getD j
  · simp only [if_pos h]
    split <;> simp_all
  · rw [if_neg h,List.getElem?_map,List.getElem?_eq_getElem hx]
    rfl

theorem merge_equivalence (rep : List ℕ) (i j x y : ℕ)
    (hx : x < rep.length) (hy : y < rep.length) :
    label (merge rep i j) x = label (merge rep i j) y ↔
      label rep x = label rep y ∨
      (label rep x = label rep i ∧ label rep y = label rep j) ∨
      (label rep x = label rep j ∧ label rep y = label rep i) := by
  rw [label_merge _ _ _ _ hx, label_merge _ _ _ _ hy]
  split <;> split <;> grind

def edgeRel (es : List (ℕ × ℕ)) (i j : Fin n) : Prop := (i.val,j.val) ∈ es

def mergeAll (n : ℕ) (es : List (ℕ × ℕ)) : List ℕ :=
  es.foldr (fun (i,j) rep => merge rep i j) (List.range n)

theorem mergeAll_length (n : ℕ) (es : List (ℕ × ℕ)) : (mergeAll n es).length = n := by
  induction es with
  | nil => simp [mergeAll]
  | cons e es ih =>
    rcases e with ⟨i,j⟩
    change (merge (mergeAll n es) i j).length = n
    rw [merge_length, ih]

theorem mergeAll_correct (n : ℕ) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (x y : Fin n) :
    label (mergeAll n es) x = label (mergeAll n es) y ↔ Relation.EqvGen (edgeRel es) x y := by
  induction es generalizing x y with
  | nil =>
    have done : Relation.EqvGen (edgeRel ([] : List (ℕ × ℕ))) x y → x = y := by
      intro h
      induction h with
      | rel a b h => cases h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    simp only [mergeAll,List.foldr_nil,label,List.getElem?_range x.isLt,List.getElem?_range y.isLt,
      Option.getD_some]
    exact ⟨fun he => (Fin.ext he) ▸ Relation.EqvGen.refl _, fun h => congrArg Fin.val (done h)⟩
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    have hhead := hes (i,j) (by simp)
    let a : Fin n := ⟨i,hhead.1⟩
    let b : Fin n := ⟨j,hhead.2⟩
    have htail e (he : e ∈ es) := hes e (List.mem_cons_of_mem _ he)
    have hh : Relation.EqvGen (edgeRel ((i,j)::es)) a b :=
      .rel _ _ (List.mem_cons_self ..)
    have liftRel {u v : Fin n} (h : Relation.EqvGen (edgeRel es) u v) :
        Relation.EqvGen (edgeRel ((i,j)::es)) u v := by
      induction h with
      | rel x y h => exact .rel _ _ (List.mem_cons_of_mem _ h)
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    let rep := mergeAll n es
    let rep' := merge rep i j
    have eqv (u v : Fin n) : label rep' u = label rep' v ↔
        label rep u = label rep v ∨
        (label rep u = label rep a ∧ label rep v = label rep b) ∨
        (label rep u = label rep b ∧ label rep v = label rep a) := by
      apply merge_equivalence
      all_goals rw [mergeAll_length] <;> exact Fin.isLt _
    change label rep' x = label rep' y ↔ _
    constructor
    · intro h
      rcases (eqv x y).mp h with h | ⟨hx,hy⟩ | ⟨hx,hy⟩
      · exact liftRel ((ih htail x y).mp h)
      · exact .trans _ _ _ (liftRel ((ih htail x a).mp hx))
          (.trans _ _ _ hh (.symm _ _ (liftRel ((ih htail y b).mp hy))))
      · exact .trans _ _ _ (liftRel ((ih htail x b).mp hx))
          (.trans _ _ _ (.symm _ _ hh) (.symm _ _ (liftRel ((ih htail y a).mp hy))))
    · intro h
      induction h with
      | rel x y h =>
        rcases List.mem_cons.mp h with h | h
        · have h₁ : x = a := Fin.ext (congrArg Prod.fst h)
          have h₂ : y = b := Fin.ext (congrArg Prod.snd h)
          apply (eqv x y).mpr
          exact Or.inr (Or.inl ⟨congrArg (fun z : Fin n => label rep z) h₁,
            congrArg (fun z : Fin n => label rep z) h₂⟩)
        · exact (eqv x y).mpr (Or.inl ((ih htail x y).mpr (.rel _ _ h)))
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Stack the smoothing pairs in the same order as the executable fold. -/
def smoothingEdges (n : ℕ) (xs : List Crossing) (s : ℕ) : List (ℕ × ℕ) :=
  (xs.zipIdx.flatMap fun (x,k) =>
    let (p,q) := joins n (s.testBit k) x
    [p,q]).reverse

theorem components_eq_mergeAll (n : ℕ) (xs : List Crossing) (s : ℕ) :
    components n xs s = mergeAll n (smoothingEdges n xs s) := by
  let crossings := xs.zipIdx
  unfold components mergeAll smoothingEdges
  change crossings.foldl _ _ = _
  rw [List.foldr_reverse, List.foldl_flatMap]
  congr 1

theorem smoothing_components_exact (n : ℕ) (xs : List Crossing) (s : ℕ)
    (h : ∀ e ∈ smoothingEdges n xs s, e.1 < n ∧ e.2 < n) (x y : Fin n) :
    label (components n xs s) x = label (components n xs s) y ↔
      Relation.EqvGen (edgeRel (smoothingEdges n xs s)) x y := by
  rw [components_eq_mergeAll]
  exact mergeAll_correct _ _ h _ _

#print axioms smoothing_components_exact

end Kauffman.Bracket
