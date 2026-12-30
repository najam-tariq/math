import NT.MetricGeometry.SparseBranches.SparseVertexFold

namespace SparseBranching
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Directed endpoint labels; false is left and true is right. -/
def fineEnd (n : ℕ) (e : Edges (n+1)) : Bool → Vertex (n+1)
  | false => leftEndpoint e
  | true => rightEndpoint e

def coarseEnd (n : ℕ) (f : Edges n × Bool) : Bool → RefinedVertex n
  | false => refinedLeft n f
  | true => refinedRight n f

theorem foldVertex_end (n : ℕ) (e : Edges (n+1)) (s : Bool) :
    foldVertex n (fineEnd n e s)=coarseEnd n (subdividedFoldEdge n e) s := by
  cases s
  · exact foldVertex_left_edge n e
  · exact foldVertex_right_edge n e

theorem coarseEnd_injective (n : ℕ) (f : Edges n × Bool) :
    Function.Injective (coarseEnd n f) := by
  intro a b h
  cases a <;> cases b <;> try rfl
  all_goals
    have hb := congrArg (fun v : RefinedVertex n => v.val.1.val) h
    simp only [coarseEnd,refinedLeft,refinedRight,makeRefinedVertex] at hb
    omega

lemma foldVertex_raw (n : ℕ) (v : Vertex (n+1)) :
    (foldVertex n v).val=(v.val.1,restrictSheet n v.val.2) := by
  apply Prod.ext
  · rfl
  · change refinedNormalize n v.val.1 (restrictSheet n v.val.2)=restrictSheet n v.val.2
    rw [← restrict_normalize,v.property]

lemma eq_position_and_old_sheet {n : ℕ} {v w : Vertex (n+1)}
    (h : foldVertex n v=foldVertex n w) :
    v.val.1=w.val.1 ∧ restrictSheet n v.val.2=restrictSheet n w.val.2 := by
  have hv := congrArg Subtype.val h
  rw [foldVertex_raw,foldVertex_raw] at hv
  exact ⟨congrArg (fun p : Position (n+1)×Sheet n => p.1) hv,
    congrArg (fun p : Position (n+1)×Sheet n => p.2) hv⟩

theorem foldVertex_inj_of_noBranch (n : ℕ) (h : ¬IsBranchStep n) :
    Function.Injective (foldVertex n) := by
  intro v w hv
  obtain ⟨hp,hs⟩ := eq_position_and_old_sheet hv
  apply Subtype.ext
  apply Prod.ext hp
  rw [← fillSheet_eq_of_sameBits n (noBranchStep_sameBits n h) v.val.2,
    ← fillSheet_eq_of_sameBits n (noBranchStep_sameBits n h) w.val.2,hs]

theorem foldVertex_eq_of_newest (n : ℕ) (h : IsBranchStep n) {v w : Vertex (n+1)}
    (hf : foldVertex n v=foldVertex n w)
    (hb : v.val.2 (newestBit n ((branchStep_iff_newBit n).mp h))=
      w.val.2 (newestBit n ((branchStep_iff_newBit n).mp h))) : v=w := by
  obtain ⟨hp,hs⟩ := eq_position_and_old_sheet hf
  apply Subtype.ext
  apply Prod.ext hp
  have hn := (branchStep_iff_newBit n).mp h
  calc
    v.val.2 = fillSheet n (restrictSheet n v.val.2) (v.val.2 (newestBit n hn)) :=
      (fillSheet_eq_of_newBit n hn v.val.2).symm
    _ = fillSheet n (restrictSheet n w.val.2) (w.val.2 (newestBit n hn)) := by rw [hs,hb]
    _ = w.val.2 := fillSheet_eq_of_newBit n hn w.val.2

lemma vertex_newest_odd (n : ℕ) (h : IsBranchStep n) (v : Vertex (n+1))
    (hv : v.val.1.val%2=1) :
    v.val.2 (newestBit n ((branchStep_iff_newBit n).mp h))=false := by
  let j := newestBit n ((branchStep_iff_newBit n).mp h)
  have hh := congrFun v.property j
  have he : midpointAt v.val.1 j := (newestBit_midpoint_iff_odd n h v.val.1).mpr hv
  simpa [normalizeSheet,he] using hh.symm

lemma fineEnd_newest_even (n : ℕ) (h : IsBranchStep n)
    (e : Edges (n+1)) (s : Bool) (he : (fineEnd n e s).val.1.val%2≠1) :
    (fineEnd n e s).val.2 (newestBit n ((branchStep_iff_newBit n).mp h))=
      e.2 (newestBit n ((branchStep_iff_newBit n).mp h)) := by
  have hm := mt (newestBit_midpoint_iff_odd n h (fineEnd n e s).val.1).mp he
  cases s
  · simpa [fineEnd,leftEndpoint,makeVertex,normalizeSheet] using
      (if_neg hm : (if midpointAt (fineEnd n e false).val.1
        (newestBit n ((branchStep_iff_newBit n).mp h)) then false else _) = _)
  · simpa [fineEnd,rightEndpoint,makeVertex,normalizeSheet] using
      (if_neg hm : (if midpointAt (fineEnd n e true).val.1
        (newestBit n ((branchStep_iff_newBit n).mp h)) then false else _) = _)

abbrev IncidentLift (n : ℕ) (v : Vertex (n+1)) (f : Edges n × Bool) :=
  {e : Edges (n+1) // subdividedFoldEdge n e=f ∧ ∃ s : Bool, fineEnd n e s=v}

lemma incidentLift_side (n : ℕ) (v : Vertex (n+1)) (f : Edges n × Bool)
    (s : Bool) (hs : coarseEnd n f s=foldVertex n v) (e : IncidentLift n v f) :
    fineEnd n e.val s=v := by
  obtain ⟨t,ht⟩ := e.property.2
  have ht' := foldVertex_end n e.val t
  rw [ht,e.property.1,← hs] at ht'
  have he : s=t := coarseEnd_injective n f ht'
  rwa [he]

private def singleIncidentLift (n : ℕ) (h : ¬IsBranchStep n) (v : Vertex (n+1))
    (f : Edges n × Bool) (s : Bool) (hs : coarseEnd n f s=foldVertex n v) :
    IncidentLift n v f ≃ Unit where
  toFun _ := ()
  invFun _ := by
    let e := (sameBits_fold_equiv n h).symm f
    have he : subdividedFoldEdge n e=f := (sameBits_fold_equiv n h).apply_symm_apply f
    refine ⟨e,he,s,foldVertex_inj_of_noBranch n h ?_⟩
    rwa [foldVertex_end,he]
  left_inv e := by
    apply Subtype.ext
    exact (sameBits_fold_equiv n h).injective (by
      change subdividedFoldEdge n _=subdividedFoldEdge n e.val
      rw [e.property.1]
      exact (sameBits_fold_equiv n h).apply_symm_apply f)
  right_inv _ := rfl

private def branchIncidentLift (n : ℕ) (h : IsBranchStep n) (v : Vertex (n+1))
    (f : Edges n × Bool) (s : Bool) (hs : coarseEnd n f s=foldVertex n v) :
    IncidentLift n v f ≃ {b : Bool // v.val.1.val%2=1 ∨
      b=v.val.2 (newestBit n ((branchStep_iff_newBit n).mp h))} := by
  let j := newestBit n ((branchStep_iff_newBit n).mp h)
  let equiv := branch_fold_equiv n h
  refine
    { toFun := fun e => ⟨e.val.2 j,?_⟩
      invFun := fun b => ⟨equiv.symm (f,b.val),?_,s,?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · by_cases hv : v.val.1.val%2=1
    · exact Or.inl hv
    · have he := incidentLift_side n v f s hs e
      have hb := fineEnd_newest_even n h e.val s (by rwa [he])
      exact Or.inr (hb.symm.trans (congrArg (fun w : Vertex (n+1) => w.val.2 j) he))
  · exact congrArg Prod.fst (equiv.apply_symm_apply (f,b.val))
  · let e := equiv.symm (f,b.val)
    have hf : subdividedFoldEdge n e=f := congrArg Prod.fst (equiv.apply_symm_apply (f,b.val))
    have hb : e.2 j=b.val := congrArg Prod.snd (equiv.apply_symm_apply (f,b.val))
    have hfold : foldVertex n (fineEnd n e s)=foldVertex n v := by
      rw [foldVertex_end,hf,hs]
    have hp := (eq_position_and_old_sheet hfold).1
    apply foldVertex_eq_of_newest n h hfold
    by_cases hv : v.val.1.val%2=1
    · have h₁ := vertex_newest_odd n h (fineEnd n e s) (by rwa [hp])
      exact h₁.trans (vertex_newest_odd n h v hv).symm
    · have h₁ := fineEnd_newest_even n h e s (by rwa [hp])
      exact h₁.trans (hb.trans (b.property.resolve_left hv))
  · intro e
    apply Subtype.ext
    apply equiv.injective
    change equiv (equiv.symm (f,e.val.2 j))=_
    rw [Equiv.apply_symm_apply]
    exact Prod.ext e.property.1.symm rfl
  · intro b
    apply Subtype.ext
    exact congrArg Prod.snd (equiv.apply_symm_apply (f,b.val))

local instance incidentLiftFintype (n : ℕ) (v : Vertex (n+1)) (f : Edges n × Bool) :
    Fintype (IncidentLift n v f) :=
  Fintype.ofFinite _

theorem incidentLift_card (n : ℕ) (v : Vertex (n+1)) (f : Edges n × Bool)
    (s : Bool) (hs : coarseEnd n f s=foldVertex n v) :
    Fintype.card (IncidentLift n v f) =
      if IsBranchStep n ∧ v.val.1.val%2=1 then 2 else 1 := by
  classical
  by_cases h : IsBranchStep n
  · rw [Fintype.card_congr (branchIncidentLift n h v f s hs)]
    by_cases hv : v.val.1.val%2=1
    · simp only [h,hv,true_and,if_true,true_or]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)
    · simp only [h,hv,true_and,if_false,false_or]
      exact Fintype.card_unique
  · rw [Fintype.card_congr (singleIncidentLift n h v f s hs)]
    simp [h]

/-- The incidence-mass ratio is constant across every incident
edge of the subdivided predecessor. -/
theorem incidentLift_mass_ratio (n : ℕ) (v : Vertex (n+1)) (f : Edges n × Bool)
    (s : Bool) (hs : coarseEnd n f s=foldVertex n v) :
    (Fintype.card (IncidentLift n v f):ℚ)*edgeMass (n+1) / (edgeMass n/2) =
     if IsBranchStep n ∧ v.val.1.val%2≠1 then 1/2 else 1 := by
  classical
  have hne : edgeMass n≠0 := inv_ne_zero (pow_ne_zero _ (by norm_num))
  have hden : edgeMass n/2≠0 := div_ne_zero hne (by norm_num)
  rw [incidentLift_card n v f s hs]
  by_cases hb : IsBranchStep n
  · have hm := branch_fold_mass n hb
    by_cases hv : v.val.1.val%2=1
    · simp [hb,hv,hm,hden]
    · simp [hb,hv]
      apply (div_eq_iff hden).mpr
      linarith only [hm]
  · simp only [hb,false_and,if_false,Nat.cast_one,one_mul]
    rw [nonbranch_fold_mass n hb,div_self hden]

#print axioms incidentLift_card
#print axioms incidentLift_mass_ratio

end
end SparseBranching
