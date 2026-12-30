import NT.MetricGeometry.SparseBranches.SparseFold

namespace SparseBranching

def doublePosition (n : ℕ) (t : Position n) : Position (n+1) :=
  ⟨2*t.val,by
    have ht : t.val<2^n+1 := t.isLt
    rw [pow_succ]
    omega⟩

theorem oldBit_level (n : ℕ) (j : BranchBit n) : bitLevel (oldBit n j)=bitLevel j := rfl

theorem old_midpoint_at_doubled (n : ℕ) (t : Position n) (j : BranchBit n) :
    midpointAt (doublePosition n t) (oldBit n j) ↔ midpointAt t j := by
  have h := bitLevel_le j
  have hexp : n+1-bitLevel (oldBit n j)=n-bitLevel j+1 := by rw [oldBit_level]; omega
  unfold midpointAt
  simp only [doublePosition,hexp,pow_succ',Nat.mul_assoc]
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨q,Nat.eq_of_mul_eq_mul_left (by decide) hq⟩
  · rintro ⟨q,hq⟩
    exact ⟨q,congrArg (fun x : ℕ => 2*x) hq⟩

theorem old_midpoint_even (n : ℕ) (t : Position (n+1)) (j : BranchBit n)
    (h : midpointAt t (oldBit n j)) : t.val%2=0 := by
  obtain ⟨q,hq⟩ := h
  have h := bitLevel_le j
  have hexp : n+1-bitLevel (oldBit n j)=n-bitLevel j+1 := by rw [oldBit_level]; omega
  rw [hq,hexp,pow_succ',Nat.mul_assoc]
  omega

lemma newestBit_level (n : ℕ) (h : IsBranchStep n) :
    bitLevel (newestBit n ((branchStep_iff_newBit n).mp h))=n+1 := by
  obtain ⟨j,_,hj⟩ := h
  have hnew : (n+1).sqrt=n.sqrt+1 := (branchStep_iff_newBit n).mp ⟨j,by omega,hj⟩
  have hs : (n+1).sqrt=j := by rw [← hj,Nat.sqrt_eq']
  change (n.sqrt+1)^2=n+1
  rw [← hnew,hs,hj]

/-- The freshly introduced bit is erased at every new midpoint,
and nowhere else. Since old erasures occur only at even positions,
these are exactly the intended gluing vertices. -/
theorem newestBit_midpoint_iff_odd (n : ℕ) (h : IsBranchStep n) (t : Position (n+1)) :
    midpointAt t (newestBit n ((branchStep_iff_newBit n).mp h)) ↔ t.val%2=1 := by
  unfold midpointAt
  rw [newestBit_level n h,Nat.sub_self,pow_zero]
  simp only [one_mul]
  constructor
  · rintro ⟨q,hq⟩
    omega
  · intro ht
    exact ⟨t.val/2,by omega⟩

/-- The old graph after subdividing its edges but before adding a new
sheet: vertex positions are on the fine lattice and its sheet labels
are those of the predecessor. -/
noncomputable def refinedNormalize (n : ℕ) (t : Position (n+1)) (s : Sheet n) : Sheet n := by
  classical
  exact fun j => if midpointAt t (oldBit n j) then false else s j

theorem refinedNormalize_idempotent (n : ℕ) (t : Position (n+1)) (s : Sheet n) :
    refinedNormalize n t (refinedNormalize n t s)=refinedNormalize n t s := by
  funext j
  by_cases h : midpointAt t (oldBit n j) <;> simp [refinedNormalize,h]

abbrev RefinedVertex (n : ℕ) :=
  {v : Position (n+1)×Sheet n // refinedNormalize n v.1 v.2=v.2}

noncomputable def makeRefinedVertex (n : ℕ) (t : Position (n+1)) (s : Sheet n) :
    RefinedVertex n := ⟨(t,refinedNormalize n t s),refinedNormalize_idempotent n t s⟩

theorem refinedNormalize_doubled (n : ℕ) (t : Position n) (s : Sheet n) :
    refinedNormalize n (doublePosition n t) s=normalizeSheet t s := by
  funext j
  by_cases h : midpointAt t j
  · simp [refinedNormalize,normalizeSheet,h,(old_midpoint_at_doubled n t j).mpr h]
  · simp [refinedNormalize,normalizeSheet,h,mt (old_midpoint_at_doubled n t j).mp h]

theorem refinedNormalize_odd (n : ℕ) (t : Position (n+1)) (s : Sheet n) (h : t.val%2=1) :
    refinedNormalize n t s=s := by
  funext j
  have hm : ¬midpointAt t (oldBit n j) := by
    intro hm
    have h₀ := old_midpoint_even n t j hm
    omega
  simp [refinedNormalize,hm]

theorem restrict_normalize (n : ℕ) (t : Position (n+1)) (s : Sheet (n+1)) :
    restrictSheet n (normalizeSheet t s)=refinedNormalize n t (restrictSheet n s) := by
  funext j
  by_cases h : midpointAt t (oldBit n j) <;> simp [restrictSheet,normalizeSheet,refinedNormalize,h]

noncomputable def foldVertex (n : ℕ) (v : Vertex (n+1)) : RefinedVertex n :=
  makeRefinedVertex n v.val.1 (restrictSheet n v.val.2)

theorem foldVertex_on_representatives (n : ℕ) (t : Position (n+1)) (s : Sheet (n+1)) :
    foldVertex n (makeVertex t s)=makeRefinedVertex n t (restrictSheet n s) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change refinedNormalize n t (restrictSheet n (normalizeSheet t s))=_
    rw [restrict_normalize,refinedNormalize_idempotent]
    rfl

theorem foldVertex_surjective (n : ℕ) : Function.Surjective (foldVertex n) := by
  rintro ⟨⟨t,s⟩,hs⟩
  refine ⟨makeVertex t (fillSheet n s false),?_⟩
  rw [foldVertex_on_representatives,restrict_fillSheet]
  exact Subtype.ext (Prod.ext rfl hs)

def refinedEdgePosition (n : ℕ) (e : Edges n×Bool) : Fin (2^(n+1)) :=
  (cutEdgeIndex n).symm (e.1.1,e.2)

noncomputable def refinedLeft (n : ℕ) (e : Edges n×Bool) : RefinedVertex n :=
  makeRefinedVertex n ⟨(refinedEdgePosition n e).val,by
    have := (refinedEdgePosition n e).isLt; omega⟩ e.1.2

noncomputable def refinedRight (n : ℕ) (e : Edges n×Bool) : RefinedVertex n :=
  makeRefinedVertex n ⟨(refinedEdgePosition n e).val+1,by
    have := (refinedEdgePosition n e).isLt; omega⟩ e.1.2

theorem refinedEdgePosition_fold (n : ℕ) (e : Edges (n+1)) :
    refinedEdgePosition n (subdividedFoldEdge n e)=e.1 :=
  (cutEdgeIndex n).symm_apply_apply e.1

theorem foldVertex_left_edge (n : ℕ) (e : Edges (n+1)) :
    foldVertex n (leftEndpoint e)=refinedLeft n (subdividedFoldEdge n e) := by
  unfold leftEndpoint refinedLeft
  rw [foldVertex_on_representatives]
  exact congrArg (fun t : Position (n+1) => makeRefinedVertex n t (restrictSheet n e.2))
    (Fin.ext (congrArg (fun i : Fin (2^(n+1)) => i.val) (refinedEdgePosition_fold n e).symm))

theorem foldVertex_right_edge (n : ℕ) (e : Edges (n+1)) :
    foldVertex n (rightEndpoint e)=refinedRight n (subdividedFoldEdge n e) := by
  unfold rightEndpoint refinedRight
  rw [foldVertex_on_representatives]
  exact congrArg (fun t : Position (n+1) => makeRefinedVertex n t (restrictSheet n e.2))
    (Fin.ext (congrArg (fun i : Fin (2^(n+1)) => i.val+1) (refinedEdgePosition_fold n e).symm))

#print axioms newestBit_midpoint_iff_odd
#print axioms foldVertex_surjective
#print axioms foldVertex_left_edge
#print axioms foldVertex_right_edge

end SparseBranching
