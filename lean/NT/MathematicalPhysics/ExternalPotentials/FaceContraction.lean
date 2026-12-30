import NT.MathematicalPhysics.ExternalPotentials.WickMatchings

namespace KontsevichExternal

open KontsevichPotential Function
open scoped NNReal BigOperators

noncomputable section

variable {α β : Type*} {n : ℕ}

/-- The two endpoints of paired matrix entries are transposed. -/
def AdmissibleLabels (γ : α → α) (m : List (α × α)) (z : α → β) : Prop :=
  ∀ p ∈ m, z p.2=z (γ p.1) ∧ z (γ p.2)=z p.1

def pairStep [DecidableEq α] (γ : α → α) (m : List (α × α)) (i : α) : α :=
  m.foldr (fun p next => if i=p.1 then γ p.2 else if i=p.2 then γ p.1 else next) i

theorem pairStep_label [DecidableEq α] {γ : α → α} {m : List (α × α)} {z : α → β}
    (h : AdmissibleLabels γ m z) (i : α) : z (pairStep γ m i) = z i := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    have ha := h a (List.mem_cons_self ..)
    simp only [pairStep,List.foldr_cons]
    split
    · rename_i h
      rw [h,ha.2]
    · split
      · rename_i h
        rw [h,ha.1]
      · exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem pairStep_iterate_label [DecidableEq α] {γ : α → α} {m : List (α × α)}
    {z : α → β} (h : AdmissibleLabels γ m z) (k : ℕ) (i : α) :
    z ((pairStep γ m)^[k] i) = z i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',pairStep_label h,ih]

/-- A checked labelling of all boundary cycles. Each position has a path
along the matching-induced step to the displayed representative. -/
structure FaceCertificate [DecidableEq α] (γ : α → α) (m : List (α × α))
    (β : Type*) (limit : ℕ) where
  face : α → β
  repr : β → α
  face_repr : ∀ p, face (repr p)=p
  endpoints : AdmissibleLabels γ m face
  reach : ∀ i, ∃ t : Fin limit, (pairStep γ m)^[t.val] i=repr (face i)

def FaceCertificate.labelsEquiv [DecidableEq α] {γ : α → α} {m : List (α × α)}
    {limit : ℕ} (C : FaceCertificate γ m β limit) (ι : Type*) :
    (β → ι) ≃ {z : α → ι // AdmissibleLabels γ m z} where
  toFun g := ⟨g ∘ C.face,fun p hp =>
    let h := C.endpoints p hp
    ⟨congrArg g h.1,congrArg g h.2⟩⟩
  invFun z := z.val ∘ C.repr
  left_inv g := by
    funext p
    exact congrArg g (C.face_repr p)
  right_inv z := by
    apply Subtype.ext
    funext i
    obtain ⟨t, ht⟩ := C.reach i
    change z.val (C.repr (C.face i))=z.val i
    rw [← ht,pairStep_iterate_label z.property]

def covarianceWord (lam : Fin n → ℝ≥0) (γ : α → α) (m : List (α × α)) (z : α → Fin n) : ℂ :=
  (m.map (fun p => entryCovariance lam (z (γ p.1)) (z p.1))).prod

theorem pairingProduct_admissible (lam : Fin n → ℝ≥0) (γ : α → α)
    (m : List (α × α)) (z : α → Fin n) (h : AdmissibleLabels γ m z) :
    pairingProduct lam (fun i => (z i,z (γ i))) m=covarianceWord lam γ m z := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  obtain ⟨h₁,h₂⟩ := h p hp
  simp [gaussianPair,h₁,h₂]

theorem pairingProduct_not_admissible (lam : Fin n → ℝ≥0) (γ : α → α)
    (m : List (α × α)) (z : α → Fin n) (h : ¬AdmissibleLabels γ m z) :
    pairingProduct lam (fun i => (z i,z (γ i))) m=0 := by
  classical
  unfold AdmissibleLabels at h
  push Not at h
  obtain ⟨p,hp,hn⟩ := h
  unfold pairingProduct
  apply List.prod_eq_zero
  refine List.mem_map.mpr ⟨p,hp,?_⟩
  have he : (z p.2,z (γ p.2)) ≠ (z (γ p.1),z p.1) :=
    fun h => hn (congrArg Prod.fst h) (congrArg Prod.snd h)
  simp [gaussianPair,he]

/-- The ordered Wick product summed over original matrix labels equals
the unconstrained sum over face labels; repeating face labels is allowed. -/
theorem contract_pairing [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {γ : α → α} {m : List (α × α)} {limit : ℕ}
    (C : FaceCertificate γ m β limit) (lam : Fin n → ℝ≥0) :
    (∑ z : α → Fin n, pairingProduct lam (fun i => (z i,z (γ i))) m) =
      ∑ z : β → Fin n, covarianceWord lam γ m (z ∘ C.face) := by
  classical
  have h (z : α → Fin n) :
      pairingProduct lam (fun i => (z i,z (γ i))) m =
        if AdmissibleLabels γ m z then covarianceWord lam γ m z else 0 := by
    split
    · exact pairingProduct_admissible lam γ m z ‹_›
    · exact pairingProduct_not_admissible lam γ m z ‹_›
  simp_rw [h]
  rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
  exact ((C.labelsEquiv (Fin n)).sum_comp
    (fun z : {z : α → Fin n // AdmissibleLabels γ m z} => covarianceWord lam γ m z.val)).symm

#print axioms contract_pairing

end
end KontsevichExternal
