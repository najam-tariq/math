import NT.AlgebraicGeometry.CechCohomology.CechCochains

open Set Topology
open scoped BigOperators Simplicial

namespace SerreFAC.Cech
noncomputable section
open scoped Classical

variable {J X : Type*} [LinearOrder J] [TopologicalSpace X]

theorem commuting_faces {n : ℕ} (t : Tuple J (n+2))
    (j : Fin (n+3)) (i : Fin (n+2)) (h : j.val ≤ i.val) :
    face (face t j) i = face (face t i.succ) (j.castLT (h.trans_lt i.isLt)) := by
  apply Subtype.ext
  funext k
  have hs := SimplexCategory.δ_comp_δ'' (n := n)
    (i := j) (j := i) (by exact h)
  have hh := congrArg (fun f => f.toOrderHom k) hs
  exact congrArg t.val hh.symm

theorem eval_tuple_eq {U : J → Set X} {A : Set X} {n : ℕ} (c : cochains U A n)
    {t s : Tuple J n} (h : t=s) {x : ↥(domain U t∩A)} {y : ↥(domain U s∩A)}
    (he : x.val=y.val) :
    c t x=c s y := by
  subst s
  exact congrArg (c t) (Subtype.ext he)

theorem delta_squared {U : J → Set X} {A : Set X} {n : ℕ} (c : cochains U A n) :
    δ (δ c)=0 := by
  apply cochain_ext
  intro t x
  simp only [δ_value,Pi.zero_apply,LocallyConstant.zero_apply,Finset.mul_sum,
    ← Finset.sum_product',Finset.univ_product_univ]
  let P := Fin (n+3) × Fin (n+2)
  let S : Finset P := Finset.univ.filter (fun ji : P => ji.1.val ≤ ji.2.val)
  rw [← Finset.sum_add_sum_compl S,← eq_neg_iff_add_eq_zero,← Finset.sum_neg_distrib]
  let φ : ∀ ji : P, ji∈S → P := fun ji hj =>
    (ji.2.succ,ji.1.castLT (Nat.lt_of_le_of_lt (Finset.mem_filter.mp hj).2 ji.2.isLt))
  apply Finset.sum_bij φ
  · intro ji hji
    simp_rw [S,φ,Finset.compl_filter,Finset.mem_filter_univ,Fin.val_succ,Fin.val_castLT] at hji ⊢
    omega
  · rintro ⟨j,i⟩ hj ⟨j',i'⟩ hj' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ,Fin.castSucc_castLT] using congrArg Fin.castSucc (congrArg Prod.snd h),
      by simpa [φ] using congrArg Prod.fst h⟩
  · rintro ⟨j,i⟩ h
    simp_rw [S,Finset.compl_filter,Finset.mem_filter_univ,not_le] at h
    refine ⟨(i.castSucc,j.pred ?_),?_,?_⟩
    · rintro rfl
      exact (Nat.not_lt_zero _ h)
    · simpa [S] using Nat.le_sub_one_of_lt h
    · simp only [φ,Fin.castLT_castSucc,Fin.succ_pred]
  · rintro ⟨j,i⟩ hj
    have h := (Finset.mem_filter.mp hj).2
    have H := commuting_faces t j i h
    have hEval := eval_tuple_eq c H (x := ⟨x.val,
        face_inclusion U (face t j) i (face_inclusion U t j x.property.1),x.property.2⟩)
      (y := ⟨x.val,face_inclusion U (face t i.succ) (j.castLT (h.trans_lt i.isLt))
        (face_inclusion U t i.succ x.property.1),x.property.2⟩) rfl
    dsimp [φ]
    rw [hEval]
    simp only [pow_add,pow_one]
    ring

def dHom (U : J → Set X) (A : Set X) (n : ℕ) : cochains U A n →+ cochains U A (n+1) where
  toFun := δ
  map_zero' := by
    apply cochain_ext
    intro t x
    simp [δ_value]
  map_add' := by
    intro c e
    apply cochain_ext
    intro t x
    simp [δ_value,mul_add,Finset.sum_add_distrib]

def cycles (U : J → Set X) (A : Set X) (n : ℕ) := (dHom U A n).ker

def boundaries (U : J → Set X) (A : Set X) (n : ℕ) :
    AddSubgroup (cycles U A (n+1)) := (dHom U A n).range.comap (cycles U A (n+1)).subtype

abbrev Hpos (U : J → Set X) (A : Set X) (n : ℕ) :=
  (cycles U A (n+1)) ⧸ boundaries U A n

theorem Hpos_trivial_iff {U : J → Set X} {A : Set X} {n : ℕ} :
    (∀ z : Hpos U A n, z=0) ↔ AllExact U A n := by
  constructor
  · intro h c hc
    obtain hZ := h (QuotientAddGroup.mk' (boundaries U A n) ⟨c,hc⟩)
    exact (QuotientAddGroup.eq_zero_iff (⟨c,hc⟩ : cycles U A (n+1))).mp hZ
  · intro h z
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries U A n) z
    exact (QuotientAddGroup.eq_zero_iff x).mpr (h x.val x.property)

#print axioms delta_squared
#print axioms Hpos_trivial_iff

end
end SerreFAC.Cech
