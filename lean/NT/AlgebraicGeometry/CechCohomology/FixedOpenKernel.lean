import NT.AlgebraicGeometry.CechCohomology.FixedOpen

open Set
open scoped BigOperators Classical

namespace SerreFAC.Cech
noncomputable section

variable {J X : Type*} [LinearOrder J] [TopologicalSpace X]

omit [TopologicalSpace X] in
theorem append_last_face {n : ℕ} (t : Tuple J n) :
    face (appendTop t) (Fin.last (n+1))=oldTuple t := by
  apply Subtype.ext
  funext i
  simp [face,appendTop,oldTuple]

omit [TopologicalSpace X] in
theorem append_face {n : ℕ} (t : Tuple J (n+1)) (i : Fin (n+2)) :
    face (appendTop t) i.castSucc = appendTop (face t i) := by
  apply Subtype.ext
  funext j
  cases j using Fin.lastCases with
  | last =>
    have h : i.castSucc ≤ (Fin.last (n+1)).castSucc :=
      Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _)
    simp only [face,appendTop,Function.comp_apply,Fin.succAbove_of_le_castSucc _ _ h,
      Fin.succ_last,Fin.snoc_last]
  | cast j =>
    simp only [face,appendTop,Function.comp_apply,Fin.castSucc_succAbove_castSucc,Fin.snoc_castSucc]

def kernelReading {U : J → Set X} {E A : Set X} {n : ℕ} (c : cochains (added U E) A (n+1)) :
    cochains U (A∩E) n := fun t =>
  pull (show domain U t∩(A∩E) ⊆ domain (added U E) (appendTop t) ∩ A by
    rw [app_domain]
    exact fun _ h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩) (c (appendTop t))

theorem kernel_value {U : J → Set X} {E A : Set X} {n : ℕ}
    (c : cochains (added U E) A (n+1)) (t : Tuple J n) (x : ↥(domain U t∩(A∩E))) :
    kernelReading c t x = c (appendTop t)
      ⟨x.val,by rw [app_domain]; exact ⟨x.property.1,x.property.2.2⟩,x.property.2.1⟩ := rfl

theorem kernel_reading_commutes {U : J → Set X} {E A : Set X} {n : ℕ}
    (c : cochains (added U E) A (n+1)) (hc : forget U E A (n+1) c=0) :
    kernelReading (δ c) = δ (kernelReading c) := by
  apply cochain_ext
  intro t x
  simp only [kernel_value,δ_value]
  rw [Fin.sum_univ_castSucc]
  have hx : x.val ∈ domain (added U E) (face (appendTop t) (Fin.last (n+2))) := by
    rw [append_last_face,old_domain]
    exact x.property.1
  have hlast : c (face (appendTop t) (Fin.last (n+2)))
    ⟨x.val,hx,x.property.2.1⟩=0 := by
    have h := congrFun hc t
    have hz : c (oldTuple t) ⟨x.val,x.property.1,x.property.2.1⟩=0 :=
      DFunLike.congr_fun h ⟨x.val,x.property.1,x.property.2.1⟩
    exact (eval_tuple_eq c (append_last_face t) rfl).trans hz
  rw [hlast,mul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.val_castSucc]
  congr 1
  apply eval_tuple_eq c (append_face t i) rfl

theorem kernel_reading_injective {U : J → Set X} {E A : Set X} {n : ℕ}
    {c d : cochains (added U E) A (n+1)}
    (hc : forget U E A (n+1) c=0) (hd : forget U E A (n+1) d=0)
    (h : kernelReading c=kernelReading d) : c=d := by
  apply cochain_ext
  intro t x
  by_cases hn : ∃ i, t.val i=⊤
  · obtain ⟨s,hs⟩ := every_new_tuple t hn
    subst t
    let z : X := x.val
    have hx : z∈domain (added U E) (appendTop s)∩A := x.property
    rw [app_domain] at hx
    exact DFunLike.congr_fun (congrFun h s) ⟨z,hx.1.1,hx.2,hx.1.2⟩
  · have hn' : ∀ i, t.val i ≠ ⊤ := fun i hi => hn ⟨i,hi⟩
    have ht := old_withoutTop t hn'
    let z := x.val
    have hx : z∈domain (added U E) t∩A := x.property
    rw [← ht] at hx
    let y : ↥(domain U (withoutTop t hn')∩A) := ⟨z,hx⟩
    have hzero : c (oldTuple (withoutTop t hn')) y = d (oldTuple (withoutTop t hn')) y :=
      (DFunLike.congr_fun (congrFun hc (withoutTop t hn')) y).trans
        (DFunLike.congr_fun (congrFun hd (withoutTop t hn')) y).symm
    exact (eval_tuple_eq c ht rfl).symm.trans (hzero.trans (eval_tuple_eq d ht rfl))

#print axioms kernel_reading_commutes
#print axioms kernel_reading_injective

end
end SerreFAC.Cech
