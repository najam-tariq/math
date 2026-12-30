import NT.AlgebraicGeometry.CechCohomology.CechComplex
import NT.AlgebraicGeometry.CechCohomology.FixedOpenAlgebra

open Set

namespace SerreFAC.Cech
noncomputable section
open scoped Classical

variable {J X : Type*} [LinearOrder J] [TopologicalSpace X]

def added (U : J → Set X) (E : Set X) : WithTop J → Set X
  | none => E
  | some j => U j

omit [LinearOrder J] [TopologicalSpace X] in
@[simp] theorem added_coe (U : J → Set X) (E : Set X) (j : J) :
    added U E (j:WithTop J)=U j := rfl
omit [LinearOrder J] [TopologicalSpace X] in
@[simp] theorem added_top (U : J → Set X) (E : Set X) :
    added U E ⊤=E := rfl

def oldTuple {n : ℕ} (t : Tuple J n) : Tuple (WithTop J) n :=
  ⟨fun i => (t.val i : WithTop J),WithTop.coe_strictMono.comp t.property⟩

def withoutTop {n : ℕ} (t : Tuple (WithTop J) n) (h : ∀ i, t.val i≠⊤) : Tuple J n :=
  ⟨fun i => (t.val i).untop (h i),fun i j hij => by
    apply WithTop.coe_lt_coe.mp
    simpa only [WithTop.coe_untop] using t.property hij⟩

theorem old_withoutTop {n : ℕ} (t : Tuple (WithTop J) n) (h : ∀ i, t.val i≠⊤) :
    oldTuple (withoutTop t h)=t := by
  apply Subtype.ext
  funext i
  exact WithTop.coe_untop _ _

theorem withoutTop_old {n : ℕ} (t : Tuple J n) :
    withoutTop (oldTuple t) (fun _ => WithTop.coe_ne_top)=t := by
  apply Subtype.ext
  funext i
  rfl

omit [TopologicalSpace X] in
theorem old_domain (U : J → Set X) (E : Set X) {n : ℕ} (t : Tuple J n) :
    domain (added U E) (oldTuple t)=domain U t := rfl

def appendTop {n : ℕ} (t : Tuple J n) : Tuple (WithTop J) (n+1) := by
  refine ⟨Fin.snoc (fun i => (t.val i : WithTop J)) ⊤,?_⟩
  intro i j hij
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => exact (lt_irrefl _ hij).elim
    | cast i => simpa only [Fin.snoc_castSucc,Fin.snoc_last] using (WithTop.coe_lt_top (a := t.val i))
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
    | cast i =>
      simp only [Fin.snoc_castSucc,WithTop.coe_lt_coe]
      exact t.property (Fin.castSucc_lt_castSucc_iff.mp hij)

omit [TopologicalSpace X] in
theorem app_domain (U : J → Set X) (E : Set X) {n : ℕ} (t : Tuple J n) :
    domain (added U E) (appendTop t)=domain U t ∩ E := by
  ext x
  constructor
  · intro h
    refine ⟨fun i => ?_,?_⟩
    · simpa only [appendTop,Fin.snoc_castSucc,added_coe] using h i.castSucc
    · simpa only [appendTop,Fin.snoc_last,added_top] using h (Fin.last _)
  · intro h i
    induction i using Fin.lastCases with
    | last => simpa only [appendTop,Fin.snoc_last,added_top] using h.2
    | cast i => simpa only [appendTop,Fin.snoc_castSucc,added_coe] using h.1 i

theorem every_new_tuple {n : ℕ} (t : Tuple (WithTop J) (n+1)) (h : ∃ i, t.val i=⊤) :
    ∃ s : Tuple J n, t=appendTop s := by
  obtain ⟨i,hi⟩ := h
  have hlast : t.val (Fin.last (n+1))=⊤ :=
    top_unique (hi ▸ t.property.monotone (Fin.le_last i))
  let init : Tuple (WithTop J) n :=
    ⟨t.val ∘ Fin.castSucc,t.property.comp Fin.strictMono_castSucc⟩
  have hneq (i : Fin (n+1)) : init.val i≠⊤ :=
    ne_of_lt (hlast ▸ t.property i.castSucc_lt_last)
  refine ⟨withoutTop init hneq,?_⟩
  apply Subtype.ext
  funext j
  induction j using Fin.lastCases with
  | last => simpa only [appendTop,Fin.snoc_last] using hlast
  | cast j =>
    simp only [appendTop,Fin.snoc_castSucc]
    exact (WithTop.coe_untop _ _).symm

def forget (U : J → Set X) (E A : Set X) (n : ℕ) :
    cochains (added U E) A n →+ cochains U A n where
  toFun := fun c t => c (oldTuple t)
  map_zero' := rfl
  map_add' := by intro c d; rfl

theorem forget_commutes (U : J → Set X) (E A : Set X) (n : ℕ)
    (c : cochains (added U E) A n) :
    forget U E A (n+1) (δ c) = δ (forget U E A n c) := by
  apply cochain_ext
  intro t x
  change δ c (oldTuple t) x = δ (forget U E A n c) t x
  simp only [δ_value]
  rfl

theorem forget_surjective (U : J → Set X) (E A : Set X) (n : ℕ) :
    Function.Surjective (forget U E A n) := by
  intro c
  let d : cochains (added U E) A n := fun t =>
    if h : ∀ i, t.val i≠⊤ then
      pull (show domain (added U E) t∩A ⊆ domain U (withoutTop t h)∩A by
        rw [← old_domain U E,old_withoutTop]) (c (withoutTop t h))
    else 0
  refine ⟨d,cochain_ext fun t x => ?_⟩
  let h : ∀ i, (oldTuple t).val i≠⊤ := fun _ => WithTop.coe_ne_top
  change d (oldTuple t) x = c t x
  simp only [d,dif_pos h,pull_apply]
  exact eval_tuple_eq c (withoutTop_old t) rfl

def normalizedComplex (U : J → Set X) (A : Set X) : IntegralComplex where
  C := cochains U A
  d := dHom U A
  square := fun _ x => delta_squared x

def forgetComplex (U : J → Set X) (E A : Set X) :
    Forget (normalizedComplex U A) (normalizedComplex (added U E) A) where
  project := forget U E A
  commute := forget_commutes U E A
  onto := forget_surjective U E A

#print axioms forget_surjective
#print axioms every_new_tuple
#print axioms forgetComplex

end
end SerreFAC.Cech
