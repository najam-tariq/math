import Mathlib

open Set Topology ContinuousMap
open scoped BigOperators

namespace SerreFAC
namespace Cech
noncomputable section
open scoped Classical

variable {J X : Type*} [LinearOrder J] [TopologicalSpace X]

/-- Increasing tuples give the normalized alternating cochains. -/
def Tuple (J : Type*) [LinearOrder J] (n : ℕ) := {t : Fin (n+1) → J // StrictMono t}

def domain (U : J → Set X) {n} (t : Tuple J n) : Set X := {x | ∀ i, x∈U (t.val i)}

def face {n} (t : Tuple J (n+1)) (i : Fin (n+2)) : Tuple J n :=
  ⟨t.val ∘ i.succAbove,t.property.comp (Fin.strictMono_succAbove i)⟩

abbrev cochains (U : J → Set X) (A : Set X) (n : ℕ) :=
  ∀ t : Tuple J n, LocallyConstant ↥(domain U t ∩ A) ℤ

def inclusion {A B : Set X} (h : A⊆B) : C(↥A,↥B) :=
  ⟨Set.inclusion h,continuous_inclusion h⟩

def pull {A B : Set X} (h : A⊆B) : LocallyConstant ↥B ℤ →+ LocallyConstant ↥A ℤ :=
  LocallyConstant.comapAddMonoidHom (inclusion h)

@[simp] theorem pull_apply {A B : Set X} (h : A⊆B) (f : LocallyConstant ↥B ℤ) (x : ↥A) :
    pull h f x = f ⟨x.val,h x.property⟩ := rfl

omit [TopologicalSpace X] in
theorem face_inclusion (U : J → Set X) {n} (t : Tuple J (n+1)) (i : Fin (n+2)) :
    domain U t ⊆ domain U (face t i) := fun _ h j => h (i.succAbove j)

def δ {U : J → Set X} {A : Set X} {n : ℕ} (c : cochains U A n) : cochains U A (n+1) :=
  fun t => ∑ i : Fin (n+2), ((-1:ℤ)^i.val) •
    pull (inter_subset_inter_left A (face_inclusion U t i)) (c (face t i))

theorem δ_value {U : J → Set X} {A : Set X} {n : ℕ} (c : cochains U A n) (t : Tuple J (n+1))
    (x : ↥(domain U t ∩ A)) :
    δ c t x = ∑ i : Fin (n+2), (-1:ℤ)^i.val *
      c (face t i) ⟨x.val,face_inclusion U t i x.property.1,x.property.2⟩ := by
  change (LocallyConstant.evalAddMonoidHom x) (∑ i : Fin (n+2), ((-1:ℤ)^i.val) •
    pull (inter_subset_inter_left A (face_inclusion U t i)) (c (face t i))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  simp only [LocallyConstant.evalAddMonoidHom_apply,pull_apply,zsmul_eq_mul,Int.cast_id]

def restrict {U : J → Set X} {A B : Set X} {n : ℕ} (h : A ⊆ B)
    (c : cochains U B n) : cochains U A n :=
  fun t => pull (inter_subset_inter_right _ h) (c t)

@[simp] theorem restrict_value {U : J → Set X} {A B : Set X} {n : ℕ} (h : A ⊆ B)
    (c : cochains U B n) (t : Tuple J n) (x : ↥(domain U t ∩ A)) :
    restrict h c t x = c t ⟨x.val,x.property.1,h x.property.2⟩ := rfl

theorem restrict_δ {U : J → Set X} {A B : Set X} {n : ℕ} (h : A ⊆ B) (c : cochains U B n) :
    restrict h (δ c) = δ (restrict h c) := by
  funext t
  apply LocallyConstant.ext
  intro x
  simp only [restrict_value,δ_value]

theorem cochain_ext {U : J → Set X} {A : Set X} {n : ℕ} {c d : cochains U A n}
    (h : ∀ t x, c t x=d t x) : c=d := funext fun t => LocallyConstant.ext (h t)

variable {E : Type*}

structure Pieces (P : E → Set X) : Prop where
  open_piece : ∀ e, IsOpen (P e)
  separate : Pairwise (fun e f => Disjoint (P e) (P f))

theorem Pieces.unique {P : E → Set X} (H : Pieces P) {e f : E} {x : X}
    (he : x∈P e) (hf : x∈P f) : e=f := by
  by_contra h
  exact Set.disjoint_left.mp (H.separate h) he hf

theorem interInclusion_open {A B : Set X} (hB : IsOpen B) :
    IsOpenEmbedding (Set.inclusion (inter_subset_left : A ∩ B ⊆ A)) := by
  have h : IsOpen (Subtype.val ⁻¹' B : Set ↥A) := hB.preimage continuous_subtype_val
  let e : ↥(A∩B) ≃ₜ ↥(Subtype.val ⁻¹' B : Set ↥A) := {
    toFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
    invFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact h.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

theorem section_eq {T : Set X} {P : E → Set X} (s : ∀ e, LocallyConstant ↥(T∩P e) ℤ)
    {e f : E} {x : X} (hT : x∈T) (he : x∈P e) (hf : x∈P f) (h : e=f) :
    s e ⟨x,hT,he⟩ = s f ⟨x,hT,hf⟩ := by
  subst f
  rfl

/-- On domains covered by disjoint open pieces, integer-valued locally
constant sections are the product of their restrictions. -/
def paste {P : E → Set X} (H : Pieces P) {T : Set X}
    (cover : ∀ x∈T, ∃ e, x∈P e)
    (sections : ∀ e, LocallyConstant ↥(T ∩ P e) ℤ) : LocallyConstant ↥T ℤ where
  toFun := fun x => sections (Classical.choose (cover x.val x.property))
    ⟨x.val,x.property,Classical.choose_spec (cover x.val x.property)⟩
  isLocallyConstant := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    let e := Classical.choose (cover x.val x.property)
    let xe : ↥(T∩P e) := ⟨x.val,x.property,Classical.choose_spec (cover x.val x.property)⟩
    obtain ⟨V,hV,hxe,hconst⟩ := (sections e).isLocallyConstant.exists_open xe
    let inc : ↥(T∩P e) → ↥T := Set.inclusion inter_subset_left
    refine ⟨inc '' V,(interInclusion_open (H.open_piece e)).isOpenMap _ hV,⟨xe,hxe,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    have heq : Classical.choose (cover (inc y).val (inc y).property)=e :=
      H.unique (Classical.choose_spec (cover (inc y).val (inc y).property)) y.property.2
    change sections _ _ = sections e xe
    exact (section_eq sections y.property.1
      (Classical.choose_spec (cover (inc y).val (inc y).property)) y.property.2 heq).trans (hconst y hy)

theorem paste_value {P : E → Set X} (H : Pieces P) {T : Set X}
    (coverage : ∀ x∈T, ∃ e, x∈P e)
    (sections : ∀ e, LocallyConstant ↥(T ∩ P e) ℤ) {e} {x : ↥T} (hx : x.val∈P e) :
    paste H coverage sections x = sections e ⟨x.val,x.property,hx⟩ := by
  have heq := H.unique (Classical.choose_spec (coverage x.val x.property)) hx
  exact section_eq sections x.property (Classical.choose_spec (coverage x.val x.property)) hx heq

/-- Coverage of every tuple domain by the pieces is sufficient to
split the cochain group in that degree. -/
theorem split_cochains {P : E → Set X} (H : Pieces P) {U : J → Set X} {A : Set X} {n : ℕ}
    (cover : ∀ t : Tuple J n, ∀ x∈domain U t ∩ A, ∃ e, x∈P e)
    (s : ∀ e, cochains U (A∩P e) n) :
    ∃ c : cochains U A n, ∀ e, restrict (inter_subset_left : A∩P e ⊆ A) c = s e := by
  let c : cochains U A n := fun t => paste H (cover t)
    (fun e => pull (show (domain U t∩A)∩P e ⊆ domain U t∩(A∩P e) from
      fun _ h => ⟨h.1.1,h.1.2,h.2⟩) (s e t))
  refine ⟨c,fun e => cochain_ext fun t x => ?_⟩
  rw [restrict_value]
  change paste H (cover t) _ _ = _
  rw [paste_value H (cover t) _ x.property.2.2,pull_apply]

theorem restrict_jointly_inj {P : E → Set X} {U : J → Set X} {A : Set X} {n : ℕ}
    (cover : ∀ t : Tuple J n, ∀ x∈domain U t ∩ A, ∃ e, x∈P e)
    {c d : cochains U A n}
    (h : ∀ e, restrict (inter_subset_left : A∩P e ⊆ A) c =
      restrict (inter_subset_left : A∩P e ⊆ A) d) : c=d := by
  apply cochain_ext
  intro t x
  obtain ⟨e,he⟩ := cover t x.val x.property
  exact congrArg (fun z : cochains U (A∩P e) n =>
    z t ⟨x.val,x.property.1,x.property.2,he⟩) (h e)

def AllExact (U : J → Set X) (A : Set X) (n : ℕ) : Prop :=
  ∀ c : cochains U A (n+1), δ c=0 → ∃ u : cochains U A n, δ u=c

/-- For q≥2 both the incoming cochains and the degree-q cochains
split; no claim about degree one uses this argument. -/
theorem exact_by_blocks {P : E → Set X} (H : Pieces P) {U : J → Set X} {A : Set X} {n : ℕ}
    (cover₁ : ∀ t : Tuple J n, ∀ x∈domain U t ∩ A, ∃ e, x∈P e)
    (cover₂ : ∀ t : Tuple J (n+1), ∀ x∈domain U t ∩ A, ∃ e, x∈P e)
    (localExact : ∀ e, AllExact U (A∩P e) n) :
    AllExact U A n := by
  intro c hc
  have existsLocal (e : E) : ∃ u : cochains U (A∩P e) n, δ u=restrict inter_subset_left c := by
    apply localExact e
    rw [← restrict_δ, hc]
    rfl
  choose u hu using existsLocal
  obtain ⟨v,hv⟩ := split_cochains H cover₁ u
  exact ⟨v,restrict_jointly_inj cover₂ fun e => by rw [restrict_δ,hv e,hu e]⟩

#print axioms exact_by_blocks

end
end Cech
end SerreFAC
