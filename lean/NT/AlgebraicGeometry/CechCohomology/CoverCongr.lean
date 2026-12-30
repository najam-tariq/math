import NT.AlgebraicGeometry.CechCohomology.CechComplex

open Set

namespace SerreFAC.Cech
noncomputable section

variable {J X : Type*} [LinearOrder J] [TopologicalSpace X]

/-- Two families with the same opens after restriction to A give
identical cochain groups up to proof transport. Empty members are
allowed. -/
def AgreeOn (U V : J → Set X) (A : Set X) : Prop :=
  ∀ j x, x∈A → (x∈U j ↔ x∈V j)

theorem AgreeOn.symm {U V : J → Set X} {A : Set X} (h : AgreeOn U V A) :
    AgreeOn V U A := fun j x hx => (h j x hx).symm

theorem AgreeOn.domains {U V : J → Set X} {A : Set X} (h : AgreeOn U V A)
    {n : ℕ} (t : Tuple J n) :
    domain U t∩A=domain V t∩A := by
  ext x
  exact ⟨fun hx => ⟨fun j => (h (t.val j) x hx.2).mp (hx.1 j),hx.2⟩,
    fun hx => ⟨fun j => (h (t.val j) x hx.2).mpr (hx.1 j),hx.2⟩⟩

def AgreeOn.move {U V : J → Set X} {A : Set X} (h : AgreeOn U V A) {n : ℕ} :
    cochains U A n →+ cochains V A n where
  toFun := fun c t => pull (h.domains t).ge (c t)
  map_zero' := rfl
  map_add' := by intro s t; rfl

theorem AgreeOn.move_symm {U V : J → Set X} {A : Set X} (h : AgreeOn U V A)
    {n : ℕ} (c : cochains U A n) : h.symm.move (h.move c)=c := by
  apply cochain_ext
  intro t x
  rfl

theorem AgreeOn.move_commutes {U V : J → Set X} {A : Set X} (h : AgreeOn U V A)
    {n : ℕ} (c : cochains U A n) : h.move (δ c)=δ (h.move c) := by
  apply cochain_ext
  intro t x
  change pull (h.domains t).ge (δ c t) x = δ (h.move c) t x
  simp only [pull_apply,δ_value]
  rfl

theorem AgreeOn.exact_iff {U V : J → Set X} {A : Set X} (h : AgreeOn U V A) (n : ℕ) :
    AllExact U A n ↔ AllExact V A n := by
  have forward {U V : J → Set X} (h : AgreeOn U V A) (hex : AllExact U A n) :
      AllExact V A n := by
    intro c hc
    have hc' : δ (h.symm.move c)=0 := by
      rw [← h.symm.move_commutes,hc,map_zero]
    obtain ⟨u,hu⟩ := hex _ hc'
    exact ⟨h.move u,by rw [← h.move_commutes,hu,h.symm.move_symm]⟩
  exact ⟨forward h,forward h.symm⟩

theorem AllExact.empty (U : J → Set X) (n : ℕ) : AllExact U ∅ n := by
  intro c _
  refine ⟨0,?_⟩
  apply cochain_ext
  intro t x
  exact (x.property.2 : False).elim

#print axioms AgreeOn.exact_iff

end
end SerreFAC.Cech
