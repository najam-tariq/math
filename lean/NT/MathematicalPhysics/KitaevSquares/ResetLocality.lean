import NT.MathematicalPhysics.KitaevSquares.FiniteFlip
import NT.MathematicalPhysics.KitaevSquares.QuantumReset

namespace LocalSquares

open Finset

noncomputable section

def collar (B : Config) : Config := B∪B.biUnion neighbors

theorem collar_contains (B : Config) : B⊆collar B := subset_union_left

theorem neighbor_in_collar {B : Config} {x y : Site} (hx : x∈B) (h : gridAdjacent x y) :
    y∈collar B :=
  mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨x,hx,adjacent_mem_neighbors h⟩))

def removedPairs (F B : Config) : Finset (Site×Site) :=
  F ×ˢ F \ ((F\B) ×ˢ (F\B))

theorem mem_removedPairs {F B : Config} {x y : Site} :
    (x,y)∈removedPairs F B ↔ x∈F ∧ y∈F ∧ (x∈B ∨ y∈B) := by
  classical
  simp only [removedPairs,mem_sdiff,mem_product]
  tauto

def totalCoupling (F : Config) : ℝ := ∑ x∈F, ∑ y∈F, extraCoupling x y

theorem removalCouplings_exact (F B : Config) :
    totalCoupling F-totalCoupling (F\B) =
      ∑ i∈removedPairs F B, extraCoupling i.1 i.2 := by
  classical
  have h := Finset.sum_sdiff (f:=fun i : Site×Site=>extraCoupling i.1 i.2)
    (product_subset_product (sdiff_subset (s:=F) (t:=B)) (sdiff_subset (s:=F) (t:=B)))
  rw [Finset.sum_product,Finset.sum_product] at h
  unfold totalCoupling
  exact eq_sub_iff_add_eq.mpr h |>.symm

theorem removalCouplings_local (F B : Config) :
    (∑ i∈removedPairs (F∩collar B) B, extraCoupling i.1 i.2)=
      ∑ i∈removedPairs F B, extraCoupling i.1 i.2 := by
  classical
  apply sum_subset
  · rintro ⟨x,y⟩ hi
    obtain ⟨hx,hy,h⟩ := mem_removedPairs.mp hi
    exact mem_removedPairs.mpr ⟨(mem_inter.mp hx).1,(mem_inter.mp hy).1,h⟩
  · rintro ⟨x,y⟩ hi hn
    obtain ⟨hx,hy,hB⟩ := mem_removedPairs.mp hi
    have hnot : ¬gridAdjacent x y := by
      intro hG
      apply hn
      refine mem_removedPairs.mpr ⟨mem_inter.mpr ⟨hx,?_⟩,mem_inter.mpr ⟨hy,?_⟩,hB⟩
      · rcases hB with h|h
        · exact collar_contains B h
        · exact neighbor_in_collar h (gridAdjacent_symm hG)
      · rcases hB with h|h
        · exact neighbor_in_collar h hG
        · exact collar_contains B h
    simp [extraCoupling,hnot]

def pinSum (F : Config) : ℝ := ∑ x∈F, exterior x

theorem pin_removal (F B : Config) :
    pinSum F-pinSum (F\B)=pinSum (F∩B) := by
  have he : F\(F∩B)=F\B := by
    ext x
    simp only [mem_sdiff,mem_inter]
    tauto
  have hs := Finset.sum_sdiff (f:=exterior) (inter_subset_left (s₁:=F) (s₂:=B))
  rw [he] at hs
  unfold pinSum
  linarith only [hs]

def sumCages (F : Config) : ℝ := ∑' k, cageCost F k

theorem cage_sum_removal (F : Config) (k : ℕ) :
    sumCages F-sumCages (F\cageSet k)=cageCost F k := by
  have hOne : HasSum (fun l : ℕ=>if l=k then cageCost F k else 0) (cageCost F k) :=
    hasSum_ite_eq _ _
  have hEq := (cageCost_summable (F\cageSet k)).hasSum.add hOne
  have he (l : ℕ) : cageCost (F\cageSet k) l+(if l=k then cageCost F k else 0)=cageCost F l := by
    split
    · rename_i hl
      subst l
      have hz : cageCost (F\cageSet k) k=0 := by
        rw [cageCost,spinOn_reset_same]
        exact constant_perimeter_energy _ false
      rw [hz,zero_add]
    · rename_i hl
      simp only [add_zero,cageCost,spinOn_reset_other _ (Ne.symm hl)]
  simp only [he] at hEq
  have hh := hEq.tsum_eq
  unfold sumCages
  linarith only [hh]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem reset_shift_local (F B : Config)
    (hB : (∃ k, B=cageSet k) ∨ ∃ x, ¬OnCage x ∧ B={x}) :
    energy (F\B)-energy F=energy ((F∩collar B)\B)-energy (F∩collar B) := by
  have hpin : F∩collar B∩B=F∩B := by
    ext x
    simp only [mem_inter]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,collar_contains B h.2⟩,h.2⟩⟩
  have hpin' := pin_removal F B
  have hpin'' := pin_removal (F∩collar B) B
  rw [hpin] at hpin''
  have hcouple₁ := removalCouplings_exact F B
  have hcouple₂ := removalCouplings_exact (F∩collar B) B
  rw [removalCouplings_local F B] at hcouple₂
  have hcage : sumCages F-sumCages (F\B) =
      sumCages (F∩collar B)-sumCages ((F∩collar B)\B) := by
    rcases hB with ⟨k,rfl⟩|⟨x,hx,rfl⟩
    · rw [cage_sum_removal,cage_sum_removal]
      unfold cageCost
      congr 1
      funext v
      unfold spinOn
      apply decide_eq_decide.mpr
      have hmem : embedded k v∈collar (cageSet k) :=
        (collar_contains (cageSet k)) (a:=embedded k v) (embedded_mem_cage k v)
      rw [mem_inter]
      exact ⟨fun h=>⟨h,hmem⟩,And.left⟩
    · simp only [sumCages,cageCost,spinOn_reset_exterior _ hx,sub_self]
  change sumCages (F\B)+pinSum (F\B)+totalCoupling (F\B)-
      (sumCages F+pinSum F+totalCoupling F)=
    sumCages ((F∩collar B)\B)+pinSum ((F∩collar B)\B)+totalCoupling ((F∩collar B)\B)-
      (sumCages (F∩collar B)+pinSum (F∩collar B)+totalCoupling (F∩collar B))
  linarith only [hpin',hpin'',hcouple₁,hcouple₂,hcage]

theorem reset_local (F B A : Config)
    (hB : (∃ k, B=cageSet k) ∨ ∃ x, ¬OnCage x ∧ B={x}) :
    resetCost B A F=resetCost B A (F∩collar B) := by
  unfold resetCost
  have hEq : F∩collar B∩B=F∩B := by
    ext x
    simp only [mem_inter]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,collar_contains B h.2⟩,h.2⟩⟩
  by_cases h : F∩B=A
  · rw [if_pos h,if_pos (hEq.trans h)]
    exact reset_shift_local F B hB
  · simp [h,hEq]

/-- Checking the finite local ground-state inequalities on the exact
interaction collar supplies the unique local density matrices. -/
theorem exact_local_ground_unique (S : LocalDensities)
    (h : ∀ B, ((∃ k, B=cageSet k) ∨ ∃ x, ¬OnCage x ∧ B={x}) →
      ∀ A∈B.powerset, 0≤∑ F∈(collar B).powerset, (S.entry (collar B) F F).re*resetCost B A F)
    {D F G : Config} (hF : F⊆D) (hG : G⊆D) :
    S.entry D F G=if F=∅ ∧ G=∅ then 1 else 0 :=
  kraus_unique_product S (fun B hB=>⟨collar B,collar_contains B,h B hB⟩) hF hG

def vacuumEntry (_ : Config) (F G : Config) : ℂ :=
  if F=∅ ∧ G=∅ then 1 else 0

def vacuumDensities : LocalDensities where
  entry := vacuumEntry
  diag_nonneg := by
    intro D F _
    by_cases h : F=∅ <;> simp [vacuumEntry,h]
  trace_one := by
    intro D
    rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset D))]
    · simp [vacuumEntry]
    · intro F _ h
      simp [vacuumEntry,h]
  schwarz := by
    intro D F G _ _
    by_cases hF : F=∅ <;> by_cases hG : G=∅ <;> simp [vacuumEntry,hF,hG]
  imaginary_diagonal := by
    intro D F _
    by_cases h : F=∅ <;> simp [vacuumEntry,h]
  site_coherence := by
    intro D x hx
    have he : (∑ F∈D.powerset.filter (fun G=>x∈G), (vacuumEntry D F F).re)=0 := by
      refine sum_eq_zero (fun F hF=>?_ )
      have hn : F≠∅ := fun h=>by simpa [h] using (mem_filter.mp hF).2
      simp [vacuumEntry,hn]
    rw [he]
    simp [vacuumEntry]

theorem vacuum_local_test (B A : Config) :
    0≤∑ F∈(collar B).powerset, (vacuumDensities.entry (collar B) F F).re*resetCost B A F := by
  apply sum_nonneg
  intro F _
  by_cases h : F=∅
  · subst F; simp [resetCost,energy_vacuum]
  · simp [vacuumDensities,vacuumEntry,h]

#print axioms reset_local
#print axioms exact_local_ground_unique
end
end LocalSquares
