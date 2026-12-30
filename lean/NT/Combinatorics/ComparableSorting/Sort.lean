import NT.Combinatorics.ComparableSorting.Swap
import Mathlib.Data.Finset.Max

namespace ComparableSorting

open Finset
open scoped BigOperators

noncomputable section

variable {A : Type*} [Fintype A] [PartialOrder A] [DecidableEq A] {n : ℕ}

def orderRank (x : A) : ℕ := by
  classical
  exact ((univ : Finset A).filter fun y => y<x).card

theorem orderRank_strict {x y : A} (h : x<y) : orderRank x<orderRank y := by
  classical
  apply Finset.card_lt_card
  have hs : (univ.filter fun z : A => z<x) ⊆ univ.filter fun z : A => z<y := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨mem_univ z,(Finset.mem_filter.mp hz).2.trans h⟩
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hs,?_⟩
  intro he
  have hy : x∈(univ.filter fun z : A => z<y) := Finset.mem_filter.mpr ⟨mem_univ x,h⟩
  rw [← he] at hy
  exact (lt_irrefl x) (Finset.mem_filter.mp hy).2

def potential (f : Ranking A n) : ℤ :=
  ∑ i : A, (orderRank i:ℤ)*(value f i:ℤ)

theorem swap_increases_potential {f : Ranking A n} {x y : A} (h : Inversion f x y) :
    potential f<potential (swapRanks f x y) := by
  classical
  let F (i : A) : ℤ :=
    (orderRank i:ℤ)*(value (swapRanks f x y) i:ℤ)-(orderRank i:ℤ)*(value f i:ℤ)
  have hx : x∈(univ : Finset A) := mem_univ _
  have hy : y∈(univ : Finset A).erase x := Finset.mem_erase.mpr ⟨ne_of_gt h.1,mem_univ _⟩
  have hzero : (∑ i ∈ ((univ : Finset A).erase x).erase y,F i)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨hiy,hix⟩ := Finset.mem_erase.mp hi
    dsimp only [F]
    rw [swapped_other f (Finset.mem_erase.mp hix).1 hiy,sub_self]
  have hsum : (∑ i : A, F i)=F x+F y := by
    rw [← Finset.sum_erase_add (f:=F) _ hx,← Finset.sum_erase_add (f:=F) _ hy,hzero]
    ring
  have hw : (orderRank x:ℤ)<orderRank y := by exact_mod_cast orderRank_strict h.1
  have hv : (value f y:ℤ)<value f x := by exact_mod_cast h.2
  have hprod : 0<((orderRank y:ℤ)-orderRank x)*((value f x:ℤ)-value f y) :=
    mul_pos (sub_pos.mpr hw) (sub_pos.mpr hv)
  have hgoal : 0<∑ i : A,F i := by
    rw [hsum]
    dsimp only [F]
    rw [swapped_left,swapped_right]
    linarith only [show
      (orderRank x:ℤ)*value f y-(orderRank x:ℤ)*value f x+
        ((orderRank y:ℤ)*value f x-(orderRank y:ℤ)*value f y) =
        ((orderRank y:ℤ)-orderRank x)*((value f x:ℤ)-value f y) by ring,
      hprod]
  unfold potential
  simpa only [F,Finset.sum_sub_distrib,sub_pos] using hgoal

theorem bestInversion_exists {f : Ranking A n} (h : ∃ x y, Inversion f x y) :
    ∃ x y, BestInversion f x y := by
  classical
  let S : Finset (A×A) := univ.filter (fun z => Inversion f z.1 z.2)
  have hS : S.Nonempty := by
    obtain ⟨x,y,hxy⟩ := h
    exact ⟨(x,y),Finset.mem_filter.mpr ⟨mem_univ _,hxy⟩⟩
  obtain ⟨⟨x,y⟩,hxy,hm⟩ := Finset.exists_max_image S
    (fun z => value f z.1-value f z.2) hS
  exact ⟨x,y,(Finset.mem_filter.mp hxy).2,
    fun i j hij => hm (i,j) (Finset.mem_filter.mpr ⟨mem_univ _,hij⟩)⟩

def IsLinearExtension (f : Ranking A n) : Prop := ∀ x y : A, x<y → f x<f y

/-- A maximum of the integer sorting potential among the admissible
states cannot contain any inverted comparable pair. -/
theorem exists_sorted_with_barriers (initial : Ranking A n) :
    ∃ sorted : Ranking A n, IsLinearExtension sorted ∧ HasBarrier initial sorted := by
  classical
  let S : Finset (Ranking A n) := univ.filter (HasBarrier initial)
  have hs : S.Nonempty := ⟨initial,Finset.mem_filter.mpr ⟨mem_univ _,initial_barrier initial⟩⟩
  obtain ⟨f,hf,hm⟩ := Finset.exists_max_image S potential hs
  have hbar := (Finset.mem_filter.mp hf).2
  refine ⟨f,?_,hbar⟩
  intro x y hxy
  by_contra! hle
  have hne : f y≠f x := fun h => hxy.ne (f.injective h).symm
  have hne' : value f y≠value f x := fun h => hne (Fin.ext h)
  have hv : value f y<value f x := lt_of_le_of_ne hle hne'
  obtain ⟨i,j,hBest⟩ := bestInversion_exists (f:=f) ⟨x,y,hxy,hv⟩
  have hb := barrier_after_best hbar hBest
  exact (not_le_of_gt (swap_increases_potential hBest.1))
    (hm _ (Finset.mem_filter.mpr ⟨mem_univ _,hb⟩))

#print axioms exists_sorted_with_barriers

end
end ComparableSorting
