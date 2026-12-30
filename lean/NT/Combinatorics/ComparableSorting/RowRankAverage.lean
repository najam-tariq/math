import NT.Combinatorics.ComparableSorting.Swap
import NT.Combinatorics.ComparableSorting.LogSlopes
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

namespace ComparableSorting

open Finset
open scoped BigOperators

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}

def rowRankCount (f : Ranking A n) (S : Finset A) (i : A) : ℕ :=
  (S.filter fun j => f i≤f j).card

theorem rowRankCount_pos (f : Ranking A n) {S : Finset A} {i : A} (hi : i∈S) :
    0<rowRankCount f S i :=
  Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,le_rfl⟩⟩

theorem rowRankCount_strict (f : Ranking A n) {S : Finset A} {i j : A} (hi : i∈S)
    (hij : f i<f j) : rowRankCount f S j<rowRankCount f S i := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro x hx
    obtain ⟨hxs,hx'⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxs,hij.le.trans hx'⟩
  · intro he
    have hx : i ∈ S.filter (fun x => f i≤f x) := Finset.mem_filter.mpr ⟨hi,le_rfl⟩
    rw [← he] at hx
    exact (not_le_of_gt hij) (Finset.mem_filter.mp hx).2

theorem rowRankCount_image (f : Ranking A n) (S : Finset A) :
    S.image (rowRankCount f S)=Icc 1 S.card := by
  have hs : S.image (rowRankCount f S) ⊆ Icc 1 S.card := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨rowRankCount_pos f hi,Finset.card_le_card (Finset.filter_subset _ _)⟩
  have hinj : Set.InjOn (rowRankCount f S) (↑S : Set A) := by
    intro i hi j hj h
    by_contra hn
    rcases lt_or_gt_of_ne (fun h' => hn (f.injective h')) with hl | hl
    · exact (ne_of_lt (rowRankCount_strict f hi hl)) h.symm
    · exact (ne_of_lt (rowRankCount_strict f hj hl)) h
  apply Finset.eq_of_subset_of_card_le hs
  rw [Finset.card_image_of_injOn hinj,Nat.card_Icc]
  omega

private theorem sum_log_Icc_factorial (n : ℕ) :
    (∑ i ∈ Icc 1 n, Real.log (i:ℝ))=Real.log (n.factorial:ℝ) := by
  have hI : Icc 1 n=Ico 1 (n+1) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [← Real.log_prod (fun x hx => by
    have hx' := (Finset.mem_Icc.mp hx).1
    exact_mod_cast (show x≠0 by omega)),← Nat.cast_prod,hI,Finset.prod_Ico_id_eq_factorial]

theorem sum_log_rowRankCount (f : Ranking A n) (S : Finset A) :
    (∑ i ∈ S, Real.log (rowRankCount f S i:ℝ))=Real.log (S.card.factorial:ℝ) := by
  have hinj : Set.InjOn (rowRankCount f S) (↑S : Set A) := by
    intro i hi j hj h
    by_contra hn
    rcases lt_or_gt_of_ne (fun h' => hn (f.injective h')) with hl | hl
    · exact (ne_of_lt (rowRankCount_strict f hi hl)) h.symm
    · exact (ne_of_lt (rowRankCount_strict f hj hl)) h
  rw [← Finset.sum_image (f:=fun k : ℕ => Real.log (k:ℝ)) hinj,rowRankCount_image,
    sum_log_Icc_factorial]

private theorem swap_mem_iff {S : Finset A} {i j : A} (hi : i∈S) (hj : j∈S) (x : A) :
    Equiv.swap i j x∈S ↔ x∈S := by
  by_cases h : x=i
  · subst x
    simp [hi,hj]
  by_cases h' : x=j
  · subst x
    simp [hi,hj]
  · rw [Equiv.swap_apply_of_ne_of_ne h h']

theorem rowRankCount_swap (f : Ranking A n) {S : Finset A} {i j : A} (hi : i∈S) (hj : j∈S) :
    rowRankCount (swapRanks f i j) S i=rowRankCount f S j := by
  let e := Equiv.swap i j
  have he : (S.filter (fun x => swapRanks f i j i ≤ swapRanks f i j x)).map e.toEmbedding =
      S.filter (fun x => f j≤f x) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨hs,hr⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨(swap_mem_iff hi hj a).mpr hs,?_⟩
      simpa [e,swapRanks] using hr
    · intro hx
      obtain ⟨hs,hr⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_map.mpr ⟨e x,Finset.mem_filter.mpr ⟨(swap_mem_iff hi hj x).mpr hs,?_⟩,?_⟩
      · simpa [e,swapRanks] using hr
      · simp [e]
  exact (Finset.card_map e.toEmbedding).symm.trans (congrArg Finset.card he)

private def swapRankingEquiv (i j : A) : Ranking A n ≃ Ranking A n where
  toFun f := swapRanks f i j
  invFun f := swapRanks f i j
  left_inv f := by ext x; simp [swapRanks]
  right_inv f := by ext x; simp [swapRanks]

theorem sum_log_count_swap {S : Finset A} {i j : A} (hi : i∈S) (hj : j∈S) :
    (∑ f : Ranking A n, Real.log (rowRankCount f S i:ℝ))=
      ∑ f : Ranking A n, Real.log (rowRankCount f S j:ℝ) := by
  have h := (swapRankingEquiv (n:=n) i j).sum_comp (fun f => Real.log (rowRankCount f S i:ℝ))
  change (∑ f : Ranking A n, Real.log (rowRankCount (swapRanks f i j) S i:ℝ))=_ at h
  simpa only [rowRankCount_swap _ hi hj] using h.symm

/-- Averaging over all row orders gives the factorial-mean logarithm.
This is the ordering symmetry used in the permanent argument. -/
theorem average_log_rowRankCount {S : Finset A} {i : A} (hi : i∈S) :
    (∑ f : Ranking A n, Real.log (rowRankCount f S i:ℝ))=
      (Fintype.card (Ranking A n):ℝ)*logFactorialMean S.card := by
  let F (j : A) := ∑ f : Ranking A n, Real.log (rowRankCount f S j:ℝ)
  have h₁ : (S.card:ℝ)*F i = ∑ j∈S, F j := by
    calc
      _ = ∑ _∈S, F i := by simp [nsmul_eq_mul]
      _ = _ := Finset.sum_congr rfl fun j hj => sum_log_count_swap hi hj
  have h₂ : (∑ j∈S, F j)=(Fintype.card (Ranking A n):ℝ)*Real.log (S.card.factorial:ℝ) := by
    unfold F
    rw [Finset.sum_comm]
    simp only [sum_log_rowRankCount,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hM : (S.card:ℝ)≠0 := by exact_mod_cast (Finset.card_pos.mpr ⟨i,hi⟩).ne'
  change F i=_
  apply mul_left_cancel₀ hM
  rw [h₁,h₂]
  unfold logFactorialMean
  field_simp

#print axioms average_log_rowRankCount

end
end ComparableSorting
