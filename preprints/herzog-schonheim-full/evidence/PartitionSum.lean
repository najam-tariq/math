import Mathlib

namespace PartitionTest

/-- Summing any observable by the cells of an exact partition. -/
theorem partition_sum {G I E : Type*} [Fintype G] [Fintype I]
    [AddCommMonoid E] (cells : I → Finset G) (obs : G → E)
    (cover : ∀ x : G, ∃! i, x ∈ cells i) :
    (∑ i, ∑ x ∈ cells i, obs x) = ∑ x, obs x := by
  classical
  have h (i : I) : (∑ x ∈ cells i, obs x) =
      ∑ x : G, if x ∈ cells i then obs x else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨i, hi, uniq⟩ := cover x
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hji
    exact if_neg (fun hj => hji (uniq j hj))
  · simp

/-- A nonzero cell's operator norm cannot dominate its rivals in a zero sum. -/
theorem norm_le_rivals {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] (v : I → E) (i : I) (h : ∑ j, v j = 0) :
    ‖v i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖v j‖ := by
  have hs := Finset.sum_erase_add (s := Finset.univ) v (Finset.mem_univ i)
  rw [h] at hs
  have he : (∑ j ∈ Finset.univ.erase i, v j) = - v i := eq_neg_of_add_eq_zero_left hs
  simpa only [he, norm_neg] using (norm_sum_le (Finset.univ.erase i) v)

end PartitionTest
