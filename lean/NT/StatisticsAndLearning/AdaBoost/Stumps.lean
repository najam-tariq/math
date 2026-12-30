import NT.StatisticsAndLearning.AdaBoost.Statement

namespace Breiman

/-- For each fixed classifier add a binary feature to the input. A stump
that outputs the value of that feature realizes the classifier exactly. -/
def features (x : Input) (h : Learner) : Bool := predicts h x

theorem six_training_masks_distinct :
    ∀ (s t : Bool) (a b : Label), s ≠ t ∨ a ≠ b →
      ∃ x : Training, localMask a (selectedItem s x) ≠ localMask b (selectedItem t x) := by
  decide

theorem fixed_stumps_distinct : Function.Injective predicts := by
  intro a b h
  have htest : a.2.2 = b.2.2 := congrFun h .test
  have hm (x : Training) : localMask a.2.1 (selectedItem a.1 x) =
      localMask b.2.1 (selectedItem b.1 x) := by
    rw [← training_error_mask a x,← training_error_mask b x,h]
  have hs : a.1 = b.1 := by
    by_contra hn
    obtain ⟨x,hx⟩ := six_training_masks_distinct _ _ _ _ (Or.inl hn)
    exact hx (hm x)
  have hg : a.2.1 = b.2.1 := by
    by_contra hn
    obtain ⟨x,hx⟩ := six_training_masks_distinct _ _ _ _ (Or.inr hn)
    exact hx (hm x)
  exact Prod.ext hs (Prod.ext hg htest)

theorem both_labels : (∃ x : Training, trainTruth x = true) ∧ ∃ x : Training, trainTruth x = false := by
  exact ⟨⟨(0,0),by decide⟩,⟨(1,0),by decide⟩⟩

#print axioms fixed_stumps_distinct

end Breiman
