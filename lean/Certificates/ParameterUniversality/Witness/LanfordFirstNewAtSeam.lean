import Witness.LanfordFiniteDepthSlopeCriterion

namespace FeigenbaumTangency
open Set Function
noncomputable section

/-- At a matched change of depth, the seam is the upper endpoint of the
next trial bracket. An earlier time lies either in the inherited part
of the old bracket, in the bulk, or above the next center in the new
bracket. These three exclusions suffice for the literal least new root. -/
theorem first_new_of_negative_scaled_seam
    {G : ℝ→ℝ→ℝ} {A : ℝ→ℝ} {r l split lo hi x y : ℝ} {n m : ℕ}
    (hr : 0< r) (hl : l< lo)
    (hAc : ContinuousOn A (Icc l hi)) (hAm : StrictMonoOn A (Icc l hi))
    (hx : x∈Icc lo hi) (hy : y∈Icc lo hi)
    (hSeam : A l=A hi*r)
    (hRoot : IsPeriodicPt (G (-A y*r^(n+1))) m (0:ℝ))
    (hOld : ∀ s∈Icc split hi, IsPeriodicPt (G (-A s*r^n)) m (0:ℝ) → s=x)
    (hGap : ∀ s∈Icc l split, ¬IsPeriodicPt (G (-A s*r^n)) m (0:ℝ))
    (hNext : ∀ s∈Icc lo hi, IsPeriodicPt (G (-A s*r^(n+1))) m (0:ℝ) → s=y) :
    IsLeast {t : ℝ | -A x*r^n< t ∧ ((G t)^[m]) 0=0} (-A y*r^(n+1)) := by
  let T := fun (n : ℕ) (s : ℝ) => -A s*r^n
  have hT (j : ℕ) : StrictAntiOn (T j) (Icc l hi) := by
    intro s hs t ht hst
    exact mul_lt_mul_of_pos_right (neg_lt_neg (hAm hs ht hst)) (pow_pos hr _)
  have hC (j : ℕ) : ContinuousOn (T j) (Icc l hi) := hAc.neg.mul_const _
  have hSub : Icc lo hi⊆Icc l hi := Icc_subset_Icc_left hl.le
  have hL : l∈Icc l hi := ⟨le_rfl,hl.le.trans (hx.1.trans hx.2)⟩
  have hH : hi∈Icc l hi := ⟨hL.2,le_rfl⟩
  have he : T n l=T (n+1) hi := by
    change -A l*r^n= -A hi*r^(n+1)
    rw [hSeam,pow_succ]
    ring
  have hOrd : T n x< T (n+1) y := by
    have hxl := hT n hL (hSub hx) (hl.trans_le hx.1)
    have hY := (hT (n+1)).antitoneOn (hSub hy) hH hy.2
    rw [he] at hxl
    exact hxl.trans_le hY
  refine ⟨⟨hOrd,hRoot⟩,?_⟩
  intro t ht
  change T n x< t ∧ IsPeriodicPt (G t) m (0:ℝ) at ht
  change T (n+1) y≤ t
  by_contra! hyT
  by_cases h : t≤ T n l
  · obtain ⟨s,hs,hst⟩ := intermediate_value_Icc' (hl.le.trans hx.1)
      ((hC n).mono (Icc_subset_Icc_right hx.2)) (show t∈Icc (T n x) (T n l) from ⟨ht.1.le,h⟩)
    have hPer : IsPeriodicPt (G (T n s)) m (0:ℝ) := hst.symm ▸ ht.2
    by_cases hs' : s≤ split
    · exact hGap s ⟨hs.1,hs'⟩ hPer
    · have heq := hOld s ⟨(lt_of_not_ge hs').le,hs.2.trans hx.2⟩ hPer
      rw [heq] at hst
      exact ht.1.ne hst
  · have h : T (n+1) hi< t := by rw [←he]; exact lt_of_not_ge h
    obtain ⟨s,hs,hst⟩ := intermediate_value_Icc' hy.2
      ((hC (n+1)).mono (Icc_subset_Icc_left (hl.le.trans hy.1)))
      (show t∈Icc (T (n+1) hi) (T (n+1) y) from ⟨h.le,hyT.le⟩)
    have hPer : IsPeriodicPt (G (T (n+1) s)) m (0:ℝ) := hst.symm ▸ ht.2
    have heq := hNext s ⟨hy.1.trans hs.1,hs.2⟩ hPer
    rw [heq] at hst
    exact hyT.ne hst.symm

#print axioms first_new_of_negative_scaled_seam

end
end FeigenbaumTangency
