import NT.StatisticsAndLearning.AdaBoost.AdaBoost

open Finset
open scoped BigOperators

namespace Breiman

noncomputable def limitMass (s : Label) : Option Label → ℝ
  | none => 0
  | some j => orderedMass s pStar (1/2-pStar) j

noncomputable def limitLocal (s : Label) (i : Item) : ℝ :=
  limitMass s (group i)/(groupSize (group i) : ℝ)

noncomputable def limitState (a b : Label) (x : Training) : ℝ :=
  limitLocal a x.1 * limitLocal b x.2

theorem limitLocal_sum (s : Label) : ∑ i : Item, limitLocal s i = 1 := by
  calc
    _ = ∑ i : Item, ∑ j : Option Label, if group i=j then limitLocal s i else 0 := by
      apply sum_congr rfl
      intro i _
      rw [Finset.sum_ite_eq]
      simp
    _ = ∑ j : Option Label, ∑ i : Item, if group i=j then limitLocal s i else 0 :=
      Finset.sum_comm
    _ = ∑ j : Option Label, limitMass s j := by
      exact sum_congr rfl (fun j _ => weighted_groups (limitMass s) j)
    _ = _ := by
      rw [Fintype.sum_option]
      simp only [limitMass,zero_add,orderedMass_sum]
      ring

theorem limitMaskError (a b : Label) (side : Bool) (g : Label) :
    maskError (limitState a b) side g = orderedMass (if side then b else a) pStar (1/2-pStar) g := by
  unfold maskError
  rw [Fintype.sum_prod_type]
  cases side
  · simp only [selectedItem,Bool.false_eq_true,if_false]
    have hh (i : Item) : (∑ j : Item, if localMask g i then limitState a b (i,j) else 0) =
        if localMask g i then limitLocal a i else 0 := by
      cases localMask g i <;> simp [limitState,← Finset.mul_sum,limitLocal_sum]
    simp_rw [hh]
    simp only [localMask,decide_eq_true_eq]
    exact weighted_groups (limitMass a) (some g)
  · simp only [selectedItem,if_true]
    rw [Finset.sum_comm]
    have hh (i : Item) : (∑ j : Item, if localMask g i then limitState a b (j,i) else 0) =
        if localMask g i then limitLocal b i else 0 := by
      cases localMask g i <;> simp [limitState,← Finset.sum_mul,limitLocal_sum]
    simp_rw [hh]
    simp only [localMask,decide_eq_true_eq]
    exact weighted_groups (limitMass b) (some g)

theorem limitGroup_strict (s : Label) {g : Label} (hg : g≠s) :
    pStar < orderedMass s pStar (1/2-pStar) g := by
  rcases label_cases s g with e | rfl | rfl
  · exact (hg e).elim
  · rw [orderedMass_one]
    linarith [pStar_range.2]
  · rw [orderedMass_two]
    linarith [pStar_range.2]

theorem limitMinimum (a b : Label) (side : Bool) :
    minimumError (limitState a b) side = pStar := by
  let s := if side then b else a
  have hh := minimum_le (limitState a b) side s
  rw [limitMaskError,show (if side then b else a) = s from rfl,orderedMass_zero] at hh
  obtain ⟨g,hg⟩ := minimum_attained (limitState a b) side
  rw [limitMaskError,show (if side then b else a) = s from rfl] at hg
  refine le_antisymm hh ?_
  by_cases he : g=s
  · rw [he,orderedMass_zero] at hg
    exact hg.le
  · rw [← hg]
    exact (limitGroup_strict s he).le

theorem limitSpectator_zero (a b : Label) : marginalSpectator (limitState a b) false = 0 := by
  simp [marginalSpectator,marginal,limitState,limitLocal,group,limitMass]

theorem boundary_side (a b : Label) : bestSide (limitState a b) = false := by
  classical
  simp [bestSide,limitMinimum,limitSpectator_zero,tag]

theorem boundary_label (a b : Label) : bestLabel (limitState a b) false = a := by
  by_contra he
  have h := bestLabel_error (limitState a b) false
  rw [limitMaskError,limitMinimum] at h
  exact (limitGroup_strict a he).ne' h

theorem boundary_update (a : Label) (i : Item) :
    reweight (limitLocal a) (localMask a) pStar i = limitLocal (a+1) i := by
  have hp : 0 < pStar := by linarith [pStar_range.1]
  let D : ℝ := 2*(1-pStar)
  have hD : 0 < D := by dsimp [D]; linarith [pStar_range.2]
  have hpD : pStar*D = 1/2-pStar := pStar_fixed
  have hD₁ : (1/2-pStar)*D = 1/2 := by
    have ht : (1/2:ℝ)*D = 1-pStar := by dsimp [D]; ring
    rw [sub_mul,ht,hpD]
    ring
  have hmass (g : Label) : limitMass (a+1) (some g) =
      if g=a then limitMass a (some g)/(2*pStar) else limitMass a (some g)/D := by
    rcases label_cases a g with he | rfl | rfl
    · subst g
      have he : orderedMass (a+1) pStar (1/2-pStar) a = 1/2 := by
        simpa only [cycle_thrice] using orderedMass_two (a+1) pStar (1/2-pStar)
      simp only [limitMass,show a=a from rfl,if_true,orderedMass_zero,he]
      field_simp [hp.ne']
    · simp only [limitMass,orderedMass_zero,orderedMass_one,(phase_distinct a).1.symm,if_false]
      exact (eq_div_iff hD.ne').mpr hpD
    · have he : orderedMass (a+1) pStar (1/2-pStar) (a+2) = 1/2-pStar := by
        simpa only [cycle_twice] using orderedMass_one (a+1) pStar (1/2-pStar)
      simp only [limitMass,he,orderedMass_two,(phase_distinct a).2.1.symm,if_false]
      exact (eq_div_iff hD.ne').mpr hD₁
  unfold reweight limitLocal localMask
  cases h : group i with
  | none => simp [limitMass]
  | some g =>
    simp only [Option.some.injEq,decide_eq_true_eq,hmass]
    split <;> (try dsimp only [D]) <;> ring

theorem boundary_step (a b : Label) : step (limitState a b) = limitState (a+1) b := by
  classical
  funext x
  have he : weightedError (limitState a b) (chooseLearner (limitState a b)) = pStar := by
    rw [weightedError_eq]
    change maskError _ (bestSide _) (bestLabel _ _) = _
    rw [bestLabel_error,limitMinimum]
  unfold step
  rw [he]
  simp only [training_error_mask,chooseLearner,boundary_side,boundary_label,selectedItem,
    Bool.false_eq_true,if_false]
  unfold limitState
  rw [← boundary_update a x.1]
  unfold reweight
  split <;> ring

/-- In a stationary probability table on the nine boundary phases, the
row cycle makes the diagonal phase mass equal to one third. -/
theorem invariant_phase_table {p : Label → Label → ℝ}
    (h : ∀ a b, p (a+1) b = p a b) (hn : ∑ a : Label, ∑ b : Label, p a b = 1) :
    ∑ a : Label, p a a = 1/3 := by
  have hall (a b : Label) : p a b = p b b := by
    rcases label_cases b a with rfl | rfl | rfl
    · rfl
    · exact h b b
    · simpa only [cycle_twice] using (h (b+1) b).trans (h b b)
  rw [Finset.sum_comm] at hn
  have hs (b : Label) : ∑ a : Label, p a b = 3*p b b := by simp [hall,nsmul_eq_mul]
  simp only [hs,← Finset.mul_sum] at hn
  linarith

#print axioms boundary_step
#print axioms invariant_phase_table

end Breiman
