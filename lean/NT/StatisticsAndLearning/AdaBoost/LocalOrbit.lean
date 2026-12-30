import NT.StatisticsAndLearning.AdaBoost.Factor

open Finset
open scoped BigOperators

namespace Breiman

abbrev Item := Fin 8
abbrev Label := Fin 3

def group (i : Item) : Option Label :=
  if i.val = 0 then some 0 else if i.val < 3 then some 1
  else if i.val < 7 then some 2 else none

def groupSize : Option Label → ℕ
  | none => 1
  | some j => if j = 0 then 1 else if j = 1 then 2 else 4

theorem groupSize_pos : ∀ j : Option Label, 0 < groupSize j := by decide

def phase (k : ℕ) : Label := ⟨k % 3, by omega⟩

theorem phase_next (k : ℕ) : phase (k+1) = phase k+1 := by
  apply Fin.ext
  change (k+1)%3 = (k%3+1)%3
  omega

theorem phase_distinct : ∀ j : Label, j ≠ j+1 ∧ j ≠ j+2 ∧ j+1 ≠ j+2 := by decide
theorem cycle_twice : ∀ j : Label, j+1+1=j+2 := by decide
theorem cycle_thrice : ∀ j : Label, j+1+2=j := by decide
theorem label_cases : ∀ j g : Label, g=j ∨ g=j+1 ∨ g=j+2 := by decide

private theorem a01 : (0 : Label)+1=1 := by decide
private theorem a12 : (1 : Label)+1=2 := by decide
private theorem a20 : (2 : Label)+1=0 := by decide
private theorem n01 : (0 : Label) ≠ 1 := by decide
private theorem n10 : (1 : Label) ≠ 0 := by decide
private theorem n02 : (0 : Label) ≠ 2 := by decide
private theorem n20 : (2 : Label) ≠ 0 := by decide
private theorem n12 : (1 : Label) ≠ 2 := by decide
private theorem n21 : (2 : Label) ≠ 1 := by decide

noncomputable def orderedMass (j : Label) (p u : ℝ) (g : Label) : ℝ :=
  if g=j then p else if g=j+1 then u else 1/2

theorem orderedMass_zero (j : Label) (p u : ℝ) : orderedMass j p u j = p := by simp [orderedMass]
theorem orderedMass_one (j : Label) (p u : ℝ) : orderedMass j p u (j+1) = u := by
  simp [orderedMass,(phase_distinct j).1.symm]
theorem orderedMass_two (j : Label) (p u : ℝ) : orderedMass j p u (j+2) = 1/2 := by
  simp [orderedMass,(phase_distinct j).2.1.symm,(phase_distinct j).2.2.symm]

theorem orderedMass_sum (j : Label) (p u : ℝ) :
    ∑ g : Label, orderedMass j p u g = p+u+1/2 := by
  fin_cases j <;> norm_num [Fin.sum_univ_succ,orderedMass,a01,a12,a20,n01,n10,n02,n20,n12,n21] <;> ring
  case «2» =>
    have he : (⟨2,by decide⟩ : Label) = 2 := by decide
    simp only [he,a20,n02,n20,n01,n10,n12,n21,if_true,if_false]
    ring

noncomputable def activeMass (k : ℕ) (g : Label) : ℝ :=
  orderedMass (phase k) (localError k) (middle k) g

noncomputable def windowMass (k : ℕ) : Option Label → ℝ
  | none => spectator k
  | some g => activeMass k g

noncomputable def localWeights (k : ℕ) (i : Item) : ℝ :=
  windowMass k (group i)/(groupSize (group i) : ℝ)

theorem active_pos (k : ℕ) (g : Label) : 0 < activeMass k g := by
  rcases label_cases (phase k) g with rfl | rfl | rfl
  · simpa only [activeMass,orderedMass_zero] using (error_bound k).1
  · simpa only [activeMass,orderedMass_one] using (error_bound k).1.trans (mass_order k).1
  · norm_num [activeMass,orderedMass_two]

theorem active_min (k : ℕ) (g : Label) : localError k ≤ activeMass k g := by
  rcases label_cases (phase k) g with rfl | rfl | rfl
  · simp [activeMass,orderedMass_zero]
  · simpa only [activeMass,orderedMass_one] using (mass_order k).1.le
  · simpa only [activeMass,orderedMass_two] using ((mass_order k).1.trans (mass_order k).2).le

theorem active_strict (k : ℕ) {g : Label} (h : g ≠ phase k) :
    localError k < activeMass k g := by
  rcases label_cases (phase k) g with he | rfl | rfl
  · exact (h he).elim
  · simpa only [activeMass,orderedMass_one] using (mass_order k).1
  · simpa only [activeMass,orderedMass_two] using (mass_order k).1.trans (mass_order k).2

theorem local_pos (k : ℕ) (i : Item) : 0 < localWeights k i := by
  unfold localWeights
  apply div_pos _ (Nat.cast_pos.mpr (groupSize_pos _))
  cases h : group i with
  | none => simpa [windowMass,h] using (spectator_range k).1
  | some g => simpa [windowMass,h] using active_pos k g

theorem weighted_groups (m : Option Label → ℝ) (j : Option Label) :
    ∑ i : Item, (if group i=j then m (group i)/(groupSize (group i) : ℝ) else 0) = m j := by
  cases j with
  | none => norm_num [Fin.sum_univ_succ,group,groupSize,n01,n10,n02,n20,n12,n21] <;> simp
  | some j => fin_cases j <;> norm_num [Fin.sum_univ_succ,group,groupSize,n01,n10,n02,n20,n12,n21] <;> simp <;> ring

theorem local_group_sum (k : ℕ) (j : Option Label) :
    ∑ i : Item, (if group i=j then localWeights k i else 0) = windowMass k j :=
  weighted_groups (windowMass k) j

theorem local_sum (k : ℕ) : ∑ i : Item, localWeights k i = 1 := by
  have he : (∑ i : Item, localWeights k i) = spectator k + ∑ g : Label, activeMass k g := by
    unfold localWeights
    norm_num [Fin.sum_univ_succ,group,groupSize,windowMass,n01,n10,n02,n20,n12,n21] <;> ring
  rw [he]
  simp only [activeMass,orderedMass_sum,middle]
  ring

theorem local_initial (i : Item) : localWeights 0 i = 1/8 := by
  have hm : middle 0 = 1/4 := by norm_num [middle]
  fin_cases i <;>
    norm_num [localWeights,group,groupSize,windowMass,activeMass,phase,orderedMass,hm,n01,n10,n02,n20,n12,n21, a01]

/-- AdaBoost's normalized update for a given error set and its current mass. -/
noncomputable def reweight (w : ι → ℝ) (mask : ι → Bool) (e : ℝ) (i : ι) : ℝ :=
  if mask i then w i/(2*e) else w i/(2*(1-e))

def localMask (g : Label) (i : Item) : Bool := decide (group i=some g)

theorem local_mask_error (k : ℕ) (g : Label) :
    ∑ i : Item, (if localMask g i then localWeights k i else 0) = activeMass k g := by
  simpa only [localMask, decide_eq_true_eq, windowMass] using local_group_sum k (some g)

theorem active_phase_update (k : ℕ) (g : Label) :
    activeMass (k+1) g =
      if g=phase k then activeMass k g / (2*localError k)
      else activeMass k g / scale k := by
  rcases label_cases (phase k) g with he | he | he
  · subst g
    have h : phase k = phase (k+1)+2 := by rw [phase_next,cycle_thrice]
    have hh : activeMass (k+1) (phase k) = 1/2 := by
      rw [h,activeMass,orderedMass_two]
    rw [hh,if_pos rfl,activeMass,orderedMass_zero]
    field_simp [(error_bound k).1.ne']
  · subst g
    have hL : activeMass (k+1) (phase k+1) = localError (k+1) := by
      rw [← phase_next,activeMass,orderedMass_zero]
    rw [hL,if_neg (phase_distinct _).1.symm,
      show activeMass k (phase k+1) = middle k from orderedMass_one ..]
    exact localError_step k
  · subst g
    have h : phase k+2 = phase (k+1)+1 := by rw [phase_next,cycle_twice]
    have hL : activeMass (k+1) (phase k+2) = middle (k+1) := by
      rw [h, activeMass,orderedMass_one]
    rw [hL,if_neg (phase_distinct _).2.1.symm,
      show activeMass k (phase k+2) = 1/2 from orderedMass_two ..]
    exact middle_step k

theorem local_update (k : ℕ) (i : Item) :
    reweight (localWeights k) (localMask (phase k)) (localError k) i = localWeights (k+1) i := by
  unfold reweight localWeights localMask
  cases h : group i with
  | none =>
    simp [windowMass,spectator_step]
    change spectator k/(groupSize none : ℝ)/scale k = spectator k/scale k/(groupSize none : ℝ)
    ring
  | some g =>
    simp only [Option.some.injEq,decide_eq_true_eq,windowMass]
    rw [active_phase_update]
    split <;> (try unfold scale) <;> ring

#print axioms local_update
#print axioms local_initial

end Breiman
