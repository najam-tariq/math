import NT.NetworkScience.DeletionOrdering.MatchingModel

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section

namespace Match
namespace History

variable {A I : Type*} [Fintype A] [DecidableEq I]
  {color : A→I} {M : I→I→ℕ} (H : History color M)

lemma swap_color {a b : A} (h : color a=color b) :
    ∀ x, color (Equiv.swap a b x)=color x := by
  intro x
  by_cases he : x=a
  · subst x
    rw [Equiv.swap_apply_left,h]
  · by_cases hf : x=b
    · subst x
      rw [Equiv.swap_apply_right,h]
    · rw [Equiv.swap_apply_of_ne_of_ne he hf]

lemma swap_fixes_locked {a b : A} (ha : a∉H.locked) (hb : b∉H.locked) :
    ∀ x∈H.locked, Equiv.swap a b x=x := by
  intro x hx
  apply Equiv.swap_apply_of_ne_of_ne
  · rintro rfl
    exact ha hx
  · rintro rfl
    exact hb hx

def classCompletions (a : A) (j : I) : Finset H.Completion :=
  Finset.univ.filter (fun p => color (H.perm p a)=j)

def pairCompletions (a b : A) : Finset H.Completion :=
  Finset.univ.filter (fun p => H.perm p a=b)

lemma classCompletions_card_eq {a b : A} (ha : a∉H.locked) (hb : b∉H.locked)
    (h : color a=color b) (j : I) :
    (H.classCompletions a j).card=(H.classCompletions b j).card := by
  unfold classCompletions
  apply count_equiv (H.relabelEquiv (Equiv.swap a b) (swap_color h) (H.swap_fixes_locked ha hb))
  intro p
  simp [swap_color h]

lemma card_filter_as_sum {X : Type*} (s : Finset X) (p : X→Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x∈s, if p x then (1:ℕ) else 0 := by
  exact Finset.natCast_card_filter p s

/-- The exact conditional type law after revealing any number of
pairs, for the uniform ensemble of all matchings with the empirical
table M. All history locks contain complete pairs. -/
theorem conditional_class_count {a : A} {i : I} (ha : a∈H.freeType i) (j : I) :
    (H.classCompletions a j).card * (H.freeType i).card =
      Fintype.card H.Completion * H.freeCount i j := by
  have hₐ := Finset.mem_filter.mp ha |>.2
  have hout (b : A) (hb : b∈H.freeType i) :
      (H.classCompletions b j).card=(H.classCompletions a j).card := by
    have hᵦ := Finset.mem_filter.mp hb |>.2
    exact H.classCompletions_card_eq hᵦ.1 hₐ.1 (hᵦ.2.trans hₐ.2.symm) j
  calc
    _ = ∑ b∈H.freeType i, (H.classCompletions b j).card := by
      rw [Finset.sum_const_nat hout,mul_comm]
    _ = ∑ p : H.Completion, (H.freeIncidence p i j).card := by
      simp only [classCompletions,freeIncidence,card_filter_as_sum]
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_const_nat (fun p _ => H.freeIncidence_card p i j),Finset.card_univ]

theorem conditional_class_probability {a : A} {i : I} (ha : a∈H.freeType i) (j : I) :
    ((H.classCompletions a j).card:ℝ)/Fintype.card H.Completion =
      (H.freeCount i j:ℝ)/(H.freeType i).card := by
  have hf : 0<((H.freeType i).card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a,ha⟩)
  have hc : 0<(Fintype.card H.Completion:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_eq_div_iff hc.ne' hf.ne').2
  rw [mul_comm (H.freeCount i j:ℝ)]
  exact_mod_cast H.conditional_class_count ha j

/-- Partners must be unused and cannot be the originating stub. -/
def candidates (a : A) (j : I) : Finset A := (H.freeType j).erase a

lemma perm_mem_candidates (p : H.Completion) {a : A} (ha : a∉H.locked) {j : I} :
    H.perm p a∈H.candidates a j ↔ color (H.perm p a)=j := by
  simp [candidates,freeType,H.partner_unlocked p ha,(H.valid p).noFixed a]

lemma pairCompletions_card_eq {a b c : A} {j : I}
    (hb : b∈H.candidates a j) (hc : c∈H.candidates a j) :
    (H.pairCompletions a b).card=(H.pairCompletions a c).card := by
  have hb₀ := Finset.mem_erase.mp hb
  have hc₀ := Finset.mem_erase.mp hc
  have hb₁ := Finset.mem_filter.mp hb₀.2 |>.2
  have hc₁ := Finset.mem_filter.mp hc₀.2 |>.2
  unfold pairCompletions
  apply count_equiv
    (H.relabelEquiv (Equiv.swap b c) (swap_color (hb₁.2.trans hc₁.2.symm))
      (H.swap_fixes_locked hb₁.1 hc₁.1))
  intro p
  have hfix : Equiv.swap b c a=a := Equiv.swap_apply_of_ne_of_ne hb₀.1.symm hc₀.1.symm
  simp only [relabelEquiv_perm,relabel_apply,Equiv.symm_swap,hfix]
  constructor
  · intro h
    rw [h,Equiv.swap_apply_left]
  · intro h
    exact (Equiv.swap b c).injective (h.trans (Equiv.swap_apply_left b c).symm)

/-- Completions with a prescribed partner type partition exactly into
the allowed individual partners of that type. -/
theorem classCompletions_eq_sum {a : A} (ha : a∉H.locked) (j : I) :
    (H.classCompletions a j).card = ∑ b∈H.candidates a j, (H.pairCompletions a b).card := by
  unfold classCompletions pairCompletions
  have hh := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset H.Completion) (H.candidates a j) (fun p => H.perm p a)
  simpa only [H.perm_mem_candidates _ ha] using hh.symm

theorem uniform_candidate_count {a b : A} (ha : a∉H.locked) {j : I}
    (hb : b∈H.candidates a j) :
    (H.pairCompletions a b).card * (H.candidates a j).card =
      (H.classCompletions a j).card := by
  rw [H.classCompletions_eq_sum ha j,
    Finset.sum_const_nat (fun c hc => H.pairCompletions_card_eq hc hb),mul_comm]

/-- Given the partner type, the specific partner is exactly uniform
over the unlocked stubs of that type, excluding the origin itself. -/
theorem uniform_candidate_probability {a b : A} (ha : a∉H.locked) {j : I}
    (hb : b∈H.candidates a j) (hn : (H.classCompletions a j).Nonempty) :
    ((H.pairCompletions a b).card:ℝ)/(H.classCompletions a j).card =
      (1:ℝ)/(H.candidates a j).card := by
  have hc : 0<((H.classCompletions a j).card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hn)
  have hb' : 0<((H.candidates a j).card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨b,hb⟩)
  apply (div_eq_div_iff hc.ne' hb'.ne').2
  rw [one_mul]
  exact_mod_cast H.uniform_candidate_count ha hb

#print axioms conditional_class_probability
#print axioms uniform_candidate_probability

end History
end Match

end
end Newman
