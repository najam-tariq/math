import Witness.LanfordLocalItinerary

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function
noncomputable section

/-- False denotes the right of the critical point. At every reduction
of an even index the negative normalization scale reverses sides. -/
def leftWord : ℕ→ℕ→Prop
  | 0,_ => False
  | n+1,j => j%2=0 ∧ ¬leftWord n (j/2)

def ReadsWord (F : ℝ→ℝ) (c : ℝ) (n : ℕ) :=
  ∀ j : ℕ, 0<j → j<2^(n+1) → ((F^[j]) c<c ↔ leftWord n j)

theorem leftWord_consistent {n j : ℕ} (hj : 0<j) (h : j<2^(n+1)) :
    leftWord n j ↔ leftWord (n+1) j := by
  induction n generalizing j with
  | zero =>
    have he : j=1 := by norm_num at h; omega
    simp [he,leftWord]
  | succ n ih =>
    change (j%2=0 ∧ ¬leftWord n (j/2)) ↔ (j%2=0 ∧ ¬leftWord (n+1) (j/2))
    apply and_congr_right
    intro he
    rw [pow_succ] at h
    exact not_congr (ih (by omega) (by omega))

private theorem positive_odd_input {F : ℝ→ℝ} (h : ItineraryStep F)
    {x : ℝ} (hx : |x|≤1) : 0<F (F 1*x) ∧ F (F 1*x)≤1 := by
  obtain ⟨L,M,hF,hW⟩ := h
  have hs : |F 1|≤1 := by rw [abs_of_neg hW.1.2]; linarith only [hW.1.1]
  have ht : |F 1*x|≤|F 1| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  have hu := ht.trans hs
  have hU : F 1*x∈lanfordOldInterval := abs_le.mp hu
  have hS : F 1∈lanfordOldInterval := abs_le.mp hs
  have hm : |F 1*x|∈Icc (0:ℝ) 1 := ⟨abs_nonneg _,hu⟩
  rw [hF.eq_abs hU]
  have hpos := hW.2
  rw [hF.eq_abs hS] at hpos
  exact ⟨hpos.trans_le (hF.decreasing hm ⟨abs_nonneg _,hs⟩ ht),
    (hF.decreasing (by norm_num) hm hm.1).trans_eq hF.tip⟩

private theorem even_input {F : ℝ→ℝ} (ha : F 1≠0) (j : ℕ) :
    (F^[2*j]) 0=F 1*((normalizedRealReturn F)^[j]) 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,add_comm,iterate_add_apply,ih,iterate_succ_apply' _ j]
    unfold normalizedRealReturn
    rw [mul_div_cancel₀ _ ha]
    rfl

theorem read_iterates {F : ℝ→ℝ} {n : ℕ}
    (h : ∀ i<n, ItineraryStep ((normalizedRealReturn^[i]) F))
    (htip : ((normalizedRealReturn^[n]) F) 0=1) :
    ∀ j : ℕ, j<2^(n+1) → |(F^[j]) 0|≤1 ∧
      (0<j → (F^[j]) 0≠0 ∧ ((F^[j]) 0<0 ↔ leftWord n j)) := by
  induction n generalizing F with
  | zero =>
    intro j hj
    change F 0=1 at htip
    norm_num at hj
    interval_cases j <;> simp [htip,leftWord]
  | succ n ih =>
    have hh : ItineraryStep F := h 0 (by omega)
    have hw : F 1∈Ioo (-1:ℝ) 0 := by
      obtain ⟨_,_,_,hw⟩ := hh
      exact hw.1
    have ih' := ih (F:=normalizedRealReturn F) (fun i hi => h (i+1) (by omega)) htip
    intro j hj
    rw [pow_succ] at hj
    let l := j/2
    have hl : l<2^(n+1) := by unfold l; omega
    obtain ⟨hb,hs⟩ := ih' l hl
    have he : j=2*l ∨ j=2*l+1 := by unfold l; omega
    rcases he with he|he
    · rw [he,even_input hw.2.ne]
      constructor
      · rw [abs_mul]
        apply (mul_le_of_le_one_right (abs_nonneg _) hb).trans
        rw [abs_of_neg hw.2]; linarith only [hw.1]
      intro hp
      obtain ⟨hne,hneg⟩ := hs (by omega)
      refine ⟨mul_ne_zero hw.2.ne hne,?_⟩
      rw [leftWord,show 2*l/2=l by omega,←hneg]
      rcases hne.lt_or_gt with hn|hn
      · exact iff_of_false (mul_pos_of_neg_of_neg hw.2 hn).not_gt (fun h => h.2 hn)
      · exact iff_of_true (mul_neg_of_neg_of_pos hw.2 hn) ⟨by omega,hn.not_gt⟩
    · rw [he,iterate_succ_apply',even_input hw.2.ne]
      obtain ⟨hpos,hle⟩ := positive_odd_input hh hb
      rw [abs_of_pos hpos]
      exact ⟨hle,fun _ => ⟨hpos.ne',iff_of_false hpos.not_gt
        (by rw [leftWord]; rintro ⟨hbad,_⟩; omega)⟩⟩

theorem critical_word_of_steps {G : ℝ→ℝ→ℝ} {t : ℝ} {n : ℕ} (hpos : 0<G t 0)
    (hs : ∀ i<n, ItineraryStep (finiteNormalizedTimeReturn G i t))
    (htip : finiteNormalizedTimeReturn G n t 0=1) :
    ReadsWord (G t) 0 n := by
  intro j hj hj'
  have h := ((read_iterates (F:=normalizeCriticalValue (G t)) hs htip j hj').2 hj).2
  rw [normalizeCriticalValue_iterate_eq hpos.ne',mul_zero,div_lt_iff₀ hpos,zero_mul] at h
  exact h

#print axioms leftWord_consistent
#print axioms read_iterates
#print axioms critical_word_of_steps
end
end FeigenbaumTangency.LanfordFlipBox
