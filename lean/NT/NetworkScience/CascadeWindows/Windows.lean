import NT.NetworkScience.CascadeWindows.Exact

open Set

namespace Watts

theorem above_one_iff {f : ℝ → ℝ} (hf : Continuous f)
    {s : Set ℝ} (hs : s.OrdConnected) (hn : ∀ t ∈ s, f t ≠ 1)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : 1 < f x ↔ 1 < f y := by
  have forward {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (h : 1 < f a) : 1 < f b := by
    by_contra! hn'
    have hbelow : f b < 1 := lt_of_le_of_ne hn' (hn b hb)
    have hne : a ≠ b := fun he => (not_lt_of_gt hbelow) (he ▸ h)
    rcases lt_or_gt_of_ne hne with hab | hba
    · obtain ⟨t,ht,hroot⟩ := root_between hf hab (Or.inr ⟨hbelow,h⟩)
      exact hn t (hs.out ha hb (Ioo_subset_Icc_self ht)) hroot
    · obtain ⟨t,ht,hroot⟩ := root_between hf hba (Or.inl ⟨hbelow,h⟩)
      exact hn t (hs.out hb ha (Ioo_subset_Icc_self ht)) hroot
  exact ⟨forward hx hy,forward hy hx⟩

theorem two_windows :
    ∃ x : Fin 4 → ℝ, StrictMono x ∧ (∀ i, 0 < x i) ∧
      (∀ t, 0 < t → (eq5LHS witnessLaw t=t ↔ ∃ i, t=x i)) ∧
      (∀ i, deriv (response witnessLaw) (x i) ≠ 0) ∧
      ∀ t, 0 < t → (1 < response witnessLaw t ↔
        t ∈ Set.Ioo (x 0) (x 1) ∪ Set.Ioo (x 2) (x 3)) := by
  obtain ⟨x,hm,hpos,hr,hd,h₀,h₁,h₂,h₃⟩ := exactly_four_simple
  refine ⟨x,hm,hpos,fun t ht => (eq5_transition_iff _ ht).trans (hr t ht),hd,?_⟩
  intro t ht
  let f := response witnessLaw
  have hf : Continuous f := response_continuous _
  have h01 : x 0 < x 1 := hm (by decide)
  have h12 : x 1 < x 2 := hm (by decide)
  have h23 : x 2 < x 3 := hm (by decide)
  have hno {y : ℝ} (hy : 0 < y) (hn : ∀ i, y ≠ x i) : f y ≠ 1 :=
    fun he => let ⟨i,hi⟩ := (hr y hy).mp he; hn i hi
  have hg₀ : ∀ y ∈ Set.Ioo 0 (x 0), f y ≠ 1 := by
    intro y hy
    exact hno hy.1 (fun i => ne_of_lt (hy.2.trans_le (hm.monotone (Fin.zero_le i))))
  have hgap (j : Fin 3) : ∀ y ∈ Set.Ioo (x j.castSucc) (x j.succ), f y ≠ 1 := by
    intro y hy
    apply hno ((hpos j.castSucc).trans hy.1)
    intro i
    have hs : i ≤ j.castSucc ∨ j.succ ≤ i := by
      change i.val ≤ j.val ∨ j.val+1 ≤ i.val
      omega
    rcases hs with h | h
    · exact ne_of_gt ((hm.monotone h).trans_lt hy.1)
    · exact ne_of_lt (hy.2.trans_le (hm.monotone h))
  have hg₁ : ∀ y ∈ Set.Ioo (x 0) (x 1), f y ≠ 1 := hgap 0
  have hg₂ : ∀ y ∈ Set.Ioo (x 1) (x 2), f y ≠ 1 := hgap 1
  have hg₃ : ∀ y ∈ Set.Ioo (x 2) (x 3), f y ≠ 1 := hgap 2
  have hg₄ : ∀ y ∈ Set.Ioi (x 3), f y ≠ 1 := by
    intro y hy
    apply hno ((hpos 3).trans hy)
    intro i
    have h : i ≤ (3 : Fin 4) := by change i.val ≤ 3; have := i.isLt; omega
    exact ne_of_gt ((hm.monotone h).trans_lt hy)
  constructor
  · intro ht'
    have hn (i : Fin 4) : t ≠ x i :=
      fun he => (ne_of_gt ht') ((hr t ht).mpr ⟨i,he⟩)
    by_cases ha : t < x 0
    · have he := above_one_iff hf ordConnected_Ioo hg₀ (x := t) (y := 1/2)
        ⟨ht,ha⟩ ⟨by norm_num,h₀.1⟩
      exact (not_lt_of_gt witness_at_half (he.mp ht')).elim
    · have ha' : x 0 < t := lt_of_le_of_ne (not_lt.mp ha) (Ne.symm (hn 0))
      by_cases hb : t < x 1
      · exact Or.inl ⟨ha',hb⟩
      · have hb' : x 1 < t := lt_of_le_of_ne (not_lt.mp hb) (Ne.symm (hn 1))
        by_cases hc : t < x 2
        · have he := above_one_iff hf ordConnected_Ioo hg₂ (x := t) (y := 20)
            ⟨hb',hc⟩ ⟨h₁.2,h₂.1⟩
          exact (not_lt_of_gt witness_at_twenty (he.mp ht')).elim
        · have hc' : x 2 < t := lt_of_le_of_ne (not_lt.mp hc) (Ne.symm (hn 2))
          by_cases hd' : t < x 3
          · exact Or.inr ⟨hc',hd'⟩
          · have hh : x 3 < t := lt_of_le_of_ne (not_lt.mp hd') (Ne.symm (hn 3))
            have he := above_one_iff hf ordConnected_Ioi hg₄ (x := t) (y := 4000) hh h₃.2
            exact (not_lt_of_gt witness_at_four_thousand (he.mp ht')).elim
  · rintro (hh | hh)
    · exact (above_one_iff hf ordConnected_Ioo hg₁ (y := 2) hh ⟨h₀.2,h₁.1⟩).mpr witness_at_two
    · exact (above_one_iff hf ordConnected_Ioo hg₃ (y := 200) hh ⟨h₂.2,h₃.1⟩).mpr
        witness_at_two_hundred

#print axioms two_windows

end Watts
