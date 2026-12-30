import NT.GroupTheory.CosetPartitions.QuotientSublevels

namespace HS.Fibres

/-- If the kernel retains the original p-power divisibility level
for a cell of minimal valuation, its quotient lies within the stated
small-valuation test. -/
theorem retained_level_quotient_threshold {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (H : Subgroup G) {p v : ℕ} [Fact p.Prime]
    (hv : padicValNat p (Nat.card H) = v) (hkeep : p^v ∣ Nat.card (H ⊓ K : Subgroup G)) :
    padicValNat p (Nat.card (G ⧸ K)) ≤ padicValNat p H.index := by
  have hvK : v ≤ padicValNat p (Nat.card K) :=
    (padicValNat_dvd_iff_le Nat.card_pos.ne').mp
      (hkeep.trans (Subgroup.card_dvd_of_le inf_le_right))
  have hQ : padicValNat p (Nat.card G) =
      padicValNat p (Nat.card (G ⧸ K)) + padicValNat p (Nat.card K) := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K,
      padicValNat.mul Nat.card_pos.ne' Nat.card_pos.ne']
  have hH : padicValNat p (Nat.card G) = padicValNat p H.index + v := by
    rw [← H.index_mul_card, padicValNat.mul H.index_ne_zero_of_finite Nat.card_pos.ne', hv]
  omega

#print axioms retained_level_quotient_threshold

open scoped BigOperators

/-- If only two coefficients survive a quotient reduction, their
actual head cosets agree. -/
theorem two_indicator_labels_equal {I Q : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime] (c : I → ZMod p) (X : I → Set Q) {i j : I}
    (hne : i ≠ j) (hi : c i ≠ 0) (hj : c j ≠ 0)
    (hz : ∀ k, k ≠ i → k ≠ j → c k = 0)
    (hrel : ∀ q, ∑ k, c k * (indicator (X k) q : ZMod p) = 0) : X i = X j := by
  classical
  have ht (q : Q) : c i * (indicator (X i) q : ZMod p) +
      c j * (indicator (X j) q : ZMod p) = 0 := by
    have eq : (∑ k ∈ ({i,j} : Finset I), c k * (indicator (X k) q : ZMod p)) =
        ∑ k : I, c k * (indicator (X k) q : ZMod p) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hn
      have hki : k ≠ i := fun he => hn (by simp [he])
      have hkj : k ≠ j := fun he => hn (by simp [he])
      rw [hz k hki hkj, zero_mul]
    rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton, hrel] at eq
    exact eq
  have he := ValuationKernel.two_supports hi hj (fun q => (indicator (X i) q : ZMod p))
    (fun q => (indicator (X j) q : ZMod p)) ht
  have hm (k : I) : {q | (indicator (X k) q : ZMod p) ≠ 0} = X k := by
    ext q
    by_cases h : q ∈ X k <;> simp [indicator,h]
  rwa [hm i, hm j] at he

/-- For the characteristic kernel, two original minimum-valuation
labels must have equal images, before any displacement is chosen. -/
theorem valuation_kernel_two_heads {G I : Type*} [Group G] [Finite G] [Fintype I] [DecidableEq I]
    {p v : ℕ} [Fact p.Prime] (H : I → Subgroup G) (a : I → G)
    (part : ∀ x : G, ∃! i, x ∈ cell (H i) (a i))
    (hv : ∀ i, v ≤ padicValNat p (Nat.card (H i))) (hG : p^(v+1) ∣ Nat.card G)
    {i j : I} (hne : i ≠ j) (hi : padicValNat p (Nat.card (H i)) = v)
    (hj : padicValNat p (Nat.card (H j)) = v)
    (hrest : ∀ k, k ≠ i → k ≠ j → v < padicValNat p (Nat.card (H k))) :
    let K := ValuationKernel.valuationKernel G p (v+1)
    let π := QuotientGroup.mk' K
    cell ((H i).map π) (π (a i)) = cell ((H j).map π) (π (a j)) := by
  dsimp only
  let K := ValuationKernel.valuationKernel G p (v+1)
  let π := QuotientGroup.mk' K
  let c k : ZMod p := ↑(Nat.card (H k ⊓ K : Subgroup G) / p^v)
  obtain ⟨hr, hs⟩ := valuation_kernel_relation H a part hv hG
  apply two_indicator_labels_equal c (fun k => cell ((H k).map π) (π (a k))) hne
    ((hs i).2 hi) ((hs j).2 hj) _ hr
  intro k hki hkj
  by_contra hn
  exact (ne_of_gt (hrest k hki hkj)) ((hs k).1 hn)

#print axioms valuation_kernel_two_heads

/-- In the prime-power-kernel case the two equal heads recover equal
original indices, because both fibres have order exactly p^v. -/
theorem valuation_kernel_two_indices {G I : Type*} [Group G] [Finite G] [Fintype I] [DecidableEq I]
    {p v : ℕ} [hp : Fact p.Prime] (H : I → Subgroup G) (a : I → G)
    (part : ∀ x : G, ∃! i, x ∈ cell (H i) (a i))
    (hv : ∀ i, v ≤ padicValNat p (Nat.card (H i))) (hG : p^(v+1) ∣ Nat.card G)
    {i j : I} (hne : i ≠ j) (hi : padicValNat p (Nat.card (H i)) = v)
    (hj : padicValNat p (Nat.card (H j)) = v)
    (hrest : ∀ k, k ≠ i → k ≠ j → v < padicValNat p (Nat.card (H k)))
    (hpow : ∃ m, Nat.card (ValuationKernel.valuationKernel G p (v+1)) = p^m) :
    (H i).index = (H j).index := by
  let K := ValuationKernel.valuationKernel G p (v+1)
  let π := QuotientGroup.mk' K
  obtain ⟨m, hm⟩ := hpow
  have ht := (ValuationKernel.valuation_kernel_minimal (p := p) (s := v+1) K).1 le_rfl
  have hc (k : I) (hk : padicValNat p (Nat.card (H k)) = v) :
      Nat.card (H k ⊓ K : Subgroup G) = p^v := by
    have hd : Nat.card (H k ⊓ K : Subgroup G) ∣ p^m :=
      (Subgroup.card_dvd_of_le (inf_le_right : H k ⊓ K ≤ K)).trans (dvd_of_eq hm)
    obtain ⟨b, _, he⟩ := (Nat.dvd_prime_pow hp.out).mp hd
    have hval := (ht (H k) v (Nat.le_succ _)).2
      ((padicValNat_dvd_iff_le Nat.card_pos.ne').2 hk.ge)
    have hno : ¬ p^(v+1) ∣ Nat.card (H k ⊓ K : Subgroup G) := by
      intro hd'
      have hge := (padicValNat_dvd_iff_le Nat.card_pos.ne').1 ((ht (H k) (v+1) le_rfl).1 hd')
      omega
    rw [padicValNat_dvd_iff_le Nat.card_pos.ne', he, padicValNat.prime_pow] at hval hno
    rw [he, show b = v by omega]
  have he : cell ((H i).map π) (π (a i)) = cell ((H j).map π) (π (a j)) :=
    valuation_kernel_two_heads H a part hv hG hne hi hj hrest
  have he' := congrArg Set.ncard he
  rw [cell_card, cell_card] at he'
  have hf (k : I) :
      Nat.card (H k) = Nat.card (H k ⊓ K : Subgroup G) * Nat.card ((H k).map π) := by
    simpa only [π, QuotientGroup.ker_mk'] using subgroup_order_eq_fibre_times_image π (H k)
  have hg : Nat.card (H i) = Nat.card (H j) := by
    rw [hf i, hf j, hc i hi, hc j hj, he']
  exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H j))
    (by rw [← hg, (H i).card_mul_index, hg, (H j).card_mul_index])

#print axioms valuation_kernel_two_indices

end HS.Fibres
