import NT.GroupTheory.CosetPartitions.DisplacementReduction

namespace HS.Fibres

open scoped BigOperators

variable {Q I : Type*} [Group Q] [Fintype I]

noncomputable def displacement (p : ℕ) (D : Subgroup Q) (a t x : Q) : ZMod p :=
  (indicator (cell D a) x : ZMod p) - (indicator (cell D a) (x*t) : ZMod p)

theorem displacement_support {p : ℕ} [Fact p.Prime]
    (D : Subgroup Q) (a t : Q) (ht : t ∉ D) :
    {x | displacement p D a t x ≠ 0} = cell D a ∪ {x | x*t ∈ cell D a} := by
  classical
  ext x
  have hdis : x ∈ cell D a → x*t ∉ cell D a := fun hx hy =>
    Set.disjoint_left.mp (moving_cell_disjoint D a t ht) hx hy
  change displacement p D a t x ≠ 0 ↔ x ∈ cell D a ∨ x*t ∈ cell D a
  by_cases hx : x ∈ cell D a
  · have hy : x*t ∉ cell D a := hdis hx
    simp [displacement, indicator, hx, hy]
  · by_cases hy : x*t ∈ cell D a <;> simp [displacement, indicator, hx, hy]

theorem cell_card (D : Subgroup Q) (a : Q) : (cell D a).ncard = Nat.card D := by
  change Nat.card (cell D a) = Nat.card D
  apply Nat.card_congr
  exact {
    toFun := fun x => ⟨a⁻¹*x.1, x.2⟩
    invFun := fun y => ⟨a*y.1, by change a⁻¹*(a*y.1) ∈ D; simp⟩
    left_inv := fun x => Subtype.ext (by simp)
    right_inv := fun y => Subtype.ext (by simp)
  }

theorem displacement_support_card {p : ℕ} [Fact p.Prime] [Finite Q]
    (D : Subgroup Q) (a t : Q) (ht : t ∉ D) :
    {x | displacement p D a t x ≠ 0}.ncard = 2 * Nat.card D := by
  rw [displacement_support D a t ht, Set.ncard_union_eq (moving_cell_disjoint D a t ht),
    two_mul, cell_card]
  have e : {x : Q // x*t ∈ cell D a} ≃ cell D a := {
    toFun := fun x => ⟨x.1*t, x.2⟩
    invFun := fun y => ⟨y.1*t⁻¹, by simp [mul_assoc]⟩
    left_inv := fun x => Subtype.ext (by simp [mul_assoc])
    right_inv := fun y => Subtype.ext (by simp [mul_assoc])
  }
  exact congrArg (Nat.card D + ·) ((Nat.card_congr e).trans (cell_card D a))

noncomputable def minimumMovers (B : I → Subgroup Q) (t : Q)
    (c : I → ℕ) (p w : ℕ) : Finset I := by
  classical
  exact (movers B t).filter fun i => padicValNat p (c i) = w

theorem mem_minimumMovers {B : I → Subgroup Q} {t : Q} {c : I → ℕ} {p w : ℕ} {i : I} :
    i ∈ minimumMovers B t c p w ↔ t ∉ B i ∧ padicValNat p (c i) = w := by
  classical
  simp [minimumMovers]

theorem normalized_movers_relation {p w C : ℕ} [Fact p.Prime]
    (B : I → Subgroup Q) (u : I → Q) (c : I → ℕ) (t : Q)
    (hcount : ∀ x, ∑ i, c i * indicator (cell (B i) (u i)) x = C)
    (hmin : ∀ i ∈ movers B t, w ≤ padicValNat p (c i)) (hc : ∀ i, c i ≠ 0) :
    ∀ x, ∑ i ∈ minimumMovers B t c p w,
      (↑(c i / p^w) : ZMod p) * displacement p (B i) (u i) t x = 0 := by
  classical
  intro x
  rw [← subtract_before_reducing B u c t hcount hmin hc x]
  unfold minimumMovers
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hnot
  have hlt : w < padicValNat p (c i) := by
    have hle := hmin i hi
    have hn : padicValNat p (c i) ≠ w := fun he => hnot (Finset.mem_filter.mpr ⟨hi,he⟩)
    omega
  have hd := (padicValNat_dvd_iff_le (hc i)).2 (hmin i hi)
  rw [(normalized_coefficient_vanishes (hc i) hd).2 hlt, zero_mul]

private theorem minimum_nonzero {p w : ℕ} [Fact p.Prime] {B : I → Subgroup Q}
    {c : I → ℕ} {t : Q} {i : I} (hi : i ∈ minimumMovers B t c p w) (hc : c i ≠ 0) :
    (↑(c i / p^w) : ZMod p) ≠ 0 := by
  have he := (mem_minimumMovers.mp hi).2
  have hd := (padicValNat_dvd_iff_le hc).2 he.ge
  rw [ne_eq, normalized_coefficient_vanishes hc hd, he]
  exact lt_irrefl _

/-- One minimum-valuation mover contradicts the exact counts. -/
theorem no_single_minimum_mover {p w C : ℕ} [Fact p.Prime]
    (B : I → Subgroup Q) (u : I → Q) (c : I → ℕ) (t : Q)
    (hcount : ∀ x, ∑ i, c i * indicator (cell (B i) (u i)) x = C)
    (hmin : ∀ i ∈ movers B t, w ≤ padicValNat p (c i)) (hc : ∀ i, c i ≠ 0)
    (i : I) : minimumMovers B t c p w ≠ {i} := by
  classical
  intro hs
  have hi : i ∈ minimumMovers B t c p w := by rw [hs]; exact Finset.mem_singleton_self i
  have h := normalized_movers_relation B u c t hcount hmin hc (u i)
  rw [hs, Finset.sum_singleton] at h
  have hn := (mul_eq_zero.mp h).resolve_left (minimum_nonzero hi (hc i))
  have hx : u i ∈ {x | displacement p (B i) (u i) t x ≠ 0} := by
    rw [displacement_support _ _ _ (mem_minimumMovers.mp hi).1]
    exact Or.inl (by simp [cell])
  exact hx hn

/-- Exactly two minimum movers in a finite quotient have the same
image size. The support counts use the two actual disjoint translates
of each head, even at the prime two. -/
theorem two_minimum_movers_equal_image_order {p w C : ℕ} [Fact p.Prime] [Finite Q] [DecidableEq I]
    (B : I → Subgroup Q) (u : I → Q) (c : I → ℕ) (t : Q)
    (hcount : ∀ x, ∑ i, c i * indicator (cell (B i) (u i)) x = C)
    (hmin : ∀ i ∈ movers B t, w ≤ padicValNat p (c i)) (hc : ∀ i, c i ≠ 0)
    (i j : I) (hne : i ≠ j) (hs : minimumMovers B t c p w = {i,j}) :
    Nat.card (B i) = Nat.card (B j) := by
  classical
  have hi : i ∈ minimumMovers B t c p w := by simp [hs]
  have hj : j ∈ minimumMovers B t c p w := by simp [hs]
  have htwo (x : Q) :
      (↑(c i / p^w) : ZMod p) * displacement p (B i) (u i) t x +
      (↑(c j / p^w) : ZMod p) * displacement p (B j) (u j) t x = 0 := by
    have h := normalized_movers_relation B u c t hcount hmin hc x
    rwa [hs, Finset.sum_insert (by simp [hne]), Finset.sum_singleton] at h
  have he := ValuationKernel.two_supports (minimum_nonzero hi (hc i)) (minimum_nonzero hj (hc j))
    (displacement p (B i) (u i) t) (displacement p (B j) (u j) t) htwo
  have hcard := congrArg Set.ncard he
  rw [displacement_support_card _ _ _ (mem_minimumMovers.mp hi).1,
    displacement_support_card _ _ _ (mem_minimumMovers.mp hj).1] at hcard
  omega

#print axioms displacement_support_card
#print axioms no_single_minimum_mover
#print axioms two_minimum_movers_equal_image_order

end HS.Fibres
