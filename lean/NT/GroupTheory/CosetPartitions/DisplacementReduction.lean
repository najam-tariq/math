import NT.GroupTheory.CosetPartitions.ExactFibres
import NT.GroupTheory.CosetPartitions.ValuationKernel

namespace HS.Fibres

open scoped BigOperators

variable {G Q I : Type*} [Group G] [Group Q] [Fintype I]

omit [Fintype I] in
private theorem factor_sum {s : Finset I} {b : ℕ} {c : I → ℕ}
    (d : I → ℕ) (hd : ∀ i ∈ s, b ∣ c i) :
    b * (∑ i ∈ s, (c i / b) * d i) = ∑ i ∈ s, c i * d i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mul_assoc, mul_comm b, Nat.div_mul_cancel (hd i hi)]

theorem normalized_coefficient_vanishes {p v c : ℕ} [Fact p.Prime]
    (hc : c ≠ 0) (hd : p^v ∣ c) :
    (↑(c / p^v) : ZMod p) = 0 ↔ v < padicValNat p c := by
  have hq : c / p^v ≠ 0 := by
    intro he
    have hmul := Nat.div_mul_cancel hd
    rw [he, zero_mul] at hmul
    exact hc hmul.symm
  rw [ZMod.natCast_eq_zero_iff, dvd_iff_padicValNat_ne_zero hq,
    padicValNat.div_pow hd]
  omega

private theorem normalize_exact_sum {p v C : ℕ} [hp : Fact p.Prime] {c d : I → ℕ}
    (he : ∑ i, c i * d i = C) (hc : ∀ i, p^v ∣ c i) (hC : p^(v+1) ∣ C) :
    ∑ i, (↑(c i / p^v) : ZMod p) * (d i : ZMod p) = 0 := by
  have hdC := (pow_dvd_pow p (Nat.le_succ v)).trans hC
  have hh : ∑ i, (c i / p^v) * d i = C / p^v := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _)
    rw [factor_sum d (fun i _ => hc i), he, mul_comm (p^v), Nat.div_mul_cancel hdC]
  have hzero : (↑(C / p^v) : ZMod p) = 0 := by
    have hab := Nat.div_mul_cancel hdC
    rw [ZMod.natCast_eq_zero_iff]
    obtain ⟨u, hu⟩ := hC
    have hdiv : C / p^v = p * u := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _)
      rw [mul_comm (p^v) (C / p^v), hab, hu, pow_succ, mul_assoc]
    rw [hdiv]
    exact dvd_mul_right _ _
  simpa only [Nat.cast_sum, Nat.cast_mul, hzero] using
    congrArg (fun z : ℕ => (z : ZMod p)) hh

instance valuation_kernel_normal (G : Type*) [Group G] (p s : ℕ) :
    (ValuationKernel.valuationKernel G p s).Normal := by
  letI := ValuationKernel.valuationKernel_characteristic (G := G) (p := p) (s := s)
  infer_instance

/-- For (K=J_{v+1}(p)) the original lowest-valuation labels and
only those labels survive the exact quotient fibre identity. -/
theorem valuation_kernel_relation [Finite G] {p v : ℕ} [Fact p.Prime]
    (H : I → Subgroup G) (a : I → G)
    (part : ∀ x : G, ∃! i, x ∈ cell (H i) (a i))
    (hv : ∀ i, v ≤ padicValNat p (Nat.card (H i))) (hG : p^(v+1) ∣ Nat.card G) :
    let K := ValuationKernel.valuationKernel G p (v+1)
    let π := QuotientGroup.mk' K
    let c := fun i => Nat.card (H i ⊓ K : Subgroup G)
    (∀ q : G ⧸ K,
      ∑ i, (↑(c i / p^v) : ZMod p) *
        (indicator (cell ((H i).map π) (π (a i))) q : ZMod p) = 0) ∧
    (∀ i, (↑(c i / p^v) : ZMod p) ≠ 0 ↔ padicValNat p (Nat.card (H i)) = v) := by
  dsimp only
  let K := ValuationKernel.valuationKernel G p (v+1)
  have trunc := (ValuationKernel.valuation_kernel_minimal (p := p) (s := v+1) K).1 le_rfl
  have hd (i : I) : p^v ∣ Nat.card (H i ⊓ K : Subgroup G) :=
    (trunc _ _ (Nat.le_succ v)).2 ((padicValNat_dvd_iff_le Nat.card_pos.ne').2 (hv i))
  have hk : p^(v+1) ∣ Nat.card K := by
    simpa only [top_inf_eq, Subgroup.card_top] using (trunc ⊤ _ le_rfl).2
      (by simpa only [Subgroup.card_top] using hG)
  refine ⟨fun q => normalize_exact_sum (quotient_exact_count K H a part q) hd hk, ?_⟩
  intro i
  rw [ne_eq, normalized_coefficient_vanishes Nat.card_pos.ne' (hd i)]
  have hs := trunc (H i) (v+1) le_rfl
  rw [padicValNat_dvd_iff_le Nat.card_pos.ne', padicValNat_dvd_iff_le Nat.card_pos.ne'] at hs
  have hvi := hv i
  omega

section Move

variable (B : I → Subgroup Q) (u : I → Q)

noncomputable def movers (t : Q) : Finset I := by
  classical
  exact Finset.univ.filter fun i => t ∉ B i

@[simp] theorem mem_movers (t : Q) (i : I) : i ∈ movers B t ↔ t ∉ B i := by
  classical
  simp [movers]

theorem fixed_cell (D : Subgroup Q) (a x t : Q) (ht : t ∈ D) :
    indicator (cell D a) (x*t) = indicator (cell D a) x := by
  classical
  have he : x*t ∈ cell D a ↔ x ∈ cell D a := by
    change a⁻¹ * (x*t) ∈ D ↔ a⁻¹*x ∈ D
    rw [← mul_assoc, D.mul_mem_cancel_right ht]
  simp only [indicator, he]

theorem moving_cell_disjoint (D : Subgroup Q) (a t : Q) (ht : t ∉ D) :
    Disjoint (cell D a) {x | x*t ∈ cell D a} := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply ht
  change a⁻¹*x ∈ D at hx
  change a⁻¹*(x*t) ∈ D at hy
  rw [← mul_assoc] at hy
  exact (D.mul_mem_cancel_left hx).1 hy

/-- Subtract the exact counts first. Every fixed label cancels before
the minimum valuation (w) is used to normalize the moving terms. -/
theorem subtract_before_reducing {p w C : ℕ} [hp : Fact p.Prime]
    (c : I → ℕ) (t : Q)
    (hcount : ∀ x, ∑ i, c i * indicator (cell (B i) (u i)) x = C)
    (hmin : ∀ i ∈ movers B t, w ≤ padicValNat p (c i)) (hc : ∀ i, c i ≠ 0) (x : Q) :
    ∑ i ∈ movers B t, (↑(c i / p^w) : ZMod p) *
      ((indicator (cell (B i) (u i)) x : ZMod p) -
        (indicator (cell (B i) (u i)) (x*t) : ZMod p)) = 0 := by
  classical
  let f (y : Q) (i : I) := indicator (cell (B i) (u i)) y
  let A := movers B t
  let D := Finset.univ.filter (fun i => t ∈ B i)
  have hsplit (y : Q) : (∑ i ∈ A, c i * f y i) + (∑ i ∈ D, c i * f y i) = C := by
    simpa only [A, D, movers, not_not] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i => t ∉ B i) (fun i => c i * f y i)).trans (hcount y)
  have hFixed : ∑ i ∈ D, c i * f x i = ∑ i ∈ D, c i * f (x*t) i := by
    apply Finset.sum_congr rfl
    intro i hi
    have ht : t ∈ B i := (Finset.mem_filter.mp hi).2
    exact congrArg (fun z : ℕ => c i * z) (fixed_cell (B i) (u i) x t ht).symm
  have he : ∑ i ∈ A, c i * f x i = ∑ i ∈ A, c i * f (x*t) i := by
    apply Nat.add_right_cancel (m := ∑ i ∈ D, c i * f (x*t) i)
    rw [← hFixed, hsplit x, hFixed, hsplit (x*t)]
  have hd (i : I) (hi : i ∈ A) : p^w ∣ c i :=
    (padicValNat_dvd_iff_le (hc i)).2 (hmin i hi)
  have hm : ∑ i ∈ A, (c i / p^w) * f x i = ∑ i ∈ A, (c i / p^w) * f (x*t) i := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _)
    rw [factor_sum _ hd, factor_sum _ hd, he]
  have hmod := congrArg (fun z : ℕ => (z : ZMod p)) hm
  simp only [Nat.cast_sum, Nat.cast_mul] at hmod
  change ∑ i ∈ A, (↑(c i / p^w) : ZMod p) * ((f x i : ZMod p) - f (x*t) i) = 0
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr hmod

end Move

#print axioms valuation_kernel_relation
#print axioms subtract_before_reducing
#print axioms moving_cell_disjoint

end HS.Fibres
