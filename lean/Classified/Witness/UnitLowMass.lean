module

public import Witness.UnitLowPrice

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open FieldGeometry BinaryMass Finset Real
variable {n q p f : ℕ} [Finite K] {X : Type} [Group X] [Finite X] [IsSimpleGroup X]

omit [Finite X] in
theorem low_index (h : FieldSize K q) (hn : 3≤n) (e : X ≃* PSU K n)
    (H : Subgroup X) (hH : H≠⊤) : lowMin n q ≤ H.index := by
  letI : IsSimpleGroup (PSU K n) := e.symm.isSimpleGroup
  let L := H.map e.toMonoidHom
  have hl : L≠⊤ := fun he =>
    hH (Subgroup.index_eq_one.mp ((H.index_map_equiv e).symm.trans (Subgroup.index_eq_one.mpr he)))
  letI : FaithfulSMul (PSU K n) (PSU K n ⧸ L) :=
    ⟨fun he => cosetAction_injective_of_simple L hl (Equiv.ext he)⟩
  exact (low_degree h hn (PSU K n ⧸ L)).trans_eq (H.index_map_equiv e)

theorem low_mass (h : FieldSize K q) (hn : 3≤n) (hn' : n≤5) (e : X ≃* PSU K n)
    (hp : p.Prime) (he : q=p^f) (hf : 0<f) (hm : bits q n<100) :
    kernelMass X * quotientMassBound (weight n q f) < 1 := by
  have hq := h.two
  have ho := Nat.card_congr e.toEquiv
  have hx : n=3 → q≠2 := by
    rintro rfl rfl
    have hh := projective_card h (by decide : 3≤3)
    rw [←ho] at hh
    norm_num [Finset.prod_range_succ] at hh
    exact no_seventy_two (by omega : Nat.card X=72)
  have hu : f<99 := by
    simp only [bits,expBound,if_neg (by omega : ¬6≤n),pow_one] at hm
    have ht := (Nat.le_log2 (by omega : q≠0)).mpr
      (show 2^f ≤ q by rw [he]; exact Nat.pow_le_pow_left hp.two_le _)
    omega
  by_cases hc : Low.cut n ≤ q ∨ (n=3 ∧ f=1 ∧ 1025≤q)
  · obtain ⟨w,hw,ht⟩ := low_budget hp he hn hn' hu hq hc
    have hh := estimate_at price32 (by decide) (unit_radical h hn) ht
    rw [←ho] at hh
    have hi (H : Subgroup X) (hH : H≠⊤) : q^(n-1) ≤ H.index := by
      apply le_trans _ (low_index h hn e H hH)
      unfold lowMin; split <;> omega
    have hb : (kernelMass X:ℝ)*w<1 := by
      apply lt_of_mul_lt_mul_right _ (Real.sqrt_nonneg ((q^(n-1):ℕ):ℝ))
      rw [one_mul,mul_right_comm]
      exact (mul_le_mul_of_nonneg_right (kernel_bound _ hi) (Nat.cast_nonneg w)).trans_lt hh
    exact (mul_le_mul_of_nonneg_left hw (kernelMass_nonneg X)).trans_lt (by exact_mod_cast hb)
  obtain ⟨r,hr,hk⟩ := List.mem_map.mp (Low.exhaustive hn hn' hp he hf (by omega) hx (by omega))
  exact Row.use_check lowPool lowPool_valid lowMin h hn ho (low_index h hn e) _ (Low.residualRows_valid r hr) hk

#print axioms low_mass

end
end HS.AlmostSimple.Hermitian
