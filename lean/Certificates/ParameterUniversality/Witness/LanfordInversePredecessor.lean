import Witness.LanfordScalarLinearizingCoordinate

namespace FeigenbaumTangency
open Function Set
noncomputable section

/-- Exact inverse-coordinate scaling improves the coarse geometric
bound on the backward times to the precise inverse expanding rate. -/
theorem inverse_predecessor_quadratic {b κ : ℝ→ℝ} {lam r K q x : ℝ}
    (hL : 1<lam) (hK : 0≤K) (hq : 0≤q) (hq' : q≤1)
    (hSmall : |x|≤r) (hClose : K*|x|≤(1:ℝ)/2)
    (hb : ∀ y, |y|≤r → |b y|≤q*|y|)
    (hk : ∀ y, |y|≤r → κ (b y)=lam⁻¹*κ y)
    (hQ : ∀ y, |y|≤r → |κ y-y|≤K*y^2) :
    ∀ m : ℕ,
      |(b^[m]) x|≤2*|κ x|/lam^m ∧
      |(b^[m]) x-κ x/lam^m|≤(4*K*|κ x|^2)/(lam^2)^m := by
  have hL0 : 0<lam := (by norm_num : (0:ℝ)<1).trans hL
  have hInside (m : ℕ) : |(b^[m]) x|≤|x| := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ((hb _ (ih.trans hSmall)).trans
        (mul_le_of_le_one_left (abs_nonneg _) hq')).trans ih
  have hScale (m : ℕ) : κ ((b^[m]) x)=κ x/lam^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply',hk _ ((hInside m).trans hSmall),ih,pow_succ,div_mul_eq_div_div]
      rw [div_eq_mul_inv (κ x/lam^m),mul_comm]
  intro m
  let y := (b^[m]) x
  have hy : |y|≤|x| := hInside m
  have hyK : K*|y|≤(1:ℝ)/2 := (mul_le_mul_of_nonneg_left hy hK).trans hClose
  have hyQ := hQ y (hy.trans hSmall)
  have hHalf : |y|≤2*|κ y| := by
    have h := abs_sub_le y (κ y) 0
    rw [sub_zero,sub_zero,abs_sub_comm y (κ y)] at h
    have hQ' := mul_le_mul_of_nonneg_right hyK (abs_nonneg y)
    rw [mul_assoc,←pow_two,sq_abs] at hQ'
    linarith only [h,hyQ,hQ']
  have hRate : |y|≤2*|κ x|/lam^m := by
    change |y|≤_
    rw [show 2*|κ x|/lam^m=2*|κ y| by
      rw [show κ y=κ x/lam^m from hScale m,abs_div,abs_of_pos (pow_pos hL0 _),mul_div_assoc]]
    exact hHalf
  refine ⟨hRate,?_⟩
  change |y-κ x/lam^m|≤_
  rw [←hScale m,abs_sub_comm]
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hRate 2
  rw [sq_abs] at hSq
  refine hyQ.trans ((mul_le_mul_of_nonneg_left hSq hK).trans_eq ?_)
  rw [div_pow,pow_right_comm lam]
  ring

/-- A local quadratic graph evaluated at its inverse predecessors
has a second-order vector entrance estimate at the exact phase. -/
theorem inverse_predecessor_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Γ : ℝ→E} {p e : E} {b κ : ℝ→ℝ} {lam r J K q x : ℝ}
    (hL : 1<lam) (hJ : 0≤J) (hK : 0≤K) (hq : 0≤q) (hq' : q≤1)
    (hSmall : |x|≤r) (hClose : K*|x|≤(1:ℝ)/2)
    (hb : ∀ y, |y|≤r → |b y|≤q*|y|)
    (hk : ∀ y, |y|≤r → κ (b y)=lam⁻¹*κ y)
    (hQ : ∀ y, |y|≤r → |κ y-y|≤K*y^2)
    (hΓ : ∀ y, |y|≤r → ‖Γ y-p-y • e‖≤J*y^2) :
    ∀ m : ℕ, ‖Γ ((b^[m]) x)-p-(κ x/lam^m) • e‖≤
      (4*(J+K*‖e‖)*|κ x|^2)/(lam^2)^m := by
  intro m
  let y := (b^[m]) x
  have hInside (n : ℕ) : |(b^[n]) x|≤|x| := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ((hb _ (ih.trans hSmall)).trans
        (mul_le_of_le_one_left (abs_nonneg _) hq')).trans ih
  obtain ⟨hRate,hErr⟩ := inverse_predecessor_quadratic hL hK hq hq' hSmall hClose hb hk hQ m
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hRate 2
  rw [sq_abs] at hSq
  have hG : ‖Γ y-p-y • e‖≤J*y^2 := hΓ y ((hInside m).trans hSmall)
  have hForm : Γ y-p-(κ x/lam^m) • e=(Γ y-p-y • e)+(y-κ x/lam^m) • e := by
    rw [sub_smul]
    abel
  change ‖Γ y-p-(κ x/lam^m) • e‖≤_
  rw [hForm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have ht := add_le_add (hG.trans (mul_le_mul_of_nonneg_left hSq hJ))
    (mul_le_mul_of_nonneg_right hErr (norm_nonneg e))
  exact ht.trans_eq (by rw [div_pow,pow_right_comm lam]; ring)

#print axioms inverse_predecessor_quadratic
#print axioms inverse_predecessor_vector

end
end FeigenbaumTangency
