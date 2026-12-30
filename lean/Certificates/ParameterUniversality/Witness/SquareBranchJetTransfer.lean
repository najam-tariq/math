import Witness.SquareReadOperator
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace FeigenbaumTangency

open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

theorem squareReadOperator_iterate_smooth {f : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f) (n : ℕ) :
    ContDiff ℝ shapeSmoothOrder ((squareReadOperator^[n]) f) := by
  induction n with
  | zero => simpa only [iterate_zero_apply] using hf
  | succ j ih => rw [iterate_succ_apply']; exact squareReadOperator_smooth ih

theorem squareReadOperator_iterate_even {f : ℝ→ℝ} (hf : Function.Even f) (n : ℕ) :
    Function.Even ((squareReadOperator^[n]) f) := by
  induction n with
  | zero => simpa only [iterate_zero_apply] using hf
  | succ j ih => rw [iterate_succ_apply']; exact squareReadOperator_even ih

private theorem finiteShapeOrder_le (n : ℕ) : (n:WithTop ℕ∞) ≤ shapeSmoothOrder :=
  show ((n:ℕ∞):WithTop ℕ∞) ≤ (⊤:ℕ∞) from WithTop.coe_le_coe.mpr le_top

/-- In the squared coordinate the true ordinary derivatives of
a smooth representative agree with the regularized square reads
all the way to the two endpoints. The only chain-rule calculation
with sqrt is on the open interval. -/
theorem square_branch_derivatives_on_closed_interval
    {f g : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f) (hEven : Function.Even f)
    (hg : ContDiff ℝ shapeSmoothOrder g)
    (hEq : EqOn g (f ∘ Real.sqrt) (Icc 0 1)) (n : ℕ) :
    EqOn (iteratedDeriv n g) (((squareReadOperator^[n]) f) ∘ Real.sqrt) (Icc 0 1) := by
  have hInt (j : ℕ) : EqOn (iteratedDeriv j g) (((squareReadOperator^[j]) f) ∘ Real.sqrt)
      (Ioo 0 1) := by
    induction j with
    | zero =>
      simpa only [iteratedDeriv_zero,iterate_zero_apply] using hEq.mono Ioo_subset_Icc_self
    | succ j ih =>
      intro y hy
      let h := (squareReadOperator^[j]) f
      have hh : ContDiff ℝ shapeSmoothOrder h := squareReadOperator_iterate_smooth hf j
      have he : Function.Even h := squareReadOperator_iterate_even hEven j
      have hEv : iteratedDeriv j g =ᶠ[𝓝 y] h ∘ Real.sqrt := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
        exact ih ht
      have hD := (((hh.differentiable (by simp [shapeSmoothOrder]) _).hasDerivAt).comp y
        (Real.hasDerivAt_sqrt hy.1.ne')).deriv
      rw [Function.comp_apply,iterate_succ_apply']
      change iteratedDeriv (j+1) g y=squareReadOperator h (Real.sqrt y)
      rw [iteratedDeriv_succ,hEv.deriv_eq,hD,
        squareReadOperator_eq_derivative_quotient hh he (Real.sqrt_pos.2 hy.1).ne']
      ring
  have hL := hg.continuous_iteratedDeriv n (finiteShapeOrder_le n)
  have hR := (squareReadOperator_iterate_smooth hf n).continuous.comp Real.continuous_sqrt
  have hClosed : IsClosed {y | iteratedDeriv n g y=(((squareReadOperator^[n]) f) ∘ Real.sqrt) y} :=
    isClosed_eq hL hR
  have hC := closure_minimal (hInt n) hClosed
  rwa [closure_Ioo (by norm_num : (0:ℝ)≠1)] at hC

theorem square_branch_jet_bound
    {f g : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f) (hEven : Function.Even f)
    (hg : ContDiff ℝ shapeSmoothOrder g)
    (hEq : EqOn g (f ∘ Real.sqrt) (Icc 0 1)) (n : ℕ) {B y : ℝ} (hy : y ∈ Icc 0 1)
    (hB : ∀ x, |x| ≤ 1 → |iteratedDeriv (2*n) f x| ≤ B) :
    |iteratedDeriv n g y| ≤ B/(2:ℝ)^n := by
  rw [square_branch_derivatives_on_closed_interval hf hEven hg hEq n hy]
  have hy' : |Real.sqrt y| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt hy.2).trans_eq Real.sqrt_one
  simpa only [iteratedDeriv_zero,zero_add,Function.comp_apply] using
    squareReadOperator_iterate_jet_bound n 0 hf hy'
      (by simpa only [zero_add] using hB)

private theorem iteratedDeriv_eqOn_closed_of_eqOn
    {a b : ℝ} (hab : a < b) {f g : ℝ→ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g)
    (he : EqOn f g (Icc a b)) (n : ℕ) :
    EqOn (iteratedDeriv n f) (iteratedDeriv n g) (Icc a b) := by
  have hClosed : IsClosed {x | iteratedDeriv n f x=iteratedDeriv n g x} :=
    isClosed_eq (hf.continuous_iteratedDeriv n (finiteShapeOrder_le n))
      (hg.continuous_iteratedDeriv n (finiteShapeOrder_le n))
  have hi : Ioo a b ⊆ {x | iteratedDeriv n f x=iteratedDeriv n g x} := by
    intro x hx
    have hEv : f =ᶠ[𝓝 x] g := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact he (Ioo_subset_Icc_self hy)
    exact hEv.iteratedDeriv_eq n
  have hh := closure_minimal hi hClosed
  rwa [closure_Ioo hab.ne] at hh

/-- A regular inverse square coordinate takes the finite-jet
bounds to the physical interval. This is a jet comparison of
smooth representatives; no derivative of the ordinary singular
inverse branch is assumed at the turning value. -/
theorem square_chart_jet_transfer
    {f b W U : ℝ→ℝ} {lo hi : ℝ} (hI : lo < hi)
    (hf : ContDiff ℝ shapeSmoothOrder f) (hEven : Function.Even f)
    (hb : ContDiff ℝ shapeSmoothOrder b) (hW : ContDiff ℝ shapeSmoothOrder W)
    (hU : ContDiff ℝ shapeSmoothOrder U)
    (hRange : MapsTo U (Icc lo hi) (Icc 0 1))
    (hInv : EqOn (W ∘ U) id (Icc lo hi))
    (hRead : EqOn (b ∘ W) (f ∘ Real.sqrt) (Icc 0 1))
    (n : ℕ) {B D : ℝ} (hB0 : 0 ≤ B) (hD1 : 1 ≤ D)
    (hB : ∀ i ≤ 2*n, ∀ x, |x| ≤ 1 → |iteratedDeriv i f x| ≤ B)
    (hD : ∀ y ∈ Icc lo hi, ∀ i, 1 ≤ i → i ≤ n → |iteratedDeriv i U y| ≤ D)
    {y : ℝ} (hy : y ∈ Icc lo hi) :
    |iteratedDeriv n b y| ≤ (n.factorial:ℝ)*B*D^n := by
  let g := b ∘ W
  have hg : ContDiff ℝ shapeSmoothOrder g := hb.comp hW
  have hEq : EqOn b (g ∘ U) (Icc lo hi) := by
    intro z hz
    change b z=b (W (U z))
    exact congrArg b (hInv hz).symm
  rw [iteratedDeriv_eqOn_closed_of_eqOn hI hb (hg.comp hU) hEq n hy]
  rw [←Real.norm_eq_abs,←norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  apply norm_iteratedFDeriv_comp_le hg hU (finiteShapeOrder_le n) y
  · intro i hi'
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    exact (square_branch_jet_bound hf hEven hg hRead i (hRange hy) (hB (2*i) (by omega))).trans
      (div_le_self hB0 (one_le_pow₀ (by norm_num)))
  · intro i hi' hin
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    exact (hD y hy i hi' hin).trans (le_self_pow₀ hD1 (by omega))

#print axioms square_branch_derivatives_on_closed_interval
#print axioms square_branch_jet_bound
#print axioms square_chart_jet_transfer

end
end FeigenbaumTangency
