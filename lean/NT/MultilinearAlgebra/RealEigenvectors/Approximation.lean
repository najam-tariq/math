import NT.MultilinearAlgebra.RealEigenvectors.CriticalCharts
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Sqrt

open MvPolynomial
open scoped BigOperators

namespace Qi.RealConstruction

section ChartPolynomial

variable {ι : Type*}

noncomputable def coeffBound (r : ℝ) (p : MvPolynomial ι ℝ) : ℝ :=
  ∑ s ∈ p.support, |p.coeff s| * r^s.degree

theorem coeffBound_nonneg {r : ℝ} (hr : 0 ≤ r) (p : MvPolynomial ι ℝ) :
    0 ≤ coeffBound r p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr _)

theorem abs_eval_le_coeffBound (p : MvPolynomial ι ℝ) {r : ℝ} {z : ι → ℝ}
    (hz : ∀ j, |z j| ≤ r) : |eval z p| ≤ coeffBound r p := by
  rw [MvPolynomial.eval_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro s _
  rw [abs_mul,Finset.abs_prod,Finsupp.degree_apply,← Finset.prod_pow_eq_pow_sum]
  simp_rw [abs_pow]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun j _ => pow_nonneg (abs_nonneg _) _)
    fun j _ => pow_le_pow_left₀ (abs_nonneg _) (hz j) _) (abs_nonneg _)

noncomputable def majorant (V : MvPolynomial ι ℝ) : ℝ := 1+coeffBound 2 V

theorem majorant_ge_one (V : MvPolynomial ι ℝ) : 1 ≤ majorant V :=
  le_add_of_nonneg_right (coeffBound_nonneg (by norm_num) V)

theorem majorant_pos (V : MvPolynomial ι ℝ) : 0 < majorant V :=
  zero_lt_one.trans_le (majorant_ge_one V)

/-- The exact uniform upper bound for the geometric base of the series. -/
theorem geometric_base_bounds (V : MvPolynomial ι ℝ) {z : ι → ℝ}
    (hz : ∀ j, |z j| ≤ 2) (hV : 1 ≤ eval z V) :
    0 ≤ 1-eval z V/majorant V ∧
      1-eval z V/majorant V ≤ 1-1/majorant V ∧ 1-1/majorant V < 1 := by
  have hM := majorant_pos V
  have hupper : eval z V ≤ majorant V := by
    have hp := (le_abs_self (eval z V)).trans (abs_eval_le_coeffBound V hz)
    unfold majorant
    linarith
  exact ⟨sub_nonneg.mpr ((div_le_one hM).mpr hupper),
    sub_le_sub_left (div_le_div_of_nonneg_right hV hM.le) _,
    sub_lt_self _ (div_pos zero_lt_one hM)⟩

/-- The archived truncated geometric series in each affine chart. -/
noncomputable def chartTrunc (U V : MvPolynomial ι ℝ) (m : ℕ) : MvPolynomial ι ℝ :=
  U*C (majorant V)⁻¹ *
    ∑ k ∈ Finset.range (m.sqrt+1), (1-V*C (majorant V)⁻¹)^k

theorem chartTrunc_error (U V : MvPolynomial ι ℝ) (m : ℕ) (z : ι → ℝ)
    (hV : eval z V ≠ 0) :
    eval z U/eval z V-eval z (chartTrunc U V m) =
      (eval z U/eval z V)*(1-eval z V/majorant V)^(m.sqrt+1) := by
  let f := eval z U
  let g := eval z V
  let M := majorant V
  let b := 1-g/M
  have hg : g ≠ 0 := hV
  have hm : M ≠ 0 := (majorant_pos V).ne'
  have hsum := geom_sum_mul_neg b (m.sqrt+1)
  have hb : 1-b=g/M := by dsimp [b]; ring
  rw [hb] at hsum
  simp only [chartTrunc,map_mul,map_sum,map_pow,map_sub,map_one,eval_C,← div_eq_mul_inv]
  change f/g-f/M*(∑ k ∈ Finset.range (m.sqrt+1), b^k) = f/g*b^(m.sqrt+1)
  calc
    _ = f/g*(1-(∑ k ∈ Finset.range (m.sqrt+1), b^k)*(g/M)) := by
      field_simp [hg,hm]
    _ = _ := by rw [hsum]; ring

theorem chartTrunc_degree (U V : MvPolynomial ι ℝ) (m : ℕ) :
    (chartTrunc U V m).totalDegree ≤ U.totalDegree+m.sqrt*V.totalDegree := by
  unfold chartTrunc
  apply (totalDegree_mul _ _).trans
  apply Nat.add_le_add
  · exact (totalDegree_mul _ _).trans (by simp)
  · apply totalDegree_finsetSum_le
    intro k hk
    have hbase : (1-V*C (majorant V)⁻¹).totalDegree ≤ V.totalDegree := by
      rw [sub_eq_add_neg]
      apply (totalDegree_add _ _).trans
      simp only [totalDegree_one,max_eq_right (Nat.zero_le _),totalDegree_neg]
      exact (totalDegree_mul _ _).trans (by simp)
    have hk' : k ≤ m.sqrt := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul hk' hbase)

theorem chartTrunc_degree_lt (U V : MvPolynomial ι ℝ) {m : ℕ}
    (hm : (max (U.totalDegree+1) (V.totalDegree+2))^2 ≤ m) :
    (chartTrunc U V m).totalDegree < m := by
  have hs := Nat.le_sqrt'.mpr hm
  have hu : U.totalDegree < m.sqrt := (le_max_left _ _).trans hs
  have hv : V.totalDegree+1 < m.sqrt := (le_max_right _ _).trans hs
  apply (chartTrunc_degree U V m).trans_lt
  calc
    _ < m.sqrt*(V.totalDegree+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    _ < m.sqrt^2 := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left hv (Nat.zero_lt_of_lt hu)
    _ ≤ m := Nat.sqrt_le' m

end ChartPolynomial

abbrev ChartPolynomial (i : Fin 3) := MvPolynomial (ChartIndex i) ℝ

/-- Expand the homogenized polynomial monomial by monomial. This definition
does not divide by the selected coordinate and is defined on its zero locus. -/
noncomputable def chartLift {i : Fin 3} (m : ℕ) (p : ChartPolynomial i) :
    MvPolynomial (Fin 3) ℝ :=
  ∑ s ∈ p.support, X i^(m-s.degree) * rename Subtype.val (monomial s (p.coeff s))

theorem chartLift_homogeneous {i : Fin 3} {m : ℕ} (p : ChartPolynomial i)
    (hdeg : p.totalDegree ≤ m) : (chartLift m p).IsHomogeneous m := by
  unfold chartLift
  apply IsHomogeneous.sum
  intro s hs
  have hd : s.degree ≤ m := (le_totalDegree hs).trans hdeg
  have h := (isHomogeneous_X_pow (R := ℝ) i (m-s.degree)).mul
    ((isHomogeneous_monomial (d := s) (p.coeff s) rfl).rename_isHomogeneous (f := Subtype.val))
  rwa [Nat.sub_add_cancel hd] at h

theorem chartLift_eval {i : Fin 3} {m : ℕ} (p : ChartPolynomial i)
    (hdeg : p.totalDegree ≤ m) (x : R3) (hi : x i ≠ 0) :
    eval x (chartLift m p) = (x i)^m * eval (fun j : ChartIndex i => x j.val/x i) p := by
  rw [chartLift,map_sum,MvPolynomial.eval_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hd : s.degree ≤ m := (le_totalDegree hs).trans hdeg
  simp only [map_mul,map_pow,eval_X,eval_rename,eval_monomial,Finsupp.prod,Function.comp_apply,
    div_eq_mul_inv,mul_pow,Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum,← Finsupp.degree_apply,inv_pow]
  rw [show x i^m=x i^(m-s.degree)*x i^s.degree from
    (by rw [← pow_add,Nat.sub_add_cancel hd])]
  field_simp [pow_ne_zero _ hi]

theorem chartLift_eval_zero {i : Fin 3} {m : ℕ} (p : ChartPolynomial i)
    (hdeg : p.totalDegree < m) (x : R3) (hi : x i=0) :
    eval x (chartLift m p)=0 := by
  rw [chartLift,map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  have hd : s.degree < m := (le_totalDegree hs).trans_lt hdeg
  simp only [map_mul,map_pow,eval_X,hi,zero_pow (Nat.sub_ne_zero_of_lt hd),zero_mul]

noncomputable def approximationNumerator (U V : (i : Fin 3) → ChartPolynomial i) (m : ℕ) :
    MvPolynomial (Fin 3) ℝ := ∑ i, chartLift m (chartTrunc (U i) (V i) m)

theorem approximationNumerator_homogeneous (U V : (i : Fin 3) → ChartPolynomial i) :
    ∃ M : ℕ, ∀ m ≥ M, (approximationNumerator U V m).IsHomogeneous m := by
  refine ⟨Finset.univ.sup (fun i : Fin 3 => (max ((U i).totalDegree+1) ((V i).totalDegree+2))^2),
    ?_⟩
  intro m hm
  apply IsHomogeneous.sum
  intro i hi
  exact chartLift_homogeneous _ (chartTrunc_degree_lt _ _ ((Finset.le_sup hi).trans hm)).le

noncomputable def approximationDenominator (m : ℕ) (x : R3) : ℝ := ∑ i, x i^m

noncomputable def approximation (U V : (i : Fin 3) → ChartPolynomial i) (m : ℕ) (x : R3) : ℝ :=
  eval x (approximationNumerator U V m)/approximationDenominator m x

theorem approximationDenominator_chart_ge_one {m : ℕ} (hm : Even m) (i : Fin 3)
    (z : ChartVec i) : 1 ≤ approximationDenominator m (chartIn i z) := by
  unfold approximationDenominator
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,chartIn_self,one_pow]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hm.pow_nonneg _)

#print axioms chartTrunc_error
#print axioms geometric_base_bounds
#print axioms chartLift_eval
#print axioms chartLift_eval_zero
#print axioms approximationNumerator_homogeneous
#print axioms approximationDenominator_chart_ge_one

end Qi.RealConstruction
