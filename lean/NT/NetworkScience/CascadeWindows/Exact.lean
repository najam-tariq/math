import NT.NetworkScience.CascadeWindows.Signs
import NT.NetworkScience.CascadeWindows.RolleSeries

open Finset Set Real
open scoped BigOperators Nat

namespace Watts

/-- Equation (5), omitting the zero terms at degree 0 and degree 1. -/
noncomputable def eq5LHS (L : Law) (z : ℝ) : ℝ :=
  ∑' n : ℕ, (((n+2 : ℕ) : ℝ)*((n+1 : ℕ) : ℝ))*mass z (n+2)*vulnerability L (n+2)

theorem eq5_eq (L : Law) (z : ℝ) : eq5LHS L z = z * response L z := by
  unfold eq5LHS response expSeries
  rw [← mul_assoc,← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold mass
  rw [Nat.factorial_succ (n+1),Nat.factorial_succ n,Nat.cast_mul,Nat.cast_mul]
  have ha : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hb : (0 : ℝ) < ((n+2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n+2 by omega)
  have hn : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  field_simp [ha.ne',hb.ne',hn.ne']
  ring_nf

theorem eq5_transition_iff (L : Law) {z : ℝ} (hz : 0 < z) :
    eq5LHS L z=z ↔ response L z=1 := by
  rw [eq5_eq]
  constructor
  · intro h
    apply mul_left_cancel₀ hz.ne'
    simpa using h
  · intro h
    simp [h]

/-- Watts's two-or-none prediction for the Poisson degree law at a fixed
smooth probability density for fractional thresholds. -/
def TwoOrNoneConjecture : Prop :=
  ∀ L : Law,
    (∀ z : ℝ, 0 < z → eq5LHS L z ≠ z) ∨
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      ∀ z : ℝ, 0 < z → (eq5LHS L z = z ↔ z = a ∨ z = b)

noncomputable def coeff (L : Law) (n : ℕ) : ℝ := (n : ℝ)*vulnerability L (n+1)-1

theorem coeff_bound (L : Law) : ExpBound (coeff L) := by
  have hρ : ExpBound (fun n => vulnerability L (n+1)) :=
    expBound_of_abs_le _ (C := 1) (fun n => by
      have h := vulnerability_bounds L (show 0 < n+1 by omega)
      rw [abs_of_nonneg h.1]
      exact h.2)
  exact expBound_sub (expBound_mul_nat hρ) (expBound_const 1)

theorem response_numerator (L : Law) (x : ℝ) :
    expSeries (coeff L) x = exp x*(response L x-1) := by
  have hρ : ExpBound (fun n => vulnerability L (n+1)) :=
    expBound_of_abs_le _ (C := 1) (fun n => by
      have h := vulnerability_bounds L (show 0 < n+1 by omega)
      rw [abs_of_nonneg h.1]
      exact h.2)
  unfold coeff
  rw [expSeries_sub (expBound_mul_nat hρ) (expBound_const 1),expSeries_mul_nat hρ,
    expSeries_one,response]
  have h : exp x * exp (-x) = 1 := by rw [←exp_add,add_neg_cancel,exp_zero]
  simp only [exp_neg]
  field_simp [exp_ne_zero x]

theorem is_response_root (L : Law) (x : ℝ) :
    expSeries (coeff L) x=0 ↔ response L x=1 := by
  rw [response_numerator, mul_eq_zero, sub_eq_zero]
  simp [exp_ne_zero]

private theorem background_numer (n : ℕ) :
    0 ≤ (n : ℝ)/((n : ℝ)+1)^3 ∧ (n : ℝ)/((n : ℝ)+1)^3 < 1 := by
  have h := Nat.cast_nonneg (α := ℝ) n
  have hle : (1 : ℝ) ≤ (n : ℝ)+1 := by linarith
  have h3 : (n : ℝ)+1 ≤ ((n : ℝ)+1)^3 := by
    calc
      _ = ((n : ℝ)+1)^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hle (by decide)
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem coeff_witness (n : ℕ) :
    coeff witnessLaw n = (n : ℝ)*(1-beta)*
      ((99/100)*(if n ≤ 7 then 1 else 0)+(1/100)*(if n ≤ 999 then 1 else 0)) +
      beta*((n : ℝ)/((n : ℝ)+1)^3)-1 := by
  unfold coeff
  rw [witness_vulnerability _ (by omega)]
  have h₁ : n+1 ≤ 8 ↔ n ≤ 7 := by omega
  have h₂ : n+1 ≤ 1000 ↔ n ≤ 999 := by omega
  simp only [h₁,h₂,Nat.cast_add,Nat.cast_one]
  ring

theorem coeff_low {n : ℕ} (hn : n ≤ 1) : coeff witnessLaw n ≤ 0 := by
  rw [coeff_witness,if_pos (show n ≤ 7 by omega),if_pos (show n ≤ 999 by omega)]
  have h := (background_numer n).2
  have hh : (n : ℝ) ≤ 1 := by exact_mod_cast hn
  norm_num [beta]
  linarith only [h,hh]

theorem coeff_peak_left {n : ℕ} (h₂ : 2 ≤ n) (h₇ : n ≤ 7) : 0 ≤ coeff witnessLaw n := by
  rw [coeff_witness,if_pos h₇,if_pos (show n ≤ 999 by omega)]
  have h := (background_numer n).1
  have hh : (2 : ℝ) ≤ n := by exact_mod_cast h₂
  norm_num [beta]
  linarith only [h,hh]

theorem coeff_valley {n : ℕ} (h₇ : 7 < n) (h₁₀₀ : n ≤ 100) : coeff witnessLaw n ≤ 0 := by
  rw [coeff_witness,if_neg (not_le.mpr h₇),if_pos (show n ≤ 999 by omega)]
  have h := (background_numer n).2
  have hh : (n : ℝ) ≤ 100 := by exact_mod_cast h₁₀₀
  norm_num [beta]
  linarith only [h,hh]

theorem coeff_peak_right {n : ℕ} (h₁₀₀ : 100 < n) (h₉₉₉ : n ≤ 999) : 0 ≤ coeff witnessLaw n := by
  rw [coeff_witness,if_neg (show ¬ n ≤ 7 by omega),if_pos h₉₉₉]
  have h := (background_numer n).1
  have hh : (101 : ℝ) ≤ n := by exact_mod_cast (show 101 ≤ n by omega)
  norm_num [beta]
  linarith only [h,hh]

theorem coeff_last {n : ℕ} (h : 999 < n) : coeff witnessLaw n ≤ 0 := by
  rw [coeff_witness,if_neg (show ¬ n ≤ 7 by omega),if_neg (not_le.mpr h)]
  have ht := (background_numer n).2
  norm_num [beta] at *
  linarith

noncomputable def b₀ := coeff witnessLaw
noncomputable def b₁ := twist 1 b₀
noncomputable def b₂ := twist 7 b₁
noncomputable def b₃ := twist 100 b₂
noncomputable def b₄ := twist 999 b₃

theorem b₄_nonpos (n : ℕ) : b₄ n ≤ 0 := by
  have le_cast (k : ℕ) (h : n ≤ k) : (n : ℝ)-(k : ℝ) ≤ 0 :=
    sub_nonpos.mpr (Nat.cast_le.mpr h)
  have ge_cast (k : ℕ) (h : k ≤ n) : 0 ≤ (n : ℝ)-(k : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr h)
  unfold b₄ b₃ b₂ b₁ b₀ twist
  by_cases h₁ : n ≤ 1
  · exact mul_nonpos_of_nonpos_of_nonneg (le_cast 999 (by omega)) <|
      mul_nonneg_of_nonpos_of_nonpos (le_cast 100 (by omega)) <|
      mul_nonpos_of_nonpos_of_nonneg (le_cast 7 (by omega)) <|
      mul_nonneg_of_nonpos_of_nonpos (le_cast 1 h₁) (coeff_low h₁)
  by_cases h₇ : n ≤ 7
  · exact mul_nonpos_of_nonpos_of_nonneg (le_cast 999 (by omega)) <|
      mul_nonneg_of_nonpos_of_nonpos (le_cast 100 (by omega)) <|
      mul_nonpos_of_nonpos_of_nonneg (le_cast 7 h₇) <|
      mul_nonneg (ge_cast 1 (by omega)) (coeff_peak_left (by omega) h₇)
  by_cases h₁₀₀ : n ≤ 100
  · exact mul_nonpos_of_nonpos_of_nonneg (le_cast 999 (by omega)) <|
      mul_nonneg_of_nonpos_of_nonpos (le_cast 100 h₁₀₀) <|
      mul_nonpos_of_nonneg_of_nonpos (ge_cast 7 (by omega)) <|
      mul_nonpos_of_nonneg_of_nonpos (ge_cast 1 (by omega)) (coeff_valley (by omega) h₁₀₀)
  by_cases h₉₉₉ : n ≤ 999
  · exact mul_nonpos_of_nonpos_of_nonneg (le_cast 999 h₉₉₉) <|
      mul_nonneg (ge_cast 100 (by omega)) <|
      mul_nonneg (ge_cast 7 (by omega)) <|
      mul_nonneg (ge_cast 1 (by omega)) (coeff_peak_right (by omega) h₉₉₉)
  · exact mul_nonpos_of_nonneg_of_nonpos (ge_cast 999 (by omega)) <|
      mul_nonpos_of_nonneg_of_nonpos (ge_cast 100 (by omega)) <|
      mul_nonpos_of_nonneg_of_nonpos (ge_cast 7 (by omega)) <|
      mul_nonpos_of_nonneg_of_nonpos (ge_cast 1 (by omega)) (coeff_last (by omega))

theorem b₄_neg_at_zero : b₄ 0 < 0 := by
  norm_num [b₀,b₁,b₂,b₃,b₄,twist,coeff]

theorem bound_b₀ : ExpBound b₀ := coeff_bound _
theorem bound_b₁ : ExpBound b₁ := twist_bound 1 bound_b₀
theorem bound_b₂ : ExpBound b₂ := twist_bound 7 bound_b₁
theorem bound_b₃ : ExpBound b₃ := twist_bound 100 bound_b₂
theorem bound_b₄ : ExpBound b₄ := twist_bound 999 bound_b₃

theorem no_four_twisted : ¬ OrderedZeros b₁ 4 := by
  intro h
  have h₁ := roll 7 bound_b₁ h
  have h₂ := roll 100 bound_b₂ h₁
  obtain ⟨x,_,hx⟩ := roll 999 bound_b₃ h₂
  exact (negative_series bound_b₄ b₄_nonpos b₄_neg_at_zero (hx (0 : Fin 1)).1).ne
    (hx (0 : Fin 1)).2

theorem no_five_roots : ¬ OrderedZeros b₀ 5 :=
  pivot_root_bound [1,7,100,999] bound_b₀ b₄_nonpos b₄_neg_at_zero

theorem exactly_four_simple :
    ∃ x : Fin 4 → ℝ, StrictMono x ∧ (∀ i, 0 < x i) ∧
      (∀ t, 0 < t → (response witnessLaw t=1 ↔ ∃ i, t=x i)) ∧
      (∀ i, deriv (response witnessLaw) (x i) ≠ 0) ∧
      x 0 ∈ Set.Ioo (1/2) 2 ∧ x 1 ∈ Set.Ioo 2 20 ∧ x 2 ∈ Set.Ioo 20 200 ∧
      x 3 ∈ Set.Ioo 200 4000 := by
  classical
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩,⟨c,hc,hc'⟩,⟨d,hd,hd'⟩⟩ := four_transition_intervals
  let x : Fin 4 → ℝ := ![a,b,c,d]
  have hab : a < b := ha.2.trans hb.1
  have hbc : b < c := hb.2.trans hc.1
  have hcd : c < d := hc.2.trans hd.1
  have hx : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢ <;> linarith
  have hr (i : Fin 4) : 0 < x i ∧ response witnessLaw (x i)=1 := by
    fin_cases i <;> simp [x,ha',hb',hc',hd'] <;>
      linarith [ha.1,hb.1,hc.1,hd.1]
  have hz (i : Fin 4) : 0 < x i ∧ expSeries b₀ (x i)=0 :=
    ⟨(hr i).1,(is_response_root _ _).mpr (hr i).2⟩
  refine ⟨x,hx,fun i => (hr i).1,?_,?_,ha,hb,hc,hd⟩
  · intro t ht
    constructor
    · intro ht'
      by_contra h
      let s : Finset ℝ := Finset.univ.image x
      have hn : t ∉ s := by
        intro hm
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
        exact h ⟨i,rfl⟩
      have hs : (insert t s).card = 5 := by
        rw [Finset.card_insert_of_notMem hn,Finset.card_image_of_injective _ hx.injective,
          Finset.card_univ,Fintype.card_fin]
      apply no_five_roots (orderedZeros_of_finite (insert t s) hs.ge ?_)
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | h'
      · exact ⟨ht, (is_response_root _ _).mpr ht'⟩
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h'
        exact hz i
    · rintro ⟨i,rfl⟩
      exact (hr i).2
  · intro i hi
    have hderiv : HasDerivAt (response witnessLaw) 0 (x i) := by
      rw [← hi]
      have hh := hasDerivAt_expSeries (expBound_of_abs_le (fun n => vulnerability witnessLaw (n+2))
        (C := 1) (fun n => by
          have h := vulnerability_bounds witnessLaw (show 0 < n+2 by omega)
          rw [abs_of_nonneg h.1]
          exact h.2)) (x i)
      unfold response
      exact (((hasDerivAt_id (x i)).mul ((Real.hasDerivAt_exp (-(x i))).comp (x i)
        (hasDerivAt_neg (x i)))).mul hh).differentiableAt.hasDerivAt
    have he := (Real.hasDerivAt_exp (x i)).mul (hderiv.sub_const 1)
    have hF : HasDerivAt (expSeries b₀) 0 (x i) := by
      have ht : (fun t => exp t*(response witnessLaw t - 1)) = expSeries b₀ :=
        funext (fun t => (response_numerator _ t).symm)
      change HasDerivAt (fun t => exp t*(response witnessLaw t-1)) _ (x i) at he
      rw [ht, (hr i).2] at he
      simpa using he
    have hs : expSeries (fun n => b₀ (n+1)) (x i)=0 :=
      (hasDerivAt_expSeries bound_b₀ (x i)).unique hF
    exact no_four_twisted (roll_stationary 1 bound_b₀ x hx hz i hs)

theorem two_or_none_false : ¬ TwoOrNoneConjecture := by
  intro h
  obtain ⟨x,hx,hp,hr,_,_⟩ := exactly_four_simple
  have hEq (i : Fin 4) : eq5LHS witnessLaw (x i) = x i :=
    (eq5_transition_iff _ (hp i)).mpr ((hr _ (hp i)).mpr ⟨i,rfl⟩)
  rcases h witnessLaw with h | ⟨a,b,ha,hb,h⟩
  · exact h _ (hp 0) (hEq 0)
  · have h₀ := (h _ (hp 0)).mp (hEq 0)
    have h₁ := (h _ (hp 1)).mp (hEq 1)
    have h₂ := (h _ (hp 2)).mp (hEq 2)
    have hx₁ : x 0 < x 1 := hx (by decide)
    have hx₂ : x 1 < x 2 := hx (by decide)
    rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁ <;>
      rcases h₂ with h₂ | h₂ <;> linarith

#print axioms exactly_four_simple
#print axioms two_or_none_false

end Watts
