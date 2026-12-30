import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

open Finset
open scoped BigOperators Classical
namespace FixedFractionBell
noncomputable section

def spin (s : Bool) : ℝ := if s then 1 else -1

def weight (b : ℝ) (s : Bool) : ℝ := (1+b*spin s)/2

theorem weight_nonneg {b : ℝ} (hb : |b|≤1) (s : Bool) : 0≤weight b s := by
  have h := abs_le.mp hb
  cases s <;> simp [weight,spin] <;> linarith only [h.1,h.2]

@[simp] theorem weight_sum (b : ℝ) : (∑ s : Bool,weight b s)=1 := by
  rw [Fintype.sum_bool]
  simp [weight,spin]
  ring

def hiddenPhase {J : Type*} [Fintype J] [DecidableEq J] (ε : J→Bool) (b θ : ℝ) : ℂ :=
  ∑ z : J→Bool, (∏ j,(weight b (z j):ℂ)) *
    Complex.exp ((↑(-θ*∑ j,spin (ε j)*spin (z j)))*Complex.I)

def sitePhase (b θ : ℝ) (ε : Bool) : ℂ :=
  (Real.cos θ:ℂ) - ((b*spin ε*Real.sin θ:ℝ):ℂ)*Complex.I

lemma sitePhase_eq (b θ : ℝ) (ε : Bool) :
    (∑ s : Bool,(weight b s:ℂ) *
      Complex.exp ((↑(-θ*(spin ε*spin s)))*Complex.I))=sitePhase b θ ε := by
  have hp : Complex.exp ((θ:ℂ)*Complex.I) =
      (Real.cos θ:ℂ)+(Real.sin θ:ℂ)*Complex.I := by
    rw [Complex.exp_mul_I,Complex.ofReal_sin,Complex.ofReal_cos]
  have hn : Complex.exp ((-(θ:ℂ))*Complex.I) =
      (Real.cos θ:ℂ)-(Real.sin θ:ℂ)*Complex.I := by
    rw [Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_sin,← Complex.ofReal_cos,neg_mul,sub_eq_add_neg]
  have hsign (a s : Bool) : -θ*(spin a*spin s)=if a=s then -θ else θ := by
    cases a <;> cases s <;> norm_num [spin]
  simp only [hsign]
  rw [Fintype.sum_bool]
  cases ε
  · rw [if_pos rfl,if_neg (by decide : false≠true),Complex.ofReal_neg,hn,hp]
    simp [weight,spin,sitePhase]
    ring
  · rw [if_neg (by decide : true≠false),if_pos rfl,Complex.ofReal_neg,hn,hp]
    simp [weight,spin,sitePhase]
    ring

/-- The biased mixed reservoir gives one characteristic-function
factor for each hidden spin, for an arbitrary choice of signs. -/
theorem hiddenPhase_factor {J : Type*} [Fintype J] [DecidableEq J] (ε : J→Bool) (b θ : ℝ) :
    hiddenPhase ε b θ=∏ j,sitePhase b θ (ε j) := by
  unfold hiddenPhase
  simp_rw [Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul,Complex.exp_sum,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : J) (z : Bool) =>
    (weight b z:ℂ) * Complex.exp ((↑(-θ):ℂ)*↑(spin (ε j)*spin z)*Complex.I))]
  exact Finset.prod_congr rfl fun j _ => by
    rw [← sitePhase_eq]
    simp only [Complex.ofReal_mul]

theorem sitePhase_sq (b θ : ℝ) (ε : Bool) :
    ‖sitePhase b θ ε‖^2=1-(1-b^2)*(Real.sin θ)^2 := by
  have ht := Real.sin_sq_add_cos_sq θ
  have hs : spin ε ^ 2=1 := by cases ε <;> norm_num [spin]
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [sitePhase,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_I_re,Complex.mul_I_im,neg_zero,sub_zero,zero_sub]
  nlinarith only [ht,congrArg (fun x => x*(b*Real.sin θ)^2) hs]

lemma half_abs_le_abs_sin {θ : ℝ} (hθ : |θ|≤1) : |θ|/2≤|Real.sin θ| := by
  have hc {x : ℝ} (hx : 0≤x) (hx' : x≤1) : x/2≤Real.sin x := by
    have he := neg_le_of_abs_le (Real.sin_bound (by rwa [abs_of_nonneg hx]))
    rw [abs_of_nonneg hx] at he
    have hp₂ : x^2≤x := by simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hx' hx
    have hp₃ : x^3≤x := by
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right hp₂ hx).trans (by simpa only [pow_two] using hp₂)
    have hp₄ : x^4≤x := by
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right hp₃ hx).trans (by simpa only [pow_two] using hp₂)
    linarith only [he,hp₃,hp₄,hx]
  by_cases h : 0≤θ
  · rw [abs_of_nonneg h] at hθ ⊢
    exact (hc h hθ).trans (le_abs_self _)
  · have he : 0≤-θ := by linarith
    rw [abs_of_neg (lt_of_not_ge h)] at hθ ⊢
    have hh := (hc he hθ).trans (le_abs_self _)
    rw [Real.sin_neg,abs_neg] at hh
    exact hh

theorem sitePhase_dephasing_le {b θ : ℝ} (hb : |b|≤1) (hθ : |θ|≤1) (ε : Bool) :
    ‖sitePhase b θ ε‖≤Real.exp (-(1-b^2)*θ^2/8) := by
  have hb' : 0≤1-b^2 := by
    have H := (sq_le_sq₀ (abs_nonneg b) zero_le_one).mpr hb
    rwa [sq_abs,one_pow,← sub_nonneg] at H
  have hs : θ^2/4≤(Real.sin θ)^2 := by
    have h := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr (half_abs_le_abs_sin hθ)
    rwa [div_pow,sq_abs,sq_abs,show (2:ℝ)^2=4 by norm_num] at h
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp
  rw [sitePhase_sq,← Real.exp_nat_mul]
  have he : (2:ℝ)*(-(1-b^2)*θ^2/8)=-(1-b^2)*(θ^2/4) := by ring
  norm_num only [Nat.cast_ofNat]
  rw [he]
  exact (by nlinarith only [mul_le_mul_of_nonneg_left hs hb'] :
    1-(1-b^2)*(Real.sin θ)^2≤ -(1-b^2)*(θ^2/4)+1).trans (Real.add_one_le_exp _)

theorem hiddenPhase_dephasing {J : Type*} [Fintype J] [DecidableEq J] (ε : J→Bool) {b θ : ℝ}
    (hb : |b|≤1) (hθ : |θ|≤1) :
    ‖hiddenPhase ε b θ‖≤Real.exp (-(Fintype.card J:ℝ)*(1-b^2)*θ^2/8) := by
  rw [hiddenPhase_factor,norm_prod]
  calc
    _ ≤ ∏ _j : J,Real.exp (-(1-b^2)*θ^2/8) :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => sitePhase_dephasing_le hb hθ (ε j))
    _ = _ := by
      rw [Finset.prod_const,Finset.card_univ,← Real.exp_nat_mul]
      congr 1
      ring

/-- A real exponential expectation for the same mixed input law. -/
def bathMoment {J : Type*} [Fintype J] [DecidableEq J] (ε : J→Bool) (b s : ℝ) : ℝ :=
  ∑ z : J→Bool, (∏ j,weight b (z j)) * Real.exp (s*∑ j,spin (ε j)*spin (z j))

lemma siteMoment (b s : ℝ) (ε : Bool) :
    (∑ z : Bool,weight b z*Real.exp (s*(spin ε*spin z)))=
      Real.cosh s+b*spin ε*Real.sinh s := by
  rw [Fintype.sum_bool]
  cases ε <;> simp [spin,weight,Real.cosh_eq,Real.sinh_eq] <;> ring

theorem bathMoment_factor {J : Type*} [Fintype J] [DecidableEq J] (ε : J→Bool) (b s : ℝ) :
    bathMoment ε b s=∏ j,(Real.cosh s+b*spin (ε j)*Real.sinh s) := by
  unfold bathMoment
  simp_rw [Finset.mul_sum,Real.exp_sum,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : J) (z : Bool) => weight b z * Real.exp (s*(spin (ε j)*spin z)))]
  simp_rw [siteMoment]

/-- Balanced signs, indexed as a positive/negative pair for each site
of I, give the exact finite-temperature moment in the source. -/
theorem balancedMoment_exact (I : Type*) [Fintype I] [DecidableEq I] (b s : ℝ) :
    bathMoment (J:=I×Bool) Prod.snd b s=
      (Real.cosh s ^ 2-b^2*Real.sinh s ^ 2)^Fintype.card I := by
  rw [bathMoment_factor,Fintype.prod_prod_type]
  calc
    _ = ∏ _i : I,(Real.cosh s ^ 2-b^2*Real.sinh s ^ 2) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Fintype.prod_bool]
      simp only [spin,if_false,if_true,Bool.false_eq_true,mul_one,mul_neg]
      ring
    _ = _ := by simp

theorem balancedMoment_bounds (I : Type*) [Fintype I] [DecidableEq I] {b : ℝ} (hb : |b|≤1) (s : ℝ) :
    1≤bathMoment (J:=I×Bool) Prod.snd b s ∧
      bathMoment (J:=I×Bool) Prod.snd b s≤Real.exp ((Fintype.card (I×Bool):ℝ)*s^2/2) := by
  rw [balancedMoment_exact]
  have hb' := (sq_le_sq₀ (abs_nonneg b) zero_le_one).mpr hb
  rw [sq_abs,one_pow] at hb'
  have hc : 1≤Real.cosh s^2-b^2*Real.sinh s^2 := by
    nlinarith only [Real.cosh_sq_sub_sinh_sq s, mul_le_mul_of_nonneg_right hb' (sq_nonneg (Real.sinh s))]
  refine ⟨one_le_pow₀ hc,?_⟩
  have hh := pow_le_pow_left₀ (Real.cosh_pos s).le (Real.cosh_le_exp_half_sq s) 2
  have hupper : Real.cosh s^2-b^2*Real.sinh s^2≤Real.exp (s^2) := by
    rw [← Real.exp_nat_mul] at hh
    exact (sub_le_self _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans
      (hh.trans_eq (congrArg Real.exp (by ring)))
  refine (pow_le_pow_left₀ (zero_le_one.trans hc) hupper _).trans_eq ?_
  rw [← Real.exp_nat_mul,Fintype.card_prod,Fintype.card_bool]
  push_cast
  congr 1
  ring

#print axioms hiddenPhase_factor
#print axioms hiddenPhase_dephasing
#print axioms balancedMoment_exact
#print axioms balancedMoment_bounds
end
end FixedFractionBell
