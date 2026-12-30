import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring

open Filter Asymptotics
open scoped Topology
namespace FastScramblers
noncomputable section

/-- A common upper bound on the grid's Chebyshev budget. The factor
four covers the initial and final trace/entropy tests; the other
factors count the cuts, input net and time net at mesh n⁻⁵, and use
the worst of the two variance bounds at deviation n⁻². -/
def reservoirGridVarianceBudget (n d : ℕ) (T : ℝ) : ℝ :=
  4*(2:ℝ)^(n+2)*(1+2*(n:ℝ)^5)^(2*d^2)*(1+T*(n:ℝ)^5)*
    (64000*(1+(n:ℝ)*Real.log (d:ℝ))^2)*(n:ℝ)^4/(d:ℝ)^(n+1)

def gridBudgetLogMajorant (x : ℝ) : ℝ :=
  Real.log 4+3*Real.log 2+Real.log 64000+12*(Real.log x)^3+14*Real.log x

lemma gridBudgetLogMajorant_littleO :
    gridBudgetLogMajorant =o[atTop] (id : ℝ → ℝ) := by
  have h₀ := isLittleO_const_id_atTop (Real.log 4+3*Real.log 2+Real.log 64000)
  have h₁ := (Real.isLittleO_pow_log_id_atTop (n := 3)).const_mul_left (12:ℝ)
  have h₂ := Real.isLittleO_log_id_atTop.const_mul_left (14:ℝ)
  exact (h₀.add h₁).add h₂

lemma gridVarianceBudget_pos {n d : ℕ} {T : ℝ} (hn : 0<n) (hd : 4≤d) (hT : 0≤T) :
    0<reservoirGridVarianceBudget n d T := by
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hd₁ : 1≤(d:ℝ) := by exact_mod_cast (show 1≤d by omega)
  have hlog : 0≤Real.log (d:ℝ) := Real.log_nonneg hd₁
  unfold reservoirGridVarianceBudget
  positivity

/-- The log grid budget is at most a polylogarithmic term minus
n log 2, uniformly for 4≤d≤log n and 0≤T≤n. -/
lemma log_gridVarianceBudget_le {n d : ℕ} {T : ℝ}
    (hn : 3≤n) (hd : 4≤d) (hD : (d:ℝ)≤Real.log (n:ℝ))
    (hT : 0≤T) (hTx : T≤(n:ℝ)) :
    Real.log (reservoirGridVarianceBudget n d T) ≤
      gridBudgetLogMajorant (n:ℝ)-(n:ℝ)*Real.log 2 := by
  let x : ℝ := n
  let z : ℝ := d
  have hx₃ : 3≤x := by unfold x; exact_mod_cast hn
  have hx : 0<x := by linarith
  have hx₁ : 1≤x := by linarith
  have hz₄ : 4≤z := by unfold z; exact_mod_cast hd
  have hz : 0<z := by linarith
  have hz₁ : 1≤z := by linarith
  have hlx : 0≤Real.log x := Real.log_nonneg hx₁
  have hlz : 0≤Real.log z := Real.log_nonneg hz₁
  have hlogx_le : Real.log x≤x := by linarith [Real.log_le_sub_one_of_pos hx]
  have hp5 : 1≤x^5 := one_le_pow₀ hx₁
  have hp6 : 1≤x^6 := one_le_pow₀ hx₁
  have hp2 : 1≤x^2 := one_le_pow₀ hx₁
  have hA : Real.log (1+2*x^5) ≤ 6*Real.log x := by
    calc
      _ ≤ Real.log (3*x^5) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 3+5*Real.log x := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ hx.ne'),Real.log_pow]
        norm_num
      _ ≤ _ := by linarith [Real.log_le_log (by norm_num : (0:ℝ)<3) hx₃]
  have hA₀ : 0≤Real.log (1+2*x^5) := Real.log_nonneg (by linarith)
  have hA' : ((2*d^2:ℕ):ℝ)*Real.log (1+2*x^5) ≤ 12*(Real.log x)^3 := by
    have hzsq : z^2≤(Real.log x)^2 := (sq_le_sq₀ hz.le hlx).mpr hD
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    change (2*z^2)*Real.log (1+2*x^5)≤_
    calc
      _ ≤ (2*(Real.log x)^2)*(6*Real.log x) :=
        mul_le_mul (by linarith) hA hA₀ (by positivity)
      _ = _ := by ring
  have htime : Real.log (1+T*x^5)≤Real.log 2+6*Real.log x := by
    have hmul : T*x^5≤x^6 := by
      rw [show (6:ℕ)=1+5 by decide,pow_add,pow_one]
      exact mul_le_mul_of_nonneg_right hTx (by positivity)
    calc
      _ ≤ Real.log (2*x^6) := Real.log_le_log (by positivity) (by linarith)
      _ = _ := by rw [Real.log_mul (by norm_num) (pow_ne_zero _ hx.ne'),Real.log_pow]; norm_num
  have hcut : Real.log (1+x*Real.log z)≤Real.log 2+2*Real.log x := by
    have hln : Real.log z≤Real.log x := Real.log_le_log hz (hD.trans hlogx_le)
    have hmul : x*Real.log z≤x^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (hln.trans hlogx_le) hx.le
    calc
      _ ≤ Real.log (2*x^2) := Real.log_le_log (by positivity) (by linarith)
      _ = _ := by rw [Real.log_mul (by norm_num) (pow_ne_zero _ hx.ne'),Real.log_pow]; norm_num
  have hden : 2*Real.log 2≤Real.log z := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<4) hz₄
    rwa [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at h
  have hfden := mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg (α := ℝ) (n+1))
  have hlog :
      Real.log (reservoirGridVarianceBudget n d T) =
        Real.log 4+(n+2:ℕ)*Real.log 2+((2*d^2:ℕ):ℝ)*Real.log (1+2*x^5)+
        Real.log (1+T*x^5)+Real.log 64000+2*Real.log (1+x*Real.log z)+4*Real.log x-
        (n+1:ℕ)*Real.log z := by
    unfold reservoirGridVarianceBudget
    change Real.log
      (4*2^(n+2)*(1+2*x^5)^(2*d^2)*(1+T*x^5)*(64000*(1+x*Real.log z)^2)*x^4/z^(n+1)) = _
    simp (disch := positivity) only [Real.log_div,Real.log_mul,Real.log_pow,Nat.cast_ofNat]
    ring
  rw [hlog]
  unfold gridBudgetLogMajorant
  change _ ≤ _ - x*Real.log 2
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hfden ⊢
  change (x+1)*(2*Real.log 2)≤(x+1)*Real.log z at hfden
  change Real.log 4+(x+2)*Real.log 2+((2*d^2:ℕ):ℝ)*Real.log (1+2*x^5)+
    Real.log (1+T*x^5)+Real.log 64000+2*Real.log (1+x*Real.log z)+4*Real.log x-
    (x+1)*Real.log z ≤ _
  linarith only [hA',htime,hcut,hfden]

/-- Inverse-dimension variance suffices for the physical grid counts.
This closes the numerical union bound whenever the eventual
dimension and time inequalities hold. -/
theorem gridVarianceBudget_eventually_lt_one (d : ℕ → ℕ) (T : ℕ → ℝ)
    (hd : ∀ᶠ n in atTop,4≤d n ∧ (d n:ℝ)≤Real.log (n:ℝ))
    (ht : ∀ᶠ n in atTop,0≤T n ∧ T n≤(n:ℝ)) :
    ∀ᶠ n in atTop,reservoirGridVarianceBudget n (d n) (T n)<1 := by
  have hl₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hO := gridBudgetLogMajorant_littleO.def (show 0<Real.log 2/2 by positivity)
  have hO' := tendsto_natCast_atTop_atTop.eventually hO
  filter_upwards [hd,ht,hO',eventually_ge_atTop (3:ℕ)] with n hnd hnt hsmall hn
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : gridBudgetLogMajorant (n:ℝ) < (n:ℝ)*Real.log 2 := by
    have hh := (Real.le_norm_self _).trans hsmall
    rw [id_eq,Real.norm_of_nonneg hn'.le] at hh
    have hp := mul_pos hn' hl₂
    linarith only [hh,hp]
  have hpos := gridVarianceBudget_pos (by omega : 0<n) hnd.1 hnt.1
  apply (Real.log_lt_log_iff hpos zero_lt_one).mp
  rw [Real.log_one]
  exact (log_gridVarianceBudget_le hn hnd.1 hnd.2 hnt.1 hnt.2).trans_lt (sub_neg.mpr hlt)

theorem gridVarianceBudget_fixed (d : ℕ) (hd : 4≤d) (T : ℝ) (hT : 0≤T) :
    ∀ᶠ n in atTop,reservoirGridVarianceBudget n d T<1 := by
  apply gridVarianceBudget_eventually_lt_one (fun _ => d) (fun _ => T)
  · exact (((Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (d:ℝ)).mono
      (fun _ h => ⟨hd,h⟩)
  · exact (tendsto_natCast_atTop_atTop.eventually_ge_atTop T).mono (fun _ h => ⟨hT,h⟩)

def growingScramblingDimension (n : ℕ) : ℕ := 2*⌈Real.log (n:ℝ) ^ (1/32:ℝ)⌉₊
def growingScramblingTime (n : ℕ) : ℝ := Real.sqrt (Real.log (n:ℝ))

theorem gridVarianceBudget_growing :
    ∀ᶠ n in atTop,reservoirGridVarianceBudget n (growingScramblingDimension n) (growingScramblingTime n)<1 := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hlarge := hlog.eventually_ge_atTop (16:ℝ)
  apply gridVarianceBudget_eventually_lt_one growingScramblingDimension growingScramblingTime
  · have hg := (tendsto_rpow_atTop (by norm_num : 0<(1/32:ℝ))).comp hlog
    have hg' := hg.eventually_ge_atTop (2:ℝ)
    filter_upwards [hlarge,hg'] with n hn hg₂
    change (2:ℝ)≤Real.log (n:ℝ)^(1/32:ℝ) at hg₂
    let x := Real.log (n:ℝ)
    have hx : 16≤x := hn
    have hx₁ : 1≤x := by linarith
    have hh : 2≤⌈x^(1/32:ℝ)⌉₊ := by
      exact_mod_cast hg₂.trans (Nat.le_ceil _)
    have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith : 0≤x) (1/32:ℝ))
    have hpow : x^(1/32:ℝ)≤Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
    have hs : 4≤Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by norm_num; exact hx)
    have hsq : (Real.sqrt x)^2=x := Real.sq_sqrt (by linarith)
    have hc : 2*(Real.sqrt x+1)≤x := by nlinarith only [hs,hsq,sq_nonneg (Real.sqrt x-4)]
    constructor
    · change 4≤2*⌈x^(1/32:ℝ)⌉₊
      omega
    · unfold growingScramblingDimension
      push_cast
      change 2*(⌈x^(1/32:ℝ)⌉₊:ℝ)≤x
      linarith only [hceil,hpow,hc]
  · filter_upwards [hlarge,eventually_ge_atTop (1:ℕ)] with n hn hn₁
    change 16≤Real.log (n:ℝ) at hn
    have hx : (1:ℝ)≤n := by exact_mod_cast hn₁
    have hlog' : 0≤Real.log (n:ℝ) := by linarith
    have hh := Real.log_le_sub_one_of_pos (by linarith : 0<(n:ℝ))
    refine ⟨Real.sqrt_nonneg _,Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩⟩
    nlinarith only [hh,hx,sq_nonneg ((n:ℝ)-1)]

#print axioms gridVarianceBudget_eventually_lt_one
#print axioms gridVarianceBudget_fixed
#print axioms gridVarianceBudget_growing

end
end FastScramblers
