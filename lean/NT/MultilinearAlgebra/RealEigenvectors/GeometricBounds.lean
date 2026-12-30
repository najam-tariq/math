import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr

open Filter Set
open scoped BigOperators Topology

namespace Qi.RealConstruction

section JetBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A constant bounds all derivatives through order two on a compact set. -/
theorem compact_derivative_bound {s : Set E} (hs : IsCompact s) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x ∈ s, ∀ k ≤ 2, ‖iteratedFDeriv ℝ k f x‖ ≤ A := by
  have ex (k : ℕ) (hk : k ≤ 2) :
      ∃ B : ℝ, ∀ x ∈ s, ‖iteratedFDeriv ℝ k f x‖ ≤ B :=
    hs.exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (by exact_mod_cast hk)).continuousOn
  obtain ⟨a₀,h₀⟩ := ex 0 (by decide)
  obtain ⟨a₁,h₁⟩ := ex 1 (by decide)
  obtain ⟨a₂,h₂⟩ := ex 2 (by decide)
  refine ⟨max 1 (max a₀ (max a₁ a₂)),le_max_left _ _,?_⟩
  intro x hx k hk
  interval_cases k
  · exact (h₀ x hx).trans (le_max_of_le_right (le_max_left _ _))
  · exact (h₁ x hx).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  · exact (h₂ x hx).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

theorem iterated_power_real_bound {a ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (ha : |a| ≤ ρ) {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ 2) :
    ‖iteratedFDeriv ℝ j (fun t : ℝ => t^n) a‖ ≤ (n:ℝ)^2*ρ^(n-2) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_pow,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_pow]
  have hc : (n.descFactorial j : ℝ) ≤ (n:ℝ)^j := by
    exact_mod_cast n.descFactorial_le_pow j
  have h₁ : (n:ℝ)^j ≤ (n:ℝ)^2 := by
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) hj
  have h₂ : |a|^(n-j) ≤ ρ^(n-2) := by
    exact (pow_le_pow_left₀ (abs_nonneg _) ha _).trans
      (pow_le_pow_of_le_one hρ₀ hρ₁ (Nat.sub_le_sub_left hj n))
  exact mul_le_mul (hc.trans h₁) h₂ (pow_nonneg (abs_nonneg _) _) (by positivity)

/-- C² control of the exact geometric remainder on a compact set. -/
theorem compact_geometric_remainder {s : Set E} (hs : IsCompact s) {f b : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hb : ContDiff ℝ 2 b) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hρ : ∀ x ∈ s, |b x| ≤ ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 2 ≤ n → ∀ x ∈ s, ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k (fun y => f y*(b y)^n) x‖ ≤ K*(n:ℝ)^2*ρ^(n-2) := by
  obtain ⟨A,hA,ha⟩ := compact_derivative_bound hs hf
  obtain ⟨D,hD,hd⟩ := compact_derivative_bound hs hb
  let K := 8*A*D^2
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro n hn x hx k hk
  let R := (n:ℝ)^2*ρ^(n-2)
  have hRn : 0 ≤ R := by dsimp [R]; positivity
  have hpow : ContDiff ℝ 2 (fun t : ℝ => t^n) := contDiff_id.pow n
  have hcomp (j : ℕ) (hj : j ≤ 2) :
      ‖iteratedFDeriv ℝ j (fun y : E => (b y)^n) x‖ ≤ 2*D^2*R := by
    have hR (r : ℕ) (hr : r ≤ j) :
        ‖iteratedFDeriv ℝ r (fun t : ℝ => t^n) (b x)‖ ≤ R :=
      iterated_power_real_bound hρ₀ hρ₁ (hρ x hx) hn (hr.trans hj)
    have hD' (r : ℕ) (h0 : 1 ≤ r) (hr : r ≤ j) :
        ‖iteratedFDeriv ℝ r b x‖ ≤ D^r :=
      (hd x hx r (hr.trans hj)).trans (by simpa using pow_le_pow_right₀ hD h0)
    have hc : ‖iteratedFDeriv ℝ j (fun y : E => (b y)^n) x‖ ≤ (j.factorial:ℝ)*R*D^j :=
      norm_iteratedFDeriv_comp_le hpow hb (by exact_mod_cast hj) x hR hD'
    apply hc.trans
    have hfac : (j.factorial:ℝ) ≤ 2 := by interval_cases j <;> norm_num [Nat.factorial]
    have hD2 := pow_le_pow_right₀ hD hj
    calc
      _ ≤ 2*R*D^2 := by gcongr
      _ = _ := by ring
  have hprod := norm_iteratedFDeriv_mul_le hf (hpow.comp hb) x
    (n := k) (show (k:WithTop ℕ∞) ≤ 2 by exact_mod_cast hk)
  apply hprod.trans
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*A*(2*D^2*R) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      gcongr
      · exact ha x hx i (hi'.trans hk)
      · exact hcomp (k-i) ((Nat.sub_le _ _).trans hk)
    _ = (2:ℝ)^k*A*(2*D^2*R) := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      norm_num
    _ ≤ K*(n:ℝ)^2*ρ^(n-2) := by
      have h2 : (2:ℝ)^k ≤ 4 := by interval_cases k <;> norm_num
      calc
        _ ≤ 4*A*(2*D^2*R) := by gcongr
        _ = _ := by dsimp [K,R]; ring

end JetBounds

theorem tendsto_nat_sqrt_atTop : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.2 fun n => (eventually_ge_atTop (n^2)).mono fun _ hm => Nat.le_sqrt'.mpr hm

/-- Polynomial losses in m do not spoil the geometric truncation rate in floor sqrt m. -/
theorem tendsto_sqrt_geometric {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (p : ℕ) :
    Tendsto (fun m : ℕ => (m:ℝ)^p*((m.sqrt:ℝ)+1)^2*ρ^(m.sqrt+1-2)) atTop (𝓝 0) := by
  let q := 2*p+2
  have hshift :
      Tendsto (fun d : ℕ => ((d:ℝ)+1)^q*ρ^(d+1)) atTop (𝓝 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_lt_one q hρ0.le hρ1).comp
      (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def,Nat.cast_add] using h
  have hupper :
      Tendsto (fun m : ℕ => (((m.sqrt:ℝ)+1)^q*ρ^(m.sqrt+1))/ρ^2) atTop (𝓝 0) := by
    simpa using (hshift.comp tendsto_nat_sqrt_atTop).div_const (ρ^2)
  refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ hupper
  filter_upwards [tendsto_nat_sqrt_atTop.eventually_ge_atTop 1] with m hm
  have hm' : (m:ℝ) ≤ ((m.sqrt:ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' m).le
  have he : ρ^(m.sqrt+1) = ρ^(m.sqrt+1-2)*ρ^2 := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [he,← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ hρ0.ne')]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ0.le _)
  calc
    _ ≤ (((m.sqrt:ℝ)+1)^2)^p*((m.sqrt:ℝ)+1)^2 := by gcongr
    _ = _ := by rw [← pow_mul,← pow_add]

/-- Off-box monomial rate, allowing any fixed degree and growth constants.
The term subtracted from m includes the two possible derivatives. -/
theorem tendsto_off_box_rate {B r : ℝ} (hB : 0 < B) (hr0 : 0 < r) (hr1 : r < 1)
    (A D p : ℕ) :
    Tendsto (fun m : ℕ => (m:ℝ)^p*B^(m.sqrt+1)*r^(m-(A+D*m.sqrt)-2)) atTop (𝓝 0) := by
  have hBpow : Tendsto (fun q : ℕ => B*r^q) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul B
  obtain ⟨q,hq⟩ := (hBpow.eventually_lt_const (by norm_num : (0:ℝ) < 1)).exists
  let t := B*r^q
  have ht : 0 < t := by dsimp [t]; positivity
  have hshift :
      Tendsto (fun d : ℕ => ((d:ℝ)+1)^(2*p)*t^(d+1)) atTop (𝓝 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_lt_one (2*p) ht.le hq).comp
      (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def,Nat.cast_add] using h
  refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_
    (hshift.comp tendsto_nat_sqrt_atTop)
  filter_upwards [tendsto_nat_sqrt_atTop.eventually_ge_atTop (max (A+q+2) (D+q+1))]
      with m hm
  let d := m.sqrt
  have hA : A+q+2 ≤ d := (le_max_left _ _).trans hm
  have hD : D+q+1 ≤ d := (le_max_right _ _).trans hm
  have h₂ : q*(d+1) ≤ m-(A+D*d)-2 := by
    have hprod := Nat.mul_le_mul_right d hD
    have hsq := Nat.sqrt_le m
    change d*d ≤ m at hsq
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at hprod
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hm' : (m:ℝ) ≤ ((d:ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' m).le
  have hdec : r^(m-(A+D*d)-2) ≤ r^(q*(d+1)) :=
    pow_le_pow_of_le_one hr0.le hr1.le h₂
  change (m:ℝ)^p*B^(d+1)*r^(m-(A+D*d)-2) ≤ ((d:ℝ)+1)^(2*p)*t^(d+1)
  calc
    _ ≤ (((d:ℝ)+1)^2)^p*B^(d+1)*r^(q*(d+1)) := by gcongr
    _ = _ := by simp only [t,pow_mul,mul_pow]; ring

#print axioms compact_geometric_remainder
#print axioms tendsto_sqrt_geometric
#print axioms tendsto_off_box_rate

end Qi.RealConstruction
