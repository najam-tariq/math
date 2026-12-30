import NT.QuantumInformation.BellInjection.PhysicalMixedState
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset
open scoped Classical BigOperators
namespace FastScramblers
noncomputable section

variable {J : Type*} [Fintype J]

lemma real_bath_exp_mean (m : ℕ) [NeZero m] (t : ℝ) :
    (∑ σ : BathBasis J m,Real.exp (t*bathField σ))/((2*m:ℕ):ℝ)^Fintype.card J =
      (Real.cosh t)^Fintype.card J := by
  apply Complex.ofReal_injective
  push_cast
  simpa only [bathExponentialAverage,Finset.sum_div,Nat.cast_mul,Nat.cast_ofNat] using bath_exponential_factor (J := J) m (t:ℂ)

variable (d : ℕ) [NeZero d]

abbrev EnergyLabel (d : ℕ) (J : Type*) (m : ℕ) := BellLabel d × BathBasis J m

def spectralEnergy (m : ℕ) (g : ℝ) (u : EnergyLabel d J m) : ℝ :=
  g*bellEnergy d u.1*bathField u.2

def uniformMean {X : Type*} [Fintype X] (f : X→ℝ) : ℝ :=
  (∑ u,f u)/(Fintype.card X:ℝ)

lemma uniformMean_const {X : Type*} [Fintype X] [Nonempty X] (c : ℝ) :
    uniformMean (fun _ : X => c)=c := by
  unfold uniformMean
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

lemma uniformMean_mono {X : Type*} [Fintype X] {f g : X→ℝ} (h : ∀ x,f x ≤ g x) :
    uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

def energyMoment (m : ℕ) (g t : ℝ) : ℝ :=
  uniformMean (fun u : EnergyLabel d J m => Real.exp (t*spectralEnergy d m g u))

lemma energyMoment_cosh (m : ℕ) [NeZero m] (g t : ℝ) :
    energyMoment d (J := J) m g t =
      uniformMean (fun u : BellLabel d => (Real.cosh (t*g*bellEnergy d u))^Fintype.card J) := by
  unfold energyMoment uniformMean
  rw [Fintype.card_prod,Fintype.card_fun,bathSite_card,Nat.cast_mul,Nat.cast_pow,Fintype.sum_prod_type,
    mul_comm (Fintype.card (BellLabel d):ℝ),div_mul_eq_div_div,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  change (∑ σ : BathBasis J m,Real.exp (t*spectralEnergy d m g (u,σ)))/
    ((2*m:ℕ):ℝ)^Fintype.card J=(Real.cosh (t*g*bellEnergy d u))^Fintype.card J
  rw [← real_bath_exp_mean (J := J) m (t*g*bellEnergy d u)]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  unfold spectralEnergy
  ring

lemma energyLabel_nonempty (m : ℕ) [NeZero m] : Nonempty (EnergyLabel d J m) :=
  ⟨((0,0),fun _ => (true,0))⟩

theorem energyMoment_bounds (m : ℕ) [NeZero m] (g t : ℝ) :
    1 ≤ energyMoment d (J := J) m g t ∧
      energyMoment d (J := J) m g t ≤ Real.exp ((Fintype.card J:ℝ)*t^2*g^2/2) := by
  rw [energyMoment_cosh]
  constructor
  · rw [← uniformMean_const (X := BellLabel d) 1]
    apply uniformMean_mono
    intro u
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1)
      (Real.one_le_cosh (t*g*bellEnergy d u)) (Fintype.card J)
  · rw [← uniformMean_const (X := BellLabel d) (Real.exp _)]
    apply uniformMean_mono
    intro u
    have hk : (bellEnergy d u)^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (bellEnergy_abs_lt_one d u).le 2
    calc
      _ ≤ (Real.exp ((t*g*bellEnergy d u)^2/2))^Fintype.card J :=
        pow_le_pow_left₀ ((by linarith [Real.one_le_cosh (t*g*bellEnergy d u)]) :
          0 ≤ Real.cosh (t*g*bellEnergy d u)) (Real.cosh_le_exp_half_sq _) _
      _ = Real.exp ((Fintype.card J:ℝ)*((t*g*bellEnergy d u)^2/2)) :=
        (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hn : 0 ≤ (Fintype.card J:ℝ)*t^2*g^2 := by positivity
        have hh := mul_le_mul_of_nonneg_left hk hn
        nlinarith only [hh]

def gibbsRelativeWeight (m : ℕ) (g β : ℝ) (u : EnergyLabel d J m) : ℝ :=
  Real.exp (-β*spectralEnergy d m g u)/energyMoment d (J := J) m g (-β)

def gibbsDiagonalDistance (m : ℕ) (g β : ℝ) : ℝ :=
  uniformMean (fun u : EnergyLabel d J m => |gibbsRelativeWeight d m g β u-1|)

lemma uniformMean_abs_sq_le {X : Type*} [Fintype X] [Nonempty X] (f : X→ℝ) :
    (uniformMean (fun x => |f x|))^2 ≤ uniformMean (fun x => (f x)^2) := by
  let n : ℝ := Fintype.card X
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X)
    (fun x => |f x|) (fun _ => (1:ℝ))
  simp only [mul_one,sq_abs,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  change ((∑ x, |f x|)/n)^2 ≤ (∑ x,(f x)^2)/n
  rw [div_pow,div_le_iff₀ (sq_pos_of_pos hn)]
  calc
    _ ≤ (∑ x,(f x)^2)*n := h
    _ = _ := by field_simp [hn.ne']

lemma gibbsRelativeWeight_mean_sq (m : ℕ) [NeZero m] (g β : ℝ) :
    uniformMean (fun u : EnergyLabel d J m => (gibbsRelativeWeight d m g β u-1)^2) =
      energyMoment d (J := J) m g (-2*β)/(energyMoment d (J := J) m g (-β))^2-1 := by
  let X := EnergyLabel d J m
  let Z := energyMoment d (J := J) m g (-β)
  let v (u : X) := Real.exp (-β*spectralEnergy d m g u)
  let V := ∑ u,v u
  let V₂ := ∑ u,(v u)^2
  let n : ℝ := Fintype.card X
  letI : Nonempty X := energyLabel_nonempty d m
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hZ : 0 < Z := zero_lt_one.trans_le (energyMoment_bounds d (J := J) m g (-β)).1
  have hVol : Z=V/n := rfl
  have h₂ : energyMoment d (J := J) m g (-2*β)=V₂/n := by
    unfold energyMoment uniformMean V₂
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    unfold v
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  change ((∑ u : X,(v u/Z-1)^2)/n)=_
  calc
    _ = ((V₂/Z^2)-2*(V/Z)+n)/n := by
      congr 1
      have hh (u : X) : (v u/Z-1)^2=(v u)^2/Z^2-2*(v u/Z)+1 := by
        rw [← div_pow]
        ring
      simp_rw [hh,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,
        ←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one]
      rw [← Finset.sum_div]
    _ = _ := by
      rw [h₂]
      change ((V₂/Z^2)-2*(V/Z)+n)/n=V₂/n/Z^2-1
      rw [← show n*Z=V from by rw [hVol,← mul_div_assoc,mul_comm n,mul_div_cancel_right₀ _ hn.ne']]
      field_simp [hn.ne',hZ.ne']
      <;> ring

/-- The L1 distance of the exact commuting Gibbs weights to the
uniform weights, with the source bound at collective scale √n g. -/
theorem gibbsDiagonalDistance_le (m : ℕ) [NeZero m] (g β : ℝ) :
    gibbsDiagonalDistance d (J := J) m g β ≤ Real.sqrt (Real.exp (2*(Fintype.card J:ℝ)*β^2*g^2)-1) := by
  letI : Nonempty (EnergyLabel d J m) := energyLabel_nonempty d m
  have hZ := (energyMoment_bounds d (J := J) m g (-β)).1
  have hZ₂ := pow_le_pow_left₀ zero_le_one hZ 2
  have hM := energyMoment_bounds d (J := J) m g (-2*β)
  have hh := uniformMean_abs_sq_le (fun u : EnergyLabel d J m => gibbsRelativeWeight d m g β u-1)
  rw [gibbsRelativeWeight_mean_sq] at hh
  unfold gibbsDiagonalDistance
  have hA : 0≤uniformMean (fun u : EnergyLabel d J m => |gibbsRelativeWeight d m g β u-1|) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
  have hB := (Real.le_sqrt hA ((sq_nonneg _).trans hh)).mpr hh
  refine hB.trans (Real.sqrt_le_sqrt (sub_le_sub_right ?_ _))
  refine (div_le_self (zero_le_one.trans hM.1) (by simpa using hZ₂)).trans ?_
  refine hM.2.trans_eq (congrArg Real.exp ?_)
  ring

#print axioms energyMoment_bounds
#print axioms gibbsDiagonalDistance_le

end
end FastScramblers
