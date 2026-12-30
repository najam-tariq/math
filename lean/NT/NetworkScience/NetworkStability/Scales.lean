import NT.NetworkScience.NetworkStability.Placement
import NT.NetworkScience.NetworkStability.Stability
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace May

open Finset Set Filter MeasureTheory
open scoped BigOperators NNReal ENNReal Topology

noncomputable section

inductive Placement where
  | independent
  | exactTotal
  | exactRows

def unstructuredLaw (mode : Placement) (n d : ℕ) (hn : 1<n) (hd : d<n) :
    MaskLaw (Fin n) :=
  match mode with
  | .independent => bernoulliLaw (connectance n d) (connectance_nonneg n d) (connectance_le_one hn hd)
  | .exactTotal => fixedLaw d (by simpa using hd)
  | .exactRows => independentRows d (by simpa using hd)

theorem unstructuredLaw_cycle (mode : Placement) {n d : ℕ} (hn : 1<n)
    (hd : d<n) (hpos : 1≤d) :
    cycleInclusion (unstructuredLaw mode n d hn hd) (connectance n d) := by
  cases mode
  · exact bernoulli_cycle _ (connectance_nonneg n d) (connectance_le_one hn hd)
  · simpa using exact_count_cycle (ι:=Fin n) d (by simpa using hd)
  · simpa using rows_cycle (ι:=Fin n) d (by simpa using hd) hpos

abbrev varianceOf (s : ℝ) : ℝ≥0 := ⟨s^2,sq_nonneg _⟩

def stableProbability (mode : Placement) (n d : ℕ) (hn : 1<n) (hd : d<n) (s : ℝ) : ℝ :=
  probability (unstructuredLaw mode n d hn hd) (varianceOf s) Stable

theorem weighted_measurable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Links ι) :
    Measurable (fun x : WeightSample ι => (show ι→ι→ℝ from weighted S x)) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  unfold weighted
  split
  · exact measurable_pi_apply _
  · exact measurable_const

theorem stable_prob_complement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : MaskLaw ι) (v : ℝ≥0) :
    probability L v Stable + probability L v (fun B=>¬Stable B)=1 := by
  unfold probability
  rw [←sum_add_distrib]
  have h (S : Links ι) :
      (gaussianWeights v).real {x | Stable (weighted S x)} +
        (gaussianWeights v).real {x | ¬ Stable (weighted S x)}=1 := by
    have hM : MeasurableSet {x : WeightSample ι | Stable (weighted S x)} :=
      stable_measurable.preimage (weighted_measurable S)
    have hh := measureReal_add_measureReal_compl (μ:=gaussianWeights (ι:=ι) v) hM
    simpa only [probReal_univ] using hh
  simp_rw [←mul_add,h,mul_one,L.total]

theorem probability_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : MaskLaw ι) (v : ℝ≥0) (e : Interactions ι→Prop) : probability L v e≤1 := by
  unfold probability
  calc
    _ ≤ ∑ S, L.mass S*1 :=
      sum_le_sum (fun S _=>mul_le_mul_of_nonneg_left measureReal_le_one (L.nonneg S))
    _ = 1 := by simp [L.total]

def balanceScale (n d : ℕ) (s : ℝ) : ℝ :=
  Real.sqrt ((n:ℝ)*connectance n d*s^2)

theorem balance_sq {n d : ℕ} (hn : 1<n) (s : ℝ) :
    balanceScale n d s^2=((n:ℝ)/(n-1:ℝ))*((d:ℝ)*s^2) := by
  unfold balanceScale
  rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (by positivity) (connectance_nonneg n d)) (sq_nonneg _)),
    connectance,Nat.cast_sub (by omega : 1≤n)]
  norm_num
  ring

theorem balance_pos {n d : ℕ} (hn : 1<n) (hd : 1≤d) {s : ℝ} (hs : 0<s) :
    0<balanceScale n d s := by
  unfold balanceScale connectance
  apply Real.sqrt_pos.2
  have hN : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hD : (0:ℝ)<(d:ℝ) := by exact_mod_cast hd
  have hN' : (0:ℝ)<((n-1:ℕ):ℝ) := by exact_mod_cast (show 0<n-1 by omega)
  positivity

theorem stableProbability_lower (mode : Placement) {n d : ℕ} (hn : 1<n) (hd : d<n)
    (hpos : 1≤d) {s : ℝ} (hs : 0<s) (hsmall : balanceScale n d s<1) :
    1-(balanceScale n d s)^2/(1-balanceScale n d s) ≤ stableProbability mode n d hn hd s := by
  let L := unstructuredLaw mode n d hn hd
  have hEq : (balanceScale n d s)^2 =
      (Fintype.card (Fin n):ℝ)*connectance n d*(varianceOf s:ℝ) := by
    unfold balanceScale varianceOf
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (by positivity) (connectance_nonneg n d)) (sq_nonneg _))]
    simp
  have h := unstructured_bound L (varianceOf s) (connectance_nonneg n d)
    (unstructuredLaw_cycle mode hn hd hpos) (balance_pos hn hpos hs) hsmall hEq
  have hc := stable_prob_complement L (varianceOf s)
  change _≤probability L (varianceOf s) Stable
  linarith

/-- d^(-3/4), expressed using square roots to make the bounds rational. -/
def mainSigma (d : ℕ) : ℝ := (Real.sqrt d*Real.sqrt (Real.sqrt d))⁻¹

def secondSigma (d : ℕ) : ℝ := 1/(4*Real.sqrt d)

theorem mainSigma_pos {d : ℕ} (hd : 0<d) : 0<mainSigma d := by
  have h : 0<(d:ℝ) := by exact_mod_cast hd
  unfold mainSigma
  positivity

theorem secondSigma_pos {d : ℕ} (hd : 0<d) : 0<secondSigma d := by
  have h : 0<(d:ℝ) := by exact_mod_cast hd
  unfold secondSigma
  positivity

theorem mainSigma_sq {d : ℕ} (hd : 0<d) :
    (d:ℝ)*(mainSigma d)^2=(Real.sqrt d)⁻¹ := by
  have h : 0<(d:ℝ) := by exact_mod_cast hd
  have hs : 0<Real.sqrt (d:ℝ) := by positivity
  unfold mainSigma
  rw [inv_pow,mul_pow,Real.sq_sqrt h.le,Real.sq_sqrt hs.le,mul_inv_rev,←mul_assoc]
  field_simp [h.ne',hs.ne']

theorem secondSigma_sq {d : ℕ} (hd : 0<d) :
    (d:ℝ)*(secondSigma d)^2=1/16 := by
  have h : 0<(d:ℝ) := by exact_mod_cast hd
  have hs : 0<Real.sqrt (d:ℝ) := by positivity
  unfold secondSigma
  rw [div_pow,mul_pow,Real.sq_sqrt h.le]
  field_simp [h.ne']
  norm_num

theorem second_balance_le {n d : ℕ} (hn : 16≤n) (hd : 0<d) :
    balanceScale n d (secondSigma d)^2 ≤ 1/15 := by
  rw [balance_sq (by omega),secondSigma_sq hd]
  have hN : 0<(n-1:ℝ) := by
    have hf : (16:ℝ)≤n := by exact_mod_cast hn
    linarith
  have h : (n:ℝ)/(n-1:ℝ)≤16/15 := by
    apply (div_le_iff₀ hN).mpr
    have hh : (16:ℝ)≤n := by exact_mod_cast hn
    linarith
  linarith

theorem fixed_fraction_stable (mode : Placement) {n d : ℕ} (hn : 16≤n)
    (hd : d<n) (hpos : 1≤d) :
    (909/1000:ℝ) < stableProbability mode n d (by omega) hd (secondSigma d) := by
  let a := balanceScale n d (secondSigma d)
  have ha := second_balance_le (n:=n) hn (by omega : 0<d)
  have hsmall : a<13/50 := by
    by_contra! hn'
    have hh := (sq_le_sq₀ (by norm_num : (0:ℝ)≤13/50) (by linarith : 0≤a)).mpr hn'
    change a^2≤1/15 at ha
    linarith only [ha,hh]
  have hb : a^2/(1-a) < 91/1000 := by
    apply (div_lt_iff₀ (by linarith)).mpr
    change a^2≤1/15 at ha
    linarith only [ha,hsmall]
  have hc := stableProbability_lower mode (by omega : 1<n) hd hpos
    (secondSigma_pos (by omega : 0<d)) (show a<1 by linarith)
  change 1-a^2/(1-a) ≤ _ at hc
  linarith

theorem main_balance_le {n d : ℕ} (hn : 1<n) (hd : 0<d) :
    (balanceScale n d (mainSigma d))^2 ≤ 2*(Real.sqrt d)⁻¹ := by
  rw [balance_sq hn,mainSigma_sq hd]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hN : (2:ℝ)≤n := by exact_mod_cast hn
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

theorem main_stable_loss (mode : Placement) {n d : ℕ} (hn : 1<n) (hd : d<n) (hbig : 64≤d) :
    1-4*(Real.sqrt d)⁻¹ ≤ stableProbability mode n d hn hd (mainSigma d) := by
  let a := balanceScale n d (mainSigma d)
  have hB : a^2≤2*(Real.sqrt d)⁻¹ := main_balance_le hn (by omega)
  have hroot : (8:ℝ)≤Real.sqrt (d:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by
    exact_mod_cast hbig)
  have hI : (Real.sqrt (d:ℝ))⁻¹≤1/8 := by rw [←one_div]; exact one_div_le_one_div_of_le (by norm_num) hroot
  have ha : a≤1/2 := by
    by_contra! h
    have hh := (sq_lt_sq₀ (by norm_num : (0:ℝ)≤1/2) (by linarith : 0≤a)).mpr h
    linarith only [hB,hI,hh]
  have hb : a^2/(1-a)≤4*(Real.sqrt d)⁻¹ := by
    calc
      _ ≤ a^2/(1/2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
      _ ≤ _ := by linarith only [hB]
  have hc := stableProbability_lower mode hn hd (by omega : 1≤d) (mainSigma_pos (by omega : 0<d))
    (show a<1 by linarith)
  change 1-a^2/(1-a)≤_ at hc
  linarith

#print axioms main_stable_loss
#print axioms fixed_fraction_stable
end
end May
