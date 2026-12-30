import NT.QuantumInformation.LocalRanks.SeparableVolumeLower

open Filter Finset MeasureTheory
open scoped ENNReal Topology
namespace SeparableVolume
noncomputable section

def powerTwoPartnerVolume (k b : ℕ) (hb : 0<b) : ℝ≥0∞ :=
  frameSepVolume (2^k*b-1) ((Fintype.equivFin (Fin (2^k)×Fin b)).trans (finCongr (by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      have h : 0<2^k*b := Nat.mul_pos (pow_pos (by decide : 0<(2:ℕ)) _) hb
      omega)))

theorem powerTwoPartner_volume_lower (k b : ℕ) (hb : 0<b) (hN : 5≤2^k*b) :
    ENNReal.ofReal (Real.exp (-((2^k*b:ℕ):ℝ)*(2+2*(k:ℝ)*Real.log 2))) ≤
      powerTwoPartnerVolume k b hb := by
  let d := (2:ℕ)^k
  let m := d*b-1
  letI : Nonempty (Fin d) := ⟨⟨0,pow_pos (by decide) _⟩⟩
  letI : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  have hM : 4≤m := by unfold m d; omega
  let e : Fin d×Fin b≃Fin (m+1) := (Fintype.equivFin _).trans (finCongr (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    change d*b=d*b-1+1
    have : 0<d*b := Nat.mul_pos (pow_pos (by decide : 0<(2:ℕ)) _) hb
    omega))
  have hl := frameSepVolume_lower (m:=m) (by omega) e (frameFinPow2 k)
  change (powerTwoPartnerVolume k b hb).toReal≥_ at hl
  simp only [Fintype.card_fin] at hl
  have hdp : 0<d := pow_pos (by decide : 0<(2:ℕ)) k
  have hs : 1≤(d:ℝ) := by exact_mod_cast hdp
  have hg := (real_lower_rate (d:ℝ) hs m hM).trans hl
  have ht : m+1=d*b := by
    unfold m
    have : 0<d*b := Nat.mul_pos (pow_pos (by decide : 0<(2:ℕ)) _) hb
    omega
  rw [ht] at hg
  have hlog : Real.log (d:ℝ)=(k:ℝ)*Real.log 2 := by unfold d; rw [Nat.cast_pow,Real.log_pow]; norm_num
  rw [hlog] at hg
  apply (ENNReal.ofReal_le_iff_le_toReal ?_).mpr
  · convert hg using 3 <;> ring
  · unfold powerTwoPartnerVolume frameSepVolume
    exact measure_ne_top _ _

def unevenSmall (k : ℕ) : ℕ := 2^k
def unevenLarge (k : ℕ) : ℕ := 2^(2*k^2-k)
def matchedBalanced (k : ℕ) : ℕ := 2^(k^2)

lemma uneven_total_eq (k : ℕ) :
    unevenSmall k*unevenLarge k=(matchedBalanced k)^2 := by
  unfold unevenSmall unevenLarge matchedBalanced
  have hk : k≤2*k^2 := by
    cases k with
    | zero => simp
    | succ k =>
      have h := Nat.mul_le_mul_left (k+1) (show 1≤k+1 by omega)
      rw [Nat.mul_one] at h
      rw [pow_two]
      omega
  rw [← pow_add,← pow_mul,Nat.add_sub_cancel' hk,mul_comm 2]

theorem unevenSmall_grows : Tendsto unevenSmall atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

theorem unevenLarge_grows : Tendsto unevenLarge atTop atTop := by
  have h : Tendsto (fun k : ℕ => 2*k^2-k) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro m
    refine ⟨m+1,fun k hk=>?_⟩
    have h₁ : k≤k^2 := by
      rw [pow_two]
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (show 1≤k by omega)
    omega
  exact (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))).comp h

/-- Even when both factors grow, exact matched total dimensions give
a larger separability volume for the uneven factorization. -/
theorem growing_uneven_vs_balanced (hconc : FiniteOrbitConcentration) :
    ∀ᶠ k : ℕ in atTop, ∃ (hd : 0<matchedBalanced k) (hb : 0<unevenLarge k),
      balancedSepVolume (matchedBalanced k) hd < powerTwoPartnerVolume k (unevenLarge k) hb := by
  have hmatched : Tendsto matchedBalanced atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))).comp (tendsto_pow_atTop (by decide))
  have hu := hmatched.eventually (balanced_volume_superexponential hconc)
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have kBound : ∀ᶠ k : ℕ in atTop, (k:ℝ)≥max 512 (512/Real.log 2) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (2:ℕ),hu,kBound] with k hk hu hkbig
  obtain ⟨hd,hu⟩ := hu
  have hb : 0<unevenLarge k := pow_pos (by decide) _
  let N := (matchedBalanced k)^2
  have hN : 5≤N := by
    unfold N matchedBalanced
    have hpow : 2≤k^2 := (show 2≤(2:ℕ)^2 by decide).trans (Nat.pow_le_pow_left hk 2)
    have h₁ : 4≤(2:ℕ)^(k^2) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hpow
    exact (by decide : 5≤4^2).trans (Nat.pow_le_pow_left h₁ 2)
  have hdim : 2^k*unevenLarge k=N := uneven_total_eq k
  have hlow := powerTwoPartner_volume_lower k (unevenLarge k) hb (hdim.symm ▸ hN)
  rw [hdim] at hlow
  refine ⟨hd,hb,hu.trans_lt (lt_of_lt_of_le ?_ hlow)⟩
  apply (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
  apply Real.exp_lt_exp.mpr
  change -(N:ℝ)*Real.log (N:ℝ)/256 < -(N:ℝ)*(2+2*(k:ℝ)*Real.log 2)
  have hNpos : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN : Real.log (N:ℝ)=2*(k:ℝ)^2*Real.log 2 := by
    unfold N matchedBalanced
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_pow,Real.log_pow,Nat.cast_pow]
    push_cast
    ring
  have hk₁ : (512:ℝ)≤k := (le_max_left _ _).trans hkbig
  have hk₂ : 512≤(k:ℝ)*Real.log 2 :=
    (div_le_iff₀ hl).mp ((le_max_right _ _).trans hkbig)
  have hk₃ : 1≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
  have hlarg : (2+2*(k:ℝ)*Real.log 2)*256<Real.log (N:ℝ) := by
    rw [hlogN]
    have he := mul_le_mul_of_nonneg_right hk₁ (show 0≤(k:ℝ)*Real.log 2 by positivity)
    nlinarith only [he,hk₂]
  nlinarith only [mul_lt_mul_of_pos_left hlarg hNpos]

#print axioms powerTwoPartner_volume_lower
#print axioms growing_uneven_vs_balanced
end
end SeparableVolume
