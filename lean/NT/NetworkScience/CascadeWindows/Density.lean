import Mathlib

open Set MeasureTheory
open scoped Topology

namespace Watts

/-- Only the restriction of this smooth function to the threshold interval
[0,1] is used as a density. -/
structure Law where
  density : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) density
  nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ density x
  total : (∫ t in (0 : ℝ)..1, density t) = 1

noncomputable def cut (k : ℕ) : ℝ := 1/(k : ℝ)

theorem cut_pos {k : ℕ} (hk : 0 < k) : 0 < cut k :=
  div_pos zero_lt_one (Nat.cast_pos.mpr hk)

theorem cut_antitone {k l : ℕ} (h : k ≤ l) (hk : 0 < k) : cut l ≤ cut k := by
  unfold cut
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr h)

theorem cut_strict {k l : ℕ} (h : k < l) (hk : 0 < k) : cut l < cut k := by
  unfold cut
  exact one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hk) (Nat.cast_lt.mpr h)

noncomputable def vulnerability (L : Law) (k : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..cut k, L.density t

theorem vulnerability_bounds (L : Law) {k : ℕ} (hk : 0 < k) :
    0 ≤ vulnerability L k ∧ vulnerability L k ≤ 1 := by
  have h := (cut_pos hk).le
  have hb : cut k ≤ 1 := by simpa [cut] using cut_antitone (show 1 ≤ k by omega) (by decide)
  unfold vulnerability
  constructor
  · exact intervalIntegral.integral_nonneg h
      (fun x hx => L.nonneg x ⟨hx.1,hx.2.trans hb⟩)
  · rw [← L.total]
    apply intervalIntegral.integral_mono_interval le_rfl h hb _ (L.smooth.continuous.intervalIntegrable 0 1)
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume) (s := Ioc (0 : ℝ) 1)] with x hx
    exact L.nonneg x ⟨hx.1.le,hx.2⟩

noncomputable def center (K : ℕ) : ℝ := (cut (K+1)+cut K)/2
noncomputable def radius (K : ℕ) : ℝ := (cut K-cut (K+1))/2

noncomputable def bump (K : ℕ) (hK : 0 < K) : ContDiffBump (center K) where
  rIn := radius K/2
  rOut := radius K
  rIn_pos := by unfold radius; linarith [cut_strict (Nat.lt_succ_self K) hK]
  rIn_lt_rOut := by unfold radius; linarith [cut_strict (Nat.lt_succ_self K) hK]

noncomputable def band (K : ℕ) (hK : 0 < K) : ℝ → ℝ :=
  (bump K hK).normed volume

theorem band_smooth (K : ℕ) (hK : 0 < K) :
    ContDiff ℝ (⊤ : ℕ∞) (band K hK) := (bump K hK).contDiff_normed

theorem band_support (K : ℕ) (hK : 0 < K) :
    Function.support (band K hK) = Ioo (cut (K+1)) (cut K) := by
  rw [band,ContDiffBump.support_normed_eq]
  ext x
  change dist x (center K) < radius K ↔ _ ∧ _
  rw [Real.dist_eq,abs_lt]
  unfold center radius
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem band_cut (K k : ℕ) (hK : 0 < K) (hk : 0 < k) :
    (∫ t in (0 : ℝ)..cut k, band K hK t) = if k ≤ K then 1 else 0 := by
  rw [intervalIntegral.integral_of_le (cut_pos hk).le]
  split
  · rename_i h
    have hsub : Function.support (band K hK) ⊆ Ioc 0 (cut k) := by
      rw [band_support]
      exact fun x hx => ⟨(cut_pos (by omega : 0 < K+1)).trans hx.1,
        hx.2.le.trans (cut_antitone h hk)⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by
        by_contra hn
        exact hx (hsub (Function.mem_support.mpr hn)))]
    exact (bump K hK).integral_normed (μ := volume)
  · rename_i h
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    by_contra hn
    have ht := Function.mem_support.mpr hn
    rw [band_support] at ht
    exact (not_lt_of_ge (hx.2.trans (cut_antitone (by omega : K+1 ≤ k) (by omega)))) ht.1

noncomputable def beta : ℝ := 1/100000
noncomputable def density (t : ℝ) : ℝ :=
  ((1-beta)*(99/100))*band 8 (by decide) t +
    ((1-beta)*(1/100))*band 1000 (by decide) t + beta*(3*t^2)

theorem cubic_mass (k : ℕ) (hk : 0 < k) :
    (∫ t in (0 : ℝ)..cut k, 3*t^2) = 1/(k : ℝ)^3 := by
  rw [intervalIntegral.integral_const_mul,integral_pow]
  norm_num [cut]
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  field_simp [hp.ne']

theorem density_mass (k : ℕ) (hk : 0 < k) :
    (∫ t in (0 : ℝ)..cut k, density t) =
      (1-beta)*((99/100)*(if k ≤ 8 then 1 else 0)+(1/100)*(if k ≤ 1000 then 1 else 0)) +
        beta/(k : ℝ)^3 := by
  let a : ℝ := (1-beta)*(99/100)
  let b : ℝ := (1-beta)*(1/100)
  have h₁ : IntervalIntegrable (fun t => a*band 8 (by decide) t) volume 0 (cut k) :=
    (continuous_const.mul (band_smooth _ _).continuous).intervalIntegrable 0 (cut k)
  have h₂ : IntervalIntegrable (fun t => b*band 1000 (by decide) t) volume 0 (cut k) :=
    (continuous_const.mul (band_smooth _ _).continuous).intervalIntegrable 0 (cut k)
  have h₃ : IntervalIntegrable (fun t : ℝ => beta*(3*t^2)) volume 0 (cut k) :=
    (by fun_prop : Continuous (fun t : ℝ => beta*(3*t^2))).intervalIntegrable 0 (cut k)
  unfold density
  change (∫ t in (0 : ℝ)..cut k, (a*band 8 _ t + b*band 1000 _ t) + beta*(3*t^2)) = _
  rw [intervalIntegral.integral_add (h₁.add h₂) h₃,
    intervalIntegral.integral_add h₁ h₂]
  simp only [intervalIntegral.integral_const_mul, band_cut 8 k _ hk,
    band_cut 1000 k _ hk, cubic_mass k hk]
  dsimp [a,b]
  ring

theorem density_nonneg (t : ℝ) : 0 ≤ density t := by
  have h₁ : 0 ≤ band 8 (by decide) t := (bump 8 (by decide)).nonneg_normed _
  have h₂ : 0 ≤ band 1000 (by decide) t := (bump 1000 (by decide)).nonneg_normed _
  unfold density
  have hb₀ : 0 ≤ beta := by norm_num [beta]
  have hb₁ : 0 ≤ 1-beta := by norm_num [beta]
  positivity

theorem density_positive {t : ℝ} (ht : 0 < t) : 0 < density t := by
  have h₁ : 0 ≤ band 8 (by decide) t := (bump 8 (by decide)).nonneg_normed _
  have h₂ : 0 ≤ band 1000 (by decide) t := (bump 1000 (by decide)).nonneg_normed _
  unfold density
  have hb₀ : 0 < beta := by norm_num [beta]
  have hb₁ : 0 ≤ 1-beta := by norm_num [beta]
  exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

noncomputable def witnessLaw : Law where
  density := density
  smooth := by
    unfold density
    have h₁ := band_smooth 8 (by decide)
    have h₂ := band_smooth 1000 (by decide)
    fun_prop
  nonneg := fun x _ => density_nonneg x
  total := by
    have h := density_mass 1 (by decide)
    norm_num [cut] at h
    exact h

theorem witness_vulnerability (k : ℕ) (hk : 0 < k) :
    vulnerability witnessLaw k =
      (1-beta)*((99/100)*(if k ≤ 8 then 1 else 0)+(1/100)*(if k ≤ 1000 then 1 else 0)) +
        beta/(k : ℝ)^3 := density_mass k hk

#print axioms witness_vulnerability
#print axioms density_positive

end Watts
