import Witness.LanfordRawShellCheck
import Witness.LanfordAffineForwardTube
import Witness.LanfordCompactRealSuffix
import Witness.LanfordDepth32PhaseBracket
import Witness.LanfordActualSignedCenters

namespace FeigenbaumTangency
open Set Filter Function
open LanfordGrid
open scoped Topology
noncomputable section

/-- A terminal affine enclosure and one integer sign check certify the
raw sign uniformly across the parameter segment. -/
theorem LanfordAffineTube.raw_four_negative {Ψ c v T e N} (h : LanfordAffineTube Ψ c v T e N)
    {t : LanfordGrid.ForwardGridTube}
    (hEnd : ‖c N-t.center‖+T*‖v N‖+e N≤(t.error:ℝ)/(LanfordGrid.unit:ℝ))
    (hSign : t.RawFourNegative) :
    ∀ x : ℝ, |x|≤T →
      let F := lanfordRealCoeffMap ((lanfordWeightedReturn^[N]) (Ψ x))
      F 1 ∈ Ioo (-1:ℝ) 0 ∧ F (F 1) ∈ Ioo (0:ℝ) 1 ∧ (F^[4]) 0<0 := by
  intro x hx
  let U := (lanfordWeightedReturn^[N]) (Ψ x)
  have hA := norm_sub_le_norm_sub_add_norm_sub U (c N+x • v N) t.center
  have hB : ‖c N+x • v N-t.center‖≤‖c N-t.center‖+|x| *‖v N‖ := by
    rw [add_sub_right_comm]
    simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le (c N-t.center) (x • v N)
  have hS := mul_le_mul_of_nonneg_right hx (norm_nonneg (v N))
  have hu := h.error hx N le_rfl
  exact t.rawFourNegative_sound (hA.trans (by linarith only [hu,hB,hS,hEnd])) hSign

/-- A negative raw fourth iterate survives on the entire compact shell
under the moving-parameter comparison. The two nested limiting
evaluations use strict interior points, so neither normalization of
the next return nor a uniform derivative in the amplitude is needed. -/
theorem OldParamMovingLimit.eventually_raw_four_negative
    {I : Set ℝ} {Fs : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (h : OldParamMovingLimit I Fs G) (hI : IsCompact I)
    (hTip : ∀ᶠ n : ℕ in atTop, ∀ s ∈ I, Fs n s 0=1)
    (hRef : ∀ s ∈ I, G s 1∈Ioo (-1:ℝ) 0 ∧ G s (G s 1)∈Ioo (0:ℝ) 1 ∧ G s (G s (G s 1))<0) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ I, ((Fs n s)^[4]) 0<0 := by
  by_contra hBad
  have hFreq : ∃ᶠ n in atTop, ∃ s ∈ I, 0≤((Fs n s)^[4]) 0 :=
    (Filter.not_eventually.mp hBad).mono (fun _ hn => by push Not at hn; exact hn)
  obtain ⟨ns,hns,hw⟩ := extraction_of_frequently_atTop hFreq
  choose ss hss hb using hw
  obtain ⟨s,hs,ks,hks,hT⟩ := hI.tendsto_subseq hss
  have ht : Tendsto (ss ∘ ks) atTop (𝓝[I] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hT,Filter.Eventually.of_forall (fun j => hss (ks j))⟩
  have hn := hns.tendsto_atTop.comp hks.tendsto_atTop
  let f := fun j => Fs (ns (ks j)) (ss (ks j))
  have h1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hA : Tendsto (fun j => f j 1) atTop (𝓝 (G s 1)) :=
    h s hs 1 h1 one_ne_zero (ns ∘ ks) (ss ∘ ks) (fun _ => 1) hn ht (tendsto_const_nhdsWithin h1)
  obtain ⟨ha,hb',hneg⟩ := hRef s hs
  have hAI : Tendsto (fun j => f j 1) atTop (𝓝[Icc (-1:ℝ) 1] (G s 1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hA,
      (hA.eventually (Ioo_mem_nhds ha.1 ha.2)).mono (fun _ hj => ⟨hj.1.le,hj.2.le.trans zero_le_one⟩)⟩
  have hB : Tendsto (fun j => f j (f j 1)) atTop (𝓝 (G s (G s 1))) :=
    h s hs _ ⟨ha.1.le,ha.2.le.trans zero_le_one⟩ ha.2.ne (ns ∘ ks) (ss ∘ ks) _ hn ht hAI
  have hBI : Tendsto (fun j => f j (f j 1)) atTop (𝓝[Icc (-1:ℝ) 1] (G s (G s 1))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hB,
      (hB.eventually (Ioo_mem_nhds hb'.1 hb'.2)).mono (fun _ hj =>
        ⟨(by norm_num : (-1:ℝ)≤0).trans hj.1.le,hj.2.le⟩)⟩
  have hV : Tendsto (fun j => f j (f j (f j 1))) atTop (𝓝 (G s (G s (G s 1)))) :=
    h s hs _ ⟨(by norm_num : (-1:ℝ)≤0).trans hb'.1.le,hb'.2.le⟩ hb'.1.ne'
      (ns ∘ ks) (ss ∘ ks) _ hn ht hBI
  have hTip' : ∀ᶠ j in atTop, f j 0=1 := (hn.eventually hTip).mono (fun j hj => hj _ (hss (ks j)))
  obtain ⟨j,hNeg,hJ⟩ := ((hV.eventually (gt_mem_nhds hneg)).and hTip').exists
  have hN : ((f j)^[4]) 0<0 := (raw_four_eq_at_one hJ).symm ▸ hNeg
  exact (not_lt_of_ge (hb (ks j))) hN

/-- For the broad inward window the first eight returns enter the
same affine trial line used by the generator. -/
theorem LanfordCertifiedPhaseGraph.broad_prefix_affine {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) {s x : ℝ}
    (hs : s+x ∈ Icc (0:ℝ) lanfordDepth32High) :
    ‖g.orbit 8 (s+x)-
      (lanfordDeepLine (-(10*s/trialLambda^24))+x • ((-(10:ℝ)/trialLambda^24) • trialVector))‖ ≤
      (53:ℝ)/10^28 := by
  have hSeed := (g.broad_seed_preparation hp hNewton).2
  have hP := lanford_depth32_prefix_for_seed_on g.seed (Subset.rfl : Icc (0:ℝ) lanfordDepth32High ⊆ _)
    (fun s hs => (hSeed s hs).2.2) (s+x) hs 8 le_rfl
  have hB := (Rat.cast_le (K:=ℝ)).2 (lanford_deep_prefix_budget_le 8 le_rfl)
  have hμ : 0 < trialLambda := by
    linarith only [LanfordGrid.trialLambda_bounds.1]
  have hExp : trialLambda^32=trialLambda^8*trialLambda^24 :=
    pow_add trialLambda 8 24
  have hCoeff : trialLambda^8*lanfordDepth32Input (s+x)=-(10*s/trialLambda^24)+x*(-(10:ℝ)/trialLambda^24) := by
    unfold lanfordDepth32Input
    rw [hExp]
    field_simp [hμ.ne']
    <;> ring
  have hLine : lanfordDeepLine (trialLambda^8*lanfordDepth32Input (s+x)) =
      lanfordDeepLine (-(10*s/trialLambda^24))+x • ((-(10:ℝ)/trialLambda^24) • trialVector) := by
    rw [hCoeff,lanfordDeepLine,lanfordDeepLine,add_smul,smul_smul,add_assoc]
  have hErr := hP.1
  change ‖g.orbit 8 (s+x)-lanfordDeepLine (trialLambda^8*lanfordDepth32Input (s+x))‖≤_ at hErr
  rw [←hLine]
  refine hErr.trans ?_
  norm_num at hB ⊢
  exact hB

/-- For the broad inward window the first sixteen returns enter the
same affine trial line used by the generator. -/
theorem LanfordCertifiedPhaseGraph.broad_prefix16_affine {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) {s x : ℝ}
    (hs : s+x ∈ Icc (0:ℝ) lanfordDepth32High) :
    ‖g.orbit 16 (s+x)-
      (lanfordDeepLine (-(10*s/trialLambda^16))+x • ((-(10:ℝ)/trialLambda^16) • trialVector))‖ ≤
      (11:ℝ)/10^17 := by
  have hSeed := (g.broad_seed_preparation hp hNewton).2
  have hP := lanford_depth32_prefix_sixteen g.seed (Subset.rfl : Icc (0:ℝ) lanfordDepth32High ⊆ _)
    (fun s hs => (hSeed s hs).2.2) (s+x) hs 16 le_rfl
  have hB := (Rat.cast_le (K:=ℝ)).2 (show lanfordDeepPrefixBudget 16 ≤ (11:ℚ)/10^17 by decide +kernel)
  have hμ : 0 < trialLambda := by
    linarith only [LanfordGrid.trialLambda_bounds.1]
  have hExp : trialLambda^32=trialLambda^16*trialLambda^16 :=
    pow_add trialLambda 16 16
  have hCoeff : trialLambda^16*lanfordDepth32Input (s+x)=-(10*s/trialLambda^16)+x*(-(10:ℝ)/trialLambda^16) := by
    unfold lanfordDepth32Input
    rw [hExp]
    field_simp [hμ.ne']
    <;> ring
  have hLine : lanfordDeepLine (trialLambda^16*lanfordDepth32Input (s+x)) =
      lanfordDeepLine (-(10*s/trialLambda^16))+x • ((-(10:ℝ)/trialLambda^16) • trialVector) := by
    rw [hCoeff,lanfordDeepLine,lanfordDeepLine,add_smul,smul_smul,add_assoc]
  have hErr := hP.1
  change ‖g.orbit 16 (s+x)-lanfordDeepLine (trialLambda^16*lanfordDepth32Input (s+x))‖≤_ at hErr
  rw [←hLine]
  refine hErr.trans ?_
  norm_num at hB ⊢
  exact hB

/-- The analytic prefix plus two rounding errors supplies the initial
budget expected by the affine replay. -/
theorem LanfordCertifiedPhaseGraph.affine_shell_seed_of_rounding {p c v : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) {s T εc εv : ℝ}
    (hLow : 0 ≤ s-T) (hHigh : s+T ≤ lanfordDepth32High)
    (hc : ‖lanfordDeepLine (-(10*s/trialLambda^24))-c‖≤εc)
    (hv : ‖(-(10:ℝ)/trialLambda^24) • trialVector-v‖≤εv) :
    ∀ x, |x|≤T → ‖g.orbit 8 (s+x)-(c+x • v)‖≤(53:ℝ)/10^28+εc+T*εv := by
  intro x hx
  have hWide := abs_le.mp hx
  have hs : s+x ∈ Icc (0:ℝ) lanfordDepth32High :=
    ⟨by linarith only [hLow,hWide.1],by linarith only [hHigh,hWide.2]⟩
  let a := lanfordDeepLine (-(10*s/trialLambda^24))
  let d := (-(10:ℝ)/trialLambda^24) • trialVector
  have hApprox := g.broad_prefix_affine hp hNewton hs
  have hD : (a+x • d)-(c+x • v)=(a-c)+x • (d-v) := by rw [smul_sub]; abel
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (g.orbit 8 (s+x)) (a+x • d) (c+x • v)
  rw [hD] at h₁
  have h₂ := norm_add_le (a-c) (x • (d-v))
  rw [norm_smul,Real.norm_eq_abs] at h₂
  have hev := (norm_nonneg _).trans hv
  have h₃ := mul_le_mul hx hv (norm_nonneg _) ((abs_nonneg _).trans hx)
  exact h₁.trans (by linarith only [hApprox,h₂,h₃,hc])

/-- The analytic prefix plus two rounding errors supplies the initial
budget expected by the affine replay. -/
theorem LanfordCertifiedPhaseGraph.affine_shell_seed16_of_rounding {p c v : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) {s T εc εv : ℝ}
    (hLow : 0 ≤ s-T) (hHigh : s+T ≤ lanfordDepth32High)
    (hc : ‖lanfordDeepLine (-(10*s/trialLambda^16))-c‖≤εc)
    (hv : ‖(-(10:ℝ)/trialLambda^16) • trialVector-v‖≤εv) :
    ∀ x, |x|≤T → ‖g.orbit 16 (s+x)-(c+x • v)‖≤(11:ℝ)/10^17+εc+T*εv := by
  intro x hx
  have hWide := abs_le.mp hx
  have hs : s+x ∈ Icc (0:ℝ) lanfordDepth32High :=
    ⟨by linarith only [hLow,hWide.1],by linarith only [hHigh,hWide.2]⟩
  let a := lanfordDeepLine (-(10*s/trialLambda^16))
  let d := (-(10:ℝ)/trialLambda^16) • trialVector
  have hApprox := g.broad_prefix16_affine hp hNewton hs
  have hD : (a+x • d)-(c+x • v)=(a-c)+x • (d-v) := by rw [smul_sub]; abel
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (g.orbit 16 (s+x)) (a+x • d) (c+x • v)
  rw [hD] at h₁
  have h₂ := norm_add_le (a-c) (x • (d-v))
  rw [norm_smul,Real.norm_eq_abs] at h₂
  have hev := (norm_nonneg _).trans hv
  have h₃ := mul_le_mul hx hv (norm_nonneg _) ((abs_nonneg _).trans hx)
  exact h₁.trans (by linarith only [hApprox,h₂,h₃,hc])

/-- Every normalization is taken at a nonzero scale, including the
one just before the shell test. -/
theorem finite_return_tip_of_negative_prefix {G : ℝ → ℝ → ℝ} {t : ℝ} {n : ℕ}
    (hn : 0<n) (hPre : ∀ k<n, finiteNormalizedTimeReturn G k t 1<0) :
    finiteNormalizedTimeReturn G n t 0=1 := by
  have ⟨h0,hS⟩ := raw_scale_ne_zero_of_finite_prefix hn (fun k hk => (hPre k hk).ne)
  let F := normalizeCriticalValue (G t)
  have hF0 : F 0=1 := by change G t (G t 0*0)/G t 0=1; rw [mul_zero,div_self h0]
  have hNS : realReturnScale F n≠0 := by
    unfold realReturnScale
    rw [normalizeCriticalValue_iterate_eq h0,mul_zero]
    exact div_ne_zero hS h0
  change ((normalizedRealReturn^[n]) F) 0=1
  rw [normalizedRealReturn_iterate_scale hF0 hNS]
  change (F^[2^n]) (realReturnScale F n*0)/realReturnScale F n=1
  rw [mul_zero,show (F^[2^n]) 0=realReturnScale F n from rfl,div_self hNS]

/-- A negative reference shell yields exclusion for the actual raw
critical period test, once the matched-family comparison and earlier
negative endpoints are supplied on that shell. -/
theorem signed_raw_shell_exclusion_of_reference {I : Set ℝ} {G F : ℝ → ℝ → ℝ}
    {τ : ℕ → ℝ → ℝ} (hI : IsCompact I)
    (hLimit : OldParamMovingLimit I (fun n s => finiteNormalizedTimeReturn G (n+32) (τ n s)) F)
    (hPre : ∀ᶠ n : ℕ in atTop, ∀ s ∈ I, ∀ k<n+32, finiteNormalizedTimeReturn G k (τ n s) 1<0)
    (hRef : ∀ s ∈ I, F s 1∈Ioo (-1:ℝ) 0 ∧ F s (F s 1)∈Ioo (0:ℝ) 1 ∧
      F s (F s (F s 1))<0) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ I, ¬ IsPeriodicPt (G (τ n s)) (2^(n+34)) (0:ℝ) := by
  have hTip : ∀ᶠ n : ℕ in atTop, ∀ s ∈ I, finiteNormalizedTimeReturn G (n+32) (τ n s) 0=1 :=
    hPre.mono (fun n h s hs => finite_return_tip_of_negative_prefix (by omega) (h s hs))
  have hNeg := hLimit.eventually_raw_four_negative hI hTip hRef
  filter_upwards [hPre,hNeg] with n hn hneg s hs hPer
  have ⟨h0,hS⟩ := raw_scale_ne_zero_of_finite_prefix (by omega : 0<n+32)
    (fun k hk => (hn s hs k hk).ne)
  have hPow : (2:ℕ)^(n+32)*4=2^(n+34) := (pow_add (2:ℕ) (n+32) 2).symm
  have hPer' : IsPeriodicPt (G (τ n s)) (2^(n+32)*4) (0:ℝ) := by rw [hPow]; exact hPer
  exact (hneg s hs).ne ((finite_return_raw_iterate_zero_iff h0 hS 4).2 hPer')

#print axioms finite_return_tip_of_negative_prefix
#print axioms signed_raw_shell_exclusion_of_reference
#print axioms LanfordAffineTube.raw_four_negative
#print axioms OldParamMovingLimit.eventually_raw_four_negative
#print axioms LanfordCertifiedPhaseGraph.broad_prefix_affine
#print axioms LanfordCertifiedPhaseGraph.broad_prefix16_affine
#print axioms LanfordCertifiedPhaseGraph.affine_shell_seed16_of_rounding
#print axioms LanfordCertifiedPhaseGraph.affine_shell_seed_of_rounding

end
end FeigenbaumTangency
