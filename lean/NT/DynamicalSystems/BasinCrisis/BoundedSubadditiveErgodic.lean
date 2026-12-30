/- Shared locally checked subadditive argument from the 1984 autonomous dossier. -/
import NT.DynamicalSystems.BasinCrisis.SubadditiveLowerLimit
import NT.DynamicalSystems.BasinCrisis.ReferenceCenterRates

namespace BasinSubadditive

open Filter Function Set MeasureTheory
open scoped Topology ENNReal
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The good set consists of starts with a cheap nonempty block of length
at most M. Choice of a block is made only in the finite estimate, so no
measurability of choices is needed. -/
def cheapBlockSet (A : ℕ→X→ℝ) (a : ℝ) (M : ℕ) : Set X :=
  ⋃ k : ℕ, ⋃ (_ : 0<k ∧ k≤M), {x | A k x≤a*(k:ℝ)}

omit [MeasurableSpace X] in
omit [MeasurableSpace X] in
theorem mem_cheapBlockSet {A : ℕ→X→ℝ} {a : ℝ} {M : ℕ} {x : X} :
    x∈cheapBlockSet A a M ↔ ∃ k : ℕ, 0<k ∧ k≤M ∧ A k x≤a*(k:ℝ) := by
  simp only [cheapBlockSet,mem_iUnion,exists_prop,mem_setOf_eq,and_assoc]

theorem measurableSet_cheapBlockSet (A : ℕ→X→ℝ) (hA : ∀ n, Measurable (A n)) (a : ℝ) (M : ℕ) :
    MeasurableSet (cheapBlockSet A a M) :=
  MeasurableSet.iUnion (fun k => MeasurableSet.iUnion (fun _ => measurableSet_le (hA k) measurable_const))

omit [MeasurableSpace X] in
theorem cheapBlockSet_mono (A : ℕ→X→ℝ) (a : ℝ) : Monotone (cheapBlockSet A a) := by
  intro m n hmn x hx
  obtain ⟨k,hk,hkm,hc⟩ := mem_cheapBlockSet.1 hx
  exact mem_cheapBlockSet.2 ⟨k,hk,hkm.trans hmn,hc⟩

theorem measure_badBlocks_tendsto_zero (A : ℕ→X→ℝ) (hA : ∀ n, Measurable (A n))
    {K l a : ℝ} (hla : l<a)
    (hBound : ∀ n : ℕ, ∀ x, normalizedCost A n x≤K)
    (hLim : ∀ᵐ x ∂μ, liminf (fun n => normalizedCost A n x) atTop=l) :
    Tendsto (fun M : ℕ => μ ((cheapBlockSet A a M)ᶜ)) atTop (𝓝 0) := by
  let bad (M : ℕ) := (cheapBlockSet A a M)ᶜ
  have hm (M : ℕ) : MeasurableSet (bad M) := (measurableSet_cheapBlockSet A hA a M).compl
  have ha : Antitone bad := fun _ _ h =>
    compl_subset_compl.mpr (cheapBlockSet_mono A a h)
  have hu : μ (⋂ k : ℕ, bad k)=0 := by
    apply compl_mem_ae_iff.1
    filter_upwards [hLim] with x hx
    have hb : IsCoboundedUnder (· ≥ ·) atTop (fun n => normalizedCost A n x) :=
      isCoboundedUnder_ge_of_le _ (fun n => hBound n x)
    have hf := frequently_lt_of_liminf_lt hb (hx.symm ▸ hla)
    obtain ⟨n,hn,hPos⟩ := (hf.and_eventually (eventually_gt_atTop (0:ℕ))).exists
    have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hPos
    have hGood : x∈cheapBlockSet A a n :=
      mem_cheapBlockSet.2 ⟨n,hPos,le_rfl,((div_lt_iff₀ hnR).mp hn).le⟩
    intro hx'
    exact (mem_iInter.1 hx' n) hGood
  have ht := tendsto_measure_iInter_atTop (fun M => (hm M).nullMeasurableSet) ha
    ⟨0,measure_ne_top μ (bad 0)⟩
  simpa only [hu,comp_apply,bad] using ht

/-- Once the lower limit is constant, choose enough short blocks that
the bad starts have small probability. The scalar ergodic theorem
bounds the average penalty for visiting bad starts. -/
theorem normalizedCost_limsup_ae_le_of_liminf_eq
    {T : X→X} (hT : Ergodic T μ) (A : ℕ→X→ℝ) (hA : ∀ n, Measurable (A n))
    {K l : ℝ} (hK : 0≤K) (hl : 0≤l)
    (hNonneg : ∀ n x, 0≤A n x) (hBound : ∀ n : ℕ, ∀ x, A n x≤K*(n:ℝ))
    (hSub : ∀ n m : ℕ, ∀ x, A (n+m) x≤A n x+A m ((T^[n]) x))
    (hLim : ∀ᵐ x ∂μ, liminf (fun n => normalizedCost A n x) atTop=l) :
    ∀ᵐ x ∂μ, limsup (fun n => normalizedCost A n x) atTop ≤ l := by
  have hOne {ε : ℝ} (hε : 0<ε) :
      ∀ᵐ x ∂μ, limsup (fun n => normalizedCost A n x) atTop≤l+ε := by
    let a := l+ε/2
    have ha : 0≤a := by dsimp [a]; linarith
    have hla : l<a := by dsimp [a]; linarith
    let bad (M : ℕ) := (cheapBlockSet A a M)ᶜ
    have hb (n : ℕ) (x : X) := normalizedCost_mem_Icc A hK hNonneg hBound n x
    have hSmall := measure_badBlocks_tendsto_zero A hA hla (fun n x => (hb n x).2) hLim
    have ht : Tendsto (fun M : ℕ => (μ (bad M)).toReal) atTop (𝓝 0) := by
      have he := (ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞)≠∞)).tendsto.comp hSmall
      simpa only [comp_apply,ENNReal.toReal_zero] using he
    have ht' := ht.const_mul K
    rw [mul_zero] at ht'
    obtain ⟨M,hM,hMass⟩ :=
      ((eventually_gt_atTop (0:ℕ)).and (ht'.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity)))).exists
    let g := (bad M).indicator (fun _ : X => (1:ℝ))
    have hBad : MeasurableSet (bad M) := (measurableSet_cheapBlockSet A hA a M).compl
    have hgm : Measurable g := measurable_const.indicator hBad
    have hg (x : X) : 0≤g x := by
      by_cases hx : x∈bad M <;> simp [g,hx]
    have hgB (x : X) : |g x|≤1 := by
      by_cases hx : x∈bad M <;> simp [g,hx]
    have hMean : (∫ x, g x ∂μ)=(μ (bad M)).toReal := by
      change (∫ x, (bad M).indicator (fun _ : X => (1:ℝ)) x ∂μ)=(μ (bad M)).toReal
      rw [integral_indicator hBad,setIntegral_const]
      simp [measureReal_def]
    have hLocal (x : X) : ∃ k : ℕ, 0<k ∧ k≤M ∧ A k x≤a*(k:ℝ)+K*g x := by
      by_cases hx : x∈bad M
      · refine ⟨1,Nat.one_pos,hM,?_⟩
        have h₁ : A 1 x≤K := by simpa only [Nat.cast_one,mul_one] using hBound 1 x
        simp only [g,indicator_of_mem hx,Nat.cast_one,mul_one]
        linarith only [ha,h₁]
      · have hx' : x∈cheapBlockSet A a M := not_not.mp hx
        obtain ⟨k,hk,hkm,hCost⟩ := mem_cheapBlockSet.1 hx'
        exact ⟨k,hk,hkm,hCost.trans (le_add_of_nonneg_right (mul_nonneg hK (hg x)))⟩
    filter_upwards [BasinCrisis.ergodic_bounded_plaque_average hT hgm hgB] with x hx
    have hMain : ∀ᶠ n : ℕ in atTop, normalizedCost A n x≤
        a+K*birkhoffAverage ℝ T g n x+(K*(M:ℝ))/(n:ℝ) := by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have h := subadditive_short_block_bound T A g hK ha hg hBound hSub hLocal n x
      have hN : (0:ℝ)<(n:ℝ) := Nat.cast_pos.mpr hn
      have he := div_le_div_of_nonneg_right h hN.le
      rwa [add_div,add_div,mul_div_cancel_right₀ _ hN.ne',mul_div_assoc,
        ← BasinCrisis.real_birkhoffAverage_eq_div] at he
    have h := ((hx.const_mul K).const_add a).add (tendsto_const_div_atTop_nhds_zero_nat (K*(M:ℝ)))
    rw [hMean,add_zero] at h
    apply le_of_forall_gt_imp_ge_of_dense
    intro b hB
    have hsmall : a+K*(μ (bad M)).toReal < b := by dsimp [a]; linarith only [hB,hMass]
    apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun n => (hb n x).1))
    filter_upwards [hMain,h.eventually (gt_mem_nhds hsmall)] with n hh hn
    exact hh.trans hn.le
  let ε (n : ℕ) : ℝ := 1/((n+1:ℕ):ℝ)
  have hε (n : ℕ) : 0<ε n := by dsimp [ε]; positivity
  have ht : Tendsto ε atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat 1)
  filter_upwards [ae_all_iff.2 (fun n => hOne (hε n))] with x hx
  have h := ht.const_add l
  rw [add_zero] at h
  exact ge_of_tendsto h (Eventually.of_forall hx)

/-- A bounded nonnegative subadditive cost on an ergodic probability
system has one almost-everywhere asymptotic normalized value. -/
theorem normalizedCost_ae_tendsto_of_ergodic
    {T : X→X} (hT : Ergodic T μ) (A : ℕ→X→ℝ) (hA : ∀ n, Measurable (A n))
    {K : ℝ} (hK : 0≤K) (hNonneg : ∀ n x, 0≤A n x)
    (hBound : ∀ n : ℕ, ∀ x, A n x≤K*(n:ℝ))
    (hSub : ∀ n m : ℕ, ∀ x, A (n+m) x≤A n x+A m ((T^[n]) x)) :
    ∃ l∈Icc 0 K, ∀ᵐ x ∂μ, Tendsto (fun n => normalizedCost A n x) atTop (𝓝 l) := by
  obtain ⟨l,hl,hLow⟩ := normalizedCost_liminf_ae_const_of_ergodic hT A hA hK hNonneg hBound hSub
  refine ⟨l,hl,?_⟩
  have hHigh := normalizedCost_limsup_ae_le_of_liminf_eq hT A hA hK hl.1 hNonneg hBound hSub hLow
  filter_upwards [hLow,hHigh] with x hlo hhi
  have hb (n : ℕ) := normalizedCost_mem_Icc A hK hNonneg hBound n x
  exact tendsto_of_le_liminf_of_limsup_le hlo.ge hhi
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (hb n).2))
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (hb n).1))

#print axioms normalizedCost_limsup_ae_le_of_liminf_eq
#print axioms normalizedCost_ae_tendsto_of_ergodic

end
end BasinSubadditive
