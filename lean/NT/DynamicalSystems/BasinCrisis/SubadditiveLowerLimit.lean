/- Shared locally checked subadditive argument from the 1984 autonomous dossier. -/
import NT.DynamicalSystems.BasinCrisis.PlaqueBirkhoff
import NT.DynamicalSystems.BasinCrisis.SubadditiveShortBlocks

namespace BasinSubadditive

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

variable {X : Type*}

def normalizedCost (A : ℕ→X→ℝ) (n : ℕ) (x : X) : ℝ := A n x/(n:ℝ)

theorem normalizedCost_mem_Icc (A : ℕ→X→ℝ) {K : ℝ} (hK : 0≤K)
    (hNonneg : ∀ n x, 0≤A n x) (hBound : ∀ n : ℕ, ∀ x, A n x≤K*(n:ℝ)) (n : ℕ) (x : X) :
    normalizedCost A n x∈Icc 0 K := by
  refine ⟨div_nonneg (hNonneg n x) (Nat.cast_nonneg n),?_⟩
  by_cases hn : n=0
  · subst n
    simpa [normalizedCost] using hK
  · exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).2 (hBound n x)

theorem normalizedCost_liminf_monotone_along_step (T : X→X) (A : ℕ→X→ℝ)
    {K : ℝ} (hK : 0≤K) (hNonneg : ∀ n x, 0≤A n x)
    (hBound : ∀ n : ℕ, ∀ x, A n x≤K*(n:ℝ))
    (hSub : ∀ n m : ℕ, ∀ x, A (n+m) x≤A n x+A m ((T^[n]) x)) (x : X) :
    liminf (fun n => normalizedCost A n x) atTop ≤
      liminf (fun n => normalizedCost A n (T x)) atTop := by
  let a (n : ℕ) := normalizedCost A n x
  let b (n : ℕ) := normalizedCost A n (T x)
  let c (n : ℕ) := K/((n+1:ℕ):ℝ)
  have hb (n : ℕ) : b n∈Icc 0 K := normalizedCost_mem_Icc A hK hNonneg hBound n (T x)
  have ha (n : ℕ) : a n∈Icc 0 K := normalizedCost_mem_Icc A hK hNonneg hBound n x
  have hc (n : ℕ) : c n∈Icc 0 K := by
    have h : (0:ℝ)<((n+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    refine ⟨div_nonneg hK h.le,(div_le_iff₀ h).2 ?_⟩
    exact le_mul_of_one_le_right hK (by exact_mod_cast Nat.succ_pos n)
  have hct : Tendsto c atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat K)
  have hq : (fun n => a (n+1)) ≤ᶠ[atTop] c+b := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h₁ := hSub 1 n x
    rw [Nat.add_comm 1 n,iterate_one] at h₁
    have h₂ : A 1 x≤K := by simpa only [Nat.cast_one,mul_one] using hBound 1 x
    have hn₀ : (0:ℝ)<(n:ℝ) := Nat.cast_pos.mpr hn
    have hn₁ : (0:ℝ)<((n+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hCast : (n:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ n
    change A (n+1) x/((n+1:ℕ):ℝ)≤K/((n+1:ℕ):ℝ)+A n (T x)/(n:ℝ)
    calc
      _ ≤ (K+A n (T x))/((n+1:ℕ):ℝ) := div_le_div_of_nonneg_right (h₁.trans (add_le_add h₂ le_rfl)) hn₁.le
      _ = K/((n+1:ℕ):ℝ)+A n (T x)/((n+1:ℕ):ℝ) := add_div _ _ _
      _ ≤ _ := add_le_add le_rfl
        (div_le_div_of_nonneg_left (hNonneg n (T x)) hn₀ hCast)
  have hcB₀ : IsBoundedUnder (· ≥ ·) atTop c :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (hc n).1)
  have hcBK : IsBoundedUnder (· ≤ ·) atTop c :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (hc n).2)
  have hbB₀ : IsBoundedUnder (· ≥ ·) atTop b :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (hb n).1)
  have hbBK : IsCoboundedUnder (· ≥ ·) atTop b :=
    isCoboundedUnder_ge_of_le _ (fun n => (hb n).2)
  calc
    liminf a atTop = liminf (fun n => a (n+1)) atTop := (liminf_nat_add a 1).symm
    _ ≤ liminf (c+b) atTop := liminf_le_liminf hq
      (isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun n => (ha (n+1)).1))
      (isCoboundedUnder_ge_of_le _ (x := K+K) (fun n => add_le_add (hc n).2 (hb n).2))
    _ ≤ limsup c atTop+liminf b atTop := liminf_add_le hcB₀ hcBK hbB₀ hbBK
    _ = liminf b atTop := by rw [hct.limsup_eq,zero_add]

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Subadditivity makes the lower normalized limit one-sided invariant.
Measure preservation makes the inequality an equality almost everywhere,
so ergodicity then makes this lower limit constant. -/
theorem normalizedCost_liminf_ae_const_of_ergodic {T : X→X} (hT : Ergodic T μ)
    (A : ℕ→X→ℝ) (hA : ∀ n, Measurable (A n)) {K : ℝ} (hK : 0≤K)
    (hNonneg : ∀ n x, 0≤A n x) (hBound : ∀ n : ℕ, ∀ x, A n x≤K*(n:ℝ))
    (hSub : ∀ n m : ℕ, ∀ x, A (n+m) x≤A n x+A m ((T^[n]) x)) :
    ∃ l∈Icc 0 K, ∀ᵐ x ∂μ, liminf (fun n => normalizedCost A n x) atTop = l := by
  let L (x : X) := liminf (fun n => normalizedCost A n x) atTop
  have hA' (n : ℕ) : Measurable (normalizedCost A n) := (hA n).div_const _
  have hLm : Measurable L := Measurable.liminf hA'
  have hB (x : X) (n : ℕ) := normalizedCost_mem_Icc A hK hNonneg hBound n x
  have hL (x : X) : L x∈Icc 0 K := by
    refine ⟨le_liminf_of_le (isCoboundedUnder_ge_of_le _ (fun n => (hB x n).2))
      (Eventually.of_forall fun n => (hB x n).1),?_⟩
    refine liminf_le_of_le (isBoundedUnder_of_eventually_ge (a := 0)
      (Eventually.of_forall fun n => (hB x n).1)) ?_
    intro b hb
    obtain ⟨n,hn⟩ := hb.exists
    exact hn.trans (hB x n).2
  have hInt : Integrable L μ := (integrable_const K).mono' hLm.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hL x).1]; exact (hL x).2)
  have hInt' : Integrable L (Measure.map T μ) := hT.map_eq.symm ▸ hInt
  have hComp : Integrable (L ∘ T) μ := hInt'.comp_measurable hT.measurable
  have hMean : (∫ x, L x ∂μ)=∫ x, (L ∘ T) x ∂μ := by
    have h := integral_map hT.measurable.aemeasurable hInt'.aestronglyMeasurable
    rwa [hT.map_eq] at h
  have hLe : L≤ᵐ[μ] L ∘ T := Eventually.of_forall
    (normalizedCost_liminf_monotone_along_step T A hK hNonneg hBound hSub)
  have hInv := (integral_eq_iff_of_ae_le hInt hComp hLe).1 hMean
  obtain ⟨l,hl⟩ := hT.ae_eq_const_of_ae_eq_comp₀ hLm.nullMeasurable hInv.symm
  obtain ⟨x,hx⟩ := hl.exists
  change L x=l at hx
  exact ⟨l,hx ▸ hL x,hl⟩

#print axioms normalizedCost_liminf_monotone_along_step
#print axioms normalizedCost_liminf_ae_const_of_ergodic

end
end BasinSubadditive
