import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open Finset MeasureTheory Set
open scoped BigOperators ENNReal Pointwise
namespace SeparableVolume
noncomputable section

/-- Ordinary affine simplex chart: retain n coordinates, and use
r minus their sum as the omitted nonnegative coordinate. -/
def simplexBody (n : ℕ) (r : ℝ) : Set (Fin n→ℝ) :=
  {x | (∀ i,0≤x i) ∧ (∑ i,x i)≤r}

lemma measurable_simplexBody (n : ℕ) (r : ℝ) : MeasurableSet (simplexBody n r) := by
  have hm : Measurable (fun x : Fin n→ℝ => ∑ i,x i) := Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have h₁ (i : Fin n) : MeasurableSet {x : Fin n→ℝ | 0≤x i} :=
    measurableSet_le measurable_const (measurable_pi_apply i)
  have h₂ : MeasurableSet {x : Fin n→ℝ | (∑ i,x i)≤r} := measurableSet_le hm measurable_const
  convert (MeasurableSet.iInter h₁).inter h₂ using 1
  ext x
  simp [simplexBody]

lemma simplexBody_zero (n : ℕ) : simplexBody n 0={0} := by
  ext x
  constructor
  · intro hx
    apply Set.mem_singleton_iff.mpr
    funext i
    have hh := single_le_sum (fun j (_ : j∈Finset.univ) => hx.1 j) (Finset.mem_univ i)
    exact le_antisymm (hh.trans hx.2) (hx.1 i)
  · rintro rfl
    simp [simplexBody]

lemma simplexBody_dilate (n : ℕ) {r : ℝ} (hr : 0≤r) :
    simplexBody n r = r • simplexBody n 1 := by
  rcases hr.eq_or_lt with rfl|hr
  · have hn : (simplexBody n 1).Nonempty := ⟨0,by simp [simplexBody]⟩
    rw [simplexBody_zero,zero_smul_set hn]
    rfl
  · ext x
    constructor
    · intro hx
      refine ⟨r⁻¹ • x, ?_, ?_⟩
      · refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hr.le) (hx.1 i),?_⟩
        change (∑ i,r⁻¹*x i)≤1
        rw [← Finset.mul_sum,← div_eq_inv_mul]
        exact (div_le_one₀ hr).mpr hx.2
      · change r • (r⁻¹ • x)=x
        rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    · rintro ⟨y,hy,rfl⟩
      refine ⟨fun i => mul_nonneg hr.le (hy.1 i),?_⟩
      change (∑ i,r*y i)≤r
      rw [← Finset.mul_sum]
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left hy.2 hr.le)

theorem simplexBody_volume_dilate (n : ℕ) {r : ℝ} (hr : 0≤r) :
    volume (simplexBody n r)=(ENNReal.ofReal r)^n*volume (simplexBody n 1) := by
  rw [simplexBody_dilate n hr,Measure.addHaar_smul_of_nonneg volume hr,
    Module.finrank_fintype_fun_eq_card,Fintype.card_fin,ENNReal.ofReal_pow hr]

def bodySlice (n : ℕ) : Set (ℝ×(Fin n→ℝ)) :=
  {y | 0≤y.1 ∧ y.2∈simplexBody n (1-y.1)}

lemma measurable_bodySlice (n : ℕ) : MeasurableSet (bodySlice n) := by
  have hm : Measurable (fun y : ℝ×(Fin n→ℝ) => ∑ i,y.2 i) :=
    Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).comp measurable_snd)
  have h₀ : MeasurableSet {y : ℝ×(Fin n→ℝ) | 0≤y.1} :=
    measurableSet_le measurable_const measurable_fst
  have h₁ (i : Fin n) : MeasurableSet {y : ℝ×(Fin n→ℝ) | 0≤y.2 i} :=
    measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)
  have h₂ : MeasurableSet {y : ℝ×(Fin n→ℝ) | (∑ i,y.2 i)≤1-y.1} :=
    measurableSet_le hm (measurable_const.sub measurable_fst)
  convert h₀.inter ((MeasurableSet.iInter h₁).inter h₂) using 1
  ext y
  simp [bodySlice,simplexBody]

lemma simplexBody_succ_volume (n : ℕ) :
    volume (simplexBody (n+1) 1)=
      ∫⁻ x in Icc (0:ℝ) 1,(ENNReal.ofReal (1-x))^n*volume (simplexBody n 1) := by
  let e : (Fin (n+1)→ℝ) ≃ᵐ (ℝ×(Fin n→ℝ)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  have hE : MeasurePreserving e (volume : Measure (Fin (n+1)→ℝ))
    ((volume : Measure ℝ).prod (volume : Measure (Fin n→ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have he : e ⁻¹' bodySlice n = simplexBody (n+1) 1 := by
    ext x
    change (0≤x 0 ∧ (∀ i : Fin n,0≤x i.succ) ∧ (∑ i : Fin n,x i.succ)≤1-x 0) ↔
      (∀ i,0≤x i) ∧ (∑ i,x i)≤1
    rw [Fin.forall_fin_succ,Fin.sum_univ_succ]
    constructor
    · rintro ⟨h₀,h₁,h₂⟩
      exact ⟨⟨h₀,h₁⟩,by linarith only [h₂]⟩
    · rintro ⟨⟨h₀,h₁⟩,h₂⟩
      exact ⟨h₀,h₁,by linarith only [h₂]⟩
  rw [← he,hE.measure_preimage (measurable_bodySlice n).nullMeasurableSet,
    Measure.prod_apply (measurable_bodySlice n),← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro x
  by_cases hx : x∈Icc (0:ℝ) 1
  · rw [Set.indicator_of_mem hx,← simplexBody_volume_dilate n (sub_nonneg.mpr hx.2)]
    congr 1
    ext y
    exact ⟨fun h => h.2,fun h => ⟨hx.1,h⟩⟩
  · rw [Set.indicator_of_notMem hx]
    have hh : Prod.mk x ⁻¹' bodySlice n=∅ := by
      ext y
      refine ⟨fun hy => hx ⟨hy.1,?_⟩ |>.elim,fun h => h.elim⟩
      change 0≤x ∧ (∀ i,0≤y i) ∧ (∑ i,y i)≤1-x at hy
      have hs : 0≤∑ i,y i := Finset.sum_nonneg fun i _ => hy.2.1 i
      linarith only [hy.2.2,hs]
    rw [hh,measure_empty]

lemma integration_slice_power (n : ℕ) :
    (∫⁻ x in Icc (0:ℝ) 1,(ENNReal.ofReal (1-x))^n) =
      (ENNReal.ofReal ((n:ℝ)+1))⁻¹ := by
  have hf : IntegrableOn (fun x : ℝ => (1-x)^n) (Icc 0 1) :=
    ((continuous_const.sub continuous_id).pow n).continuousOn.integrableOn_Icc
  have hg : 0≤ᵐ[(volume : Measure ℝ).restrict (Icc 0 1)] (fun x : ℝ => (1-x)^n) :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hx => pow_nonneg (sub_nonneg.mpr hx.2) _
  have he : ∫ x in Icc (0:ℝ) 1,(1-x)^n = 1/((n:ℝ)+1) := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (show (0:ℝ)≤1 by norm_num)]
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^n) 1]
    norm_num [integral_pow]
  calc
    _ = ∫⁻ x in Icc (0:ℝ) 1,ENNReal.ofReal ((1-x)^n) := by
      apply lintegral_congr_ae
      exact (ae_restrict_mem measurableSet_Icc).mono fun _ hx =>
        (ENNReal.ofReal_pow (sub_nonneg.mpr hx.2) n).symm
    _ = ENNReal.ofReal (∫ x in Icc (0:ℝ) 1,(1-x)^n) :=
      (ofReal_integral_eq_lintegral_ofReal hf hg).symm
    _ = _ := by rw [he,one_div,ENNReal.ofReal_inv_of_pos (by positivity)]

/-- Exact affine-coordinate volume; the omitted coordinate changes
Euclidean surface volume by a fixed chart factor which cancels after
normalization. -/
theorem simplexBody_volume (n : ℕ) :
    volume (simplexBody n 1) = ((n.factorial:ℕ):ℝ≥0∞)⁻¹ := by
  induction n with
  | zero =>
    have h : simplexBody 0 1=Set.univ := by ext; simp [simplexBody]
    rw [h,Measure.volume_pi_eq_dirac (0 : Fin 0→ℝ)]
    simp
  | succ n ih =>
    rw [simplexBody_succ_volume,lintegral_mul_const'',integration_slice_power,ih,
      Nat.factorial_succ,Nat.cast_mul,ENNReal.mul_inv]
    · congr 1
      rw [ENNReal.ofReal_add (by positivity) (by norm_num),ENNReal.ofReal_natCast,
        ENNReal.ofReal_one,Nat.cast_succ]
    · simp
    · simp
    · exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).pow_const n).aemeasurable

#print axioms simplexBody_volume_dilate
#print axioms simplexBody_volume
end
end SeparableVolume
