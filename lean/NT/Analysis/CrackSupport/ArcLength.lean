import NT.Analysis.CrackSupport.CrackCoarea
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology ContDiff Function RealInnerProductSpace

namespace MumfordShah
noncomputable section

private theorem arc_hasDerivAt (γ : Arc) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt γ.map (deriv γ.map t) t :=
  ((γ.smoothInterior t ht).differentiableWithinAt (by decide)).differentiableAt
    (isOpen_Ioo.mem_nhds ht) |>.hasDerivAt

def Arc.speed (γ : Arc) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal ‖deriv γ.map t‖

/-- On a parameter patch where the actual velocity differs from `v` by
at most `ε‖v‖`, both Hausdorff length and integrated speed lie between
the same two explicit multiples of parameter volume. -/
theorem Arc.local_length_sandwich (γ : Arc) {a b ε : ℝ} {P : Set ℝ} {v : Plane}
    (hP : MeasurableSet P) (hPI : P ⊆ Ioo a b) (hI : Ioo a b ⊆ Ioo 0 1)
    (hv : v ≠ 0) (hε : 0 < ε) (hε₁ : ε < 1)
    (hvel : ∀ t ∈ Ioo a b, ‖deriv γ.map t - v‖ ≤ ε*‖v‖) :
    let lo := ENNReal.ofReal ((1-ε)*‖v‖) * volume P
    let hi := ENNReal.ofReal ((1+ε)*‖v‖) * volume P
    lo ≤ μH[1] (γ.map '' P) ∧ μH[1] (γ.map '' P) ≤ hi ∧
    lo ≤ (∫⁻ t in P, γ.speed t) ∧ (∫⁻ t in P, γ.speed t) ≤ hi := by
  let low := (1-ε)*‖v‖
  let high := (1+ε)*‖v‖
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hlow : 0 < low := mul_pos (sub_pos.mpr hε₁) hvn
  have hhigh : 0 < high := mul_pos (by linarith only [hε]) hvn
  have hupper (t : ℝ) (ht : t ∈ Ioo a b) : ‖deriv γ.map t‖ ≤ high := by
    have h := (norm_sub_norm_le (deriv γ.map t) v).trans (hvel t ht)
    dsimp only [high]
    linarith only [h]
  have hlower (t : ℝ) (ht : t ∈ Ioo a b) : low ≤ ‖deriv γ.map t‖ := by
    have h := norm_sub_norm_le v (deriv γ.map t)
    rw [norm_sub_rev] at h
    have h' := h.trans (hvel t ht)
    dsimp only [low]
    linarith only [h']
  let K : ℝ≥0 := ⟨high,hhigh.le⟩
  have hLip : LipschitzOnWith K γ.map (Ioo a b) :=
    (convex_Ioo _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (arc_hasDerivAt γ (hI ht)).hasDerivWithinAt)
      (fun t ht => NNReal.coe_le_coe.mp (hupper t ht))
  have hHu : μH[1] (γ.map '' P) ≤ ENNReal.ofReal high * volume P := by
    have h := (hLip.mono hPI).hausdorffMeasure_image_le (d := 1) zero_le_one
    rw [ENNReal.rpow_one,hausdorffMeasure_real,← ENNReal.ofReal_coe_nnreal] at h
    exact h
  let L : Plane →L[ℝ] ℝ := innerSL ℝ (‖v‖⁻¹ • v)
  have hLn : ‖L‖ = 1 := by
    change ‖innerSL ℝ (‖v‖⁻¹ • v)‖ = 1
    rw [innerSL_apply_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hvn),inv_mul_cancel₀ hvn.ne']
  have hLv : L v = ‖v‖ := by
    change ⟪‖v‖⁻¹ • v, v⟫ = ‖v‖
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hLlip : LipschitzWith 1 L := by
    have h : ‖L‖₊ = 1 := Subtype.ext hLn
    rw [←h]
    exact L.lipschitz
  let g := L ∘ γ.map
  have hgd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt g (L (deriv γ.map t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t (arc_hasDerivAt γ (hI ht))
  have hgl (t : ℝ) (ht : t ∈ Ioo a b) : low ≤ L (deriv γ.map t) := by
    have h := L.le_opNorm (deriv γ.map t - v)
    rw [hLn,one_mul,map_sub,hLv,Real.norm_eq_abs] at h
    have he := (neg_le_abs (L (deriv γ.map t) - ‖v‖)).trans (h.trans (hvel t ht))
    dsimp only [low]
    linarith only [he]
  have hmono : StrictMonoOn g (Ioo a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact fun t ht => (hgd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hgd t ht).deriv]
      exact hlow.trans_le (hgl t ht)
  have hG : volume (g '' P) = ∫⁻ t in P, ENNReal.ofReal |L (deriv γ.map t)| := by
    have h := lintegral_image_eq_lintegral_abs_deriv_mul hP
      (fun t ht => (hgd t (hPI ht)).hasDerivWithinAt) (hmono.injOn.mono hPI) (fun _ => 1)
    simpa only [lintegral_const,one_mul,mul_one,Measure.restrict_apply_univ] using h
  have hHl : ENNReal.ofReal low * volume P ≤ μH[1] (γ.map '' P) := by
    calc
      _ = ∫⁻ _ in P, ENNReal.ofReal low := by rw [lintegral_const,Measure.restrict_apply_univ]
      _ ≤ ∫⁻ t in P, ENNReal.ofReal |L (deriv γ.map t)| := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hP] with t ht
        exact ENNReal.ofReal_le_ofReal ((hgl t (hPI ht)).trans (le_abs_self _))
      _ = volume (g '' P) := hG.symm
      _ ≤ _ := by
        have h := hLlip.hausdorffMeasure_image_le (d := 1) zero_le_one (γ.map '' P)
        rw [hausdorffMeasure_real,ENNReal.coe_one,ENNReal.one_rpow,one_mul,Set.image_image] at h
        exact h
  refine ⟨hHl,hHu,?_,?_⟩
  · rw [← Measure.restrict_apply_univ,← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hP] with t ht
    exact ENNReal.ofReal_le_ofReal (hlower t (hPI ht))
  · rw [← Measure.restrict_apply_univ,← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hP] with t ht
    exact ENNReal.ofReal_le_ofReal (hupper t (hPI ht))

#print axioms Arc.local_length_sandwich

end
end MumfordShah
