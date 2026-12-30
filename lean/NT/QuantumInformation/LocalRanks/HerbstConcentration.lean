import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace SeparableVolume

noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

private theorem integrable_exp_comp (f : X→ℝ) (hf : Continuous f) (t : ℝ) :
    Integrable (fun x => Real.exp (t*f x)) μ :=
  (Real.continuous_exp.comp (continuous_const.mul hf)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem mem_exp_interior (f : X→ℝ) (hf : Continuous f) (t : ℝ) :
    t∈interior (integrableExpSet f μ) := by
  have he : integrableExpSet f μ=univ := Set.eq_univ_of_forall (integrable_exp_comp μ f hf)
  rw [he,interior_univ]
  exact mem_univ _

/-- Exact entropy of the positive function exp(t f), written in
terms of the moment and cumulant generating functions to isolate
the analytic part of the Herbst argument. -/
def exponentialEntropy (f : X→ℝ) (t : ℝ) : ℝ :=
  t*(∫ x,f x*Real.exp (t*f x) ∂μ) - cgf f μ t * mgf f μ t

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem exponentialEntropy_eq (f : X→ℝ) (t : ℝ) :
    exponentialEntropy μ f t =
      (∫ x, Real.exp (t*f x)*Real.log (Real.exp (t*f x)) ∂μ) -
        Real.log (∫ x, Real.exp (t*f x) ∂μ)*(∫ x, Real.exp (t*f x) ∂μ) := by
  unfold exponentialEntropy cgf mgf
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    change t*(f x*Real.exp (t*f x)) = Real.exp (t*f x)*Real.log (Real.exp (t*f x))
    rw [Real.log_exp]
    ring)

/-- The Herbst implication from an entropy bound for exponentials to a
cumulant bound, with compactness only used for exponential integrability. -/
theorem cgf_le_of_exponentialEntropy (f : X→ℝ) (hf : Continuous f) (K : ℝ)
    (hent : ∀ t>0, exponentialEntropy μ f t≤K*t^2*mgf f μ t) (t : ℝ) (ht : 0<t) :
    cgf f μ t ≤ t*(∫ x,f x ∂μ)+K*t^2 := by
  let G := cgf f μ
  let q (s : ℝ) := G s/s-K*s
  have hDiff (s : ℝ) : DifferentiableAt ℝ G s :=
    (analyticAt_cgf (mem_exp_interior μ f hf s)).differentiableAt
  have hEnt' (s : ℝ) (hs : 0<s) : s*deriv G s - G s≤K*s^2 := by
    have hm : 0<mgf f μ s := mgf_pos (integrable_exp_comp μ f hf s)
    have h := hent s hs
    unfold exponentialEntropy at h
    change s*deriv (cgf f μ) s-cgf f μ s≤_
    rw [deriv_cgf (mem_exp_interior μ f hf s)]
    apply (mul_le_mul_iff_of_pos_right hm).mp
    calc
      _ = s*(∫ x,f x*Real.exp (s*f x) ∂μ)-cgf f μ s*mgf f μ s := by
        field_simp
      _ ≤ _ := h
  have hq (s : ℝ) (hs : 0<s) :
      HasDerivAt q ((deriv G s*s-G s)/s^2-K) s := by
    have h := ((hDiff s).hasDerivAt.div (hasDerivAt_id s) hs.ne').sub ((hasDerivAt_id s).const_mul K)
    simpa only [q,id_eq,mul_one] using h
  have hanti : AntitoneOn q (Ioi (0:ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun s hs => (hq s hs).continuousAt.continuousWithinAt)
    · intro s hs
      exact (hq s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : 0<s := interior_subset hs
      rw [(hq s hs').deriv]
      have he := (div_le_iff₀ (sq_pos_of_pos hs')).mpr
        (by simpa only [mul_comm (deriv G s) s] using hEnt' s hs')
      exact sub_nonpos.mpr (by simpa only [mul_comm (deriv G s) s] using he)
  have hG0 : G 0=0 := cgf_zero
  have hGd : HasDerivAt G (∫ x,f x ∂μ) 0 := by
    have he : deriv G 0 = ∫ x,f x ∂μ := by
      unfold G
      rw [deriv_cgf_zero (mem_exp_interior μ f hf 0)]
      simp [Measure.real]
    rw [←he]
    exact (hDiff 0).hasDerivAt
  have hq0 : Tendsto q (𝓝[>] (0:ℝ)) (𝓝 (∫ x,f x ∂μ)) := by
    have hc : Continuous (fun s : ℝ => K*s) := continuous_const.mul continuous_id
    have hk : Tendsto (fun s : ℝ => K*s) (𝓝[>] (0:ℝ)) (𝓝 (K*0)) :=
      (hc.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    have h := hGd.tendsto_slope_zero_right.sub hk
    simpa only [q,zero_add,hG0,sub_zero,smul_eq_mul,div_eq_inv_mul,mul_zero] using h
  have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), q t≤q s := by
    have hpos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0<s := self_mem_nhdsWithin
    have hlt : ∀ᶠ s in 𝓝[>] (0:ℝ), s<t := nhdsWithin_le_nhds (gt_mem_nhds ht)
    filter_upwards [hpos,hlt] with s hs hst
    exact hanti hs ht hst.le
  have hle := ge_of_tendsto hq0 hev
  have hd : G t/t≤(∫ x,f x ∂μ)+K*t := by
    change G t/t-K*t≤_ at hle
    linarith
  calc
    _ ≤ ((∫ x,f x ∂μ)+K*t)*t := (div_le_iff₀ ht).mp hd
    _ = _ := by ring

/-- Chernoff optimization after the rigorous Herbst integration. -/
theorem measure_upper_tail_of_exponentialEntropy (f : X→ℝ) (hf : Continuous f) (K : ℝ) (hK : 0<K)
    (hent : ∀ t>0, exponentialEntropy μ f t≤K*t^2*mgf f μ t) (δ : ℝ) (hδ : 0<δ) :
    μ {x | (∫ y,f y ∂μ)+δ≤f x} ≤ ENNReal.ofReal (Real.exp (-δ^2/(4*K))) := by
  let u := δ/(2*K)
  have hu : 0<u := div_pos hδ (mul_pos (by norm_num) hK)
  have hc := measure_ge_le_exp_cgf (μ:=μ) (X:=f) ((∫ y,f y ∂μ)+δ) hu.le
    (integrable_exp_comp μ f hf u)
  have hb := cgf_le_of_exponentialEntropy μ f hf K hent u hu
  have he : -u*((∫ y,f y ∂μ)+δ)+(u*(∫ y,f y ∂μ)+K*u^2)=-δ^2/(4*K) := by
    dsimp only [u]
    field_simp
    ring
  have hh : μ.real {x | (∫ y,f y ∂μ)+δ≤f x}≤Real.exp (-δ^2/(4*K)) := by
    refine hc.trans (Real.exp_le_exp.mpr ?_)
    rw [←he]
    exact add_le_add_right hb _
  rw [←ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal hh

#print axioms cgf_le_of_exponentialEntropy
#print axioms measure_upper_tail_of_exponentialEntropy

end
end SeparableVolume
