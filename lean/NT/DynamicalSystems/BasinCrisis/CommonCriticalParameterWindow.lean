import NT.DynamicalSystems.BasinCrisis.FrozenBandCubicBounds

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

open Set Filter Function
open scoped Topology
noncomputable section

theorem critical_parameter_seed_error {s α D : ℝ} {x : NewtonLimitState s}
    (Y : x.AnalyticRead) (hRoom : dist x (newtonActiveSeed s α)≤D) :
    |Y.criticalHeightParameter|≤D ∧ |Y.criticalAngleParameter-α|≤D := by
  obtain ⟨_,_,_,hμ,hν⟩ := newtonActive_dist_components hRoom
  change ‖x.2.2.2.1-0‖≤D at hμ
  change ‖x.2.2.2.2-(α:ℂ)‖≤D at hν
  refine ⟨?_,?_⟩
  · exact (Complex.abs_re_le_norm _).trans (by simpa only [sub_zero] using hμ)
  · have h := (Complex.abs_re_le_norm (x.2.2.2.2-(α:ℂ))).trans hν
    simpa only [criticalAngleParameter,Complex.sub_re,Complex.ofReal_re] using h

/-- One seed-angle interval and a two-sided height window keep
all admissible continued parameters inside the same reference
tolerances and the same unmodified slab. -/
theorem common_critical_parameter_window
    (s R ν₀ νlo νhi ε ρ t near : ℝ)
    (hR : 2<R) (hνlo : νlo<ν₀) (hνhi : ν₀<νhi) (hρ : 0<ρ)
    (ht : 0<t) (hNear : 0<near) :
    ∃ a>0, ∀ {α D : ℝ} {x : NewtonLimitState s} (Y : x.AnalyticRead),
      |α-ν₀|≤a → D≤a → dist x (newtonActiveSeed s α)≤D →
      newtonAxisJetFactor 3 s*D≤t ∧ D<1 ∧ D<R ∧
      Y.criticalAngleParameter∈Ioo νlo νhi ∧
      ∀ μ : ℝ, |μ-Y.criticalHeightParameter|≤a →
        |μ|≤1 ∧ |μ|≤ρ ∧ max |Y.criticalAngleParameter-ν₀| |ε*(0-μ)|≤near ∧
        D+max (Real.exp D*2) |μ-Y.criticalHeightParameter|<R := by
  let f (r : ℝ) := r+max (Real.exp r*2) r
  have hf : Continuous f := by unfold f; fun_prop
  have h0 : f 0=2 := by norm_num [f]
  obtain ⟨b,hb,hClose⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x:=0))
    (R-2) (sub_pos.mpr hR)
  let C := max 1 (newtonAxisJetFactor 3 s)
  have hC : 1≤C := le_max_left _ _
  let J := max 1 |ε|
  have hJ : 1≤J := le_max_left _ _
  let u := min (min (b/2) (1/4)) (min (ρ/2) (t/C))
  let v := min ((ν₀-νlo)/4) (min ((νhi-ν₀)/4) (near/(2*J)))
  let a := min u v
  have hu : 0<u := lt_min (lt_min (half_pos hb) (by norm_num))
    (lt_min (half_pos hρ) (div_pos ht (zero_lt_one.trans_le hC)))
  have hJ₀ : 0<J := zero_lt_one.trans_le hJ
  have hv : 0<v := lt_min (div_pos (sub_pos.mpr hνlo) (by norm_num))
    (lt_min (div_pos (sub_pos.mpr hνhi) (by norm_num)) (div_pos hNear (by positivity)))
  have ha : 0<a := lt_min hu hv
  have hau : a≤u := min_le_left _ _
  have hav : a≤v := min_le_right _ _
  have hab : a<b := ((hau.trans (min_le_left _ _)).trans (min_le_left _ _)).trans_lt (half_lt_self hb)
  have ha₁ : a≤1/4 := (hau.trans (min_le_left _ _)).trans (min_le_right _ _)
  have haρ : a≤ρ/2 := (hau.trans (min_le_right _ _)).trans (min_le_left _ _)
  have haC : a≤t/C := (hau.trans (min_le_right _ _)).trans (min_le_right _ _)
  have halo : a≤(ν₀-νlo)/4 := hav.trans (min_le_left _ _)
  have hahi : a≤(νhi-ν₀)/4 := (hav.trans (min_le_right _ _)).trans (min_le_left _ _)
  have haneq : a≤near/(2*J) := (hav.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hFa : f a<R := by
    have hdist : dist a 0<b := by simpa only [Real.dist_eq,sub_zero,abs_of_nonneg ha.le] using hab
    have hh := hClose hdist
    rw [h0,Real.dist_eq] at hh
    linarith only [le_abs_self (f a-2),hh]
  refine ⟨a,ha,fun {α D x} Y hα hD hRoom => ?_⟩
  have hD₀ : 0≤D := dist_nonneg.trans hRoom
  have hCost' : newtonAxisJetFactor 3 s*D≤t := by
    calc
      _ ≤ C*a := mul_le_mul (le_max_right 1 _) hD hD₀ (zero_le_one.trans hC)
      _ ≤ t := (mul_comm C a) ▸ (le_div_iff₀ (zero_lt_one.trans_le hC)).mp haC
  obtain ⟨hμ,hν⟩ := critical_parameter_seed_error Y hRoom
  have hνa : |Y.criticalAngleParameter-ν₀|≤2*a :=
    (abs_sub_le Y.criticalAngleParameter α ν₀).trans ((add_le_add (hν.trans hD) hα).trans_eq (by ring))
  refine ⟨hCost',by linarith only [hD,ha₁],by linarith only [hD,ha₁,hR],?_,?_⟩
  · have hl := (abs_le.mp hνa).1
    have hr := (abs_le.mp hνa).2
    exact ⟨by linarith only [hl,halo,hνlo],by linarith only [hr,hahi,hνhi]⟩
  · intro μ hμdist
    have hμa : |μ|≤2*a := by
      have hh := abs_sub_le μ Y.criticalHeightParameter 0
      simp only [sub_zero] at hh
      exact (hh.trans (add_le_add hμdist (hμ.trans hD))).trans_eq (two_mul a).symm
    have haJ : 2*J*a≤near := by
      rw [mul_comm]
      exact (le_div_iff₀ (mul_pos (by norm_num) (zero_lt_one.trans_le hJ))).mp haneq
    have hνNear : |Y.criticalAngleParameter-ν₀|≤near := hνa.trans
      ((mul_le_mul_of_nonneg_right (by linarith only [hJ]) ha.le).trans haJ)
    have hεNear : |ε*(0-μ)|≤near := by
      rw [abs_mul,zero_sub,abs_neg]
      exact (mul_le_mul (le_max_right 1 _) hμa (abs_nonneg _) (zero_le_one.trans hJ)).trans
        (haJ.trans_eq' (by ring))
    refine ⟨by linarith only [hμa,ha₁],by linarith only [hμa,haρ],max_le hνNear hεNear,?_⟩
    exact (add_le_add hD (max_le_max
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hD) (by norm_num)) hμdist)).trans_lt hFa

#print axioms critical_parameter_seed_error
#print axioms common_critical_parameter_window

end
end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end BasinCrisis
