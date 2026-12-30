import Witness.FlipChordJetBounds
import Mathlib.Analysis.Calculus.DSlope

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

private theorem dslope_close {F G : ℝ→ℝ} {C x y : ℝ} (hx : |x|<1) (hy : |y|<1)
    (h : ∀ t : ℝ, |t|<1 → DifferentiableAt ℝ F t ∧ DifferentiableAt ℝ G t ∧
      |deriv F t-deriv G t|≤C) :
    |dslope F x y-dslope G x y|≤C := by
  have aux (a b : ℝ) (ha : |a|<1) (hb : |b|<1) (hab : a<b) :
      |slope F a b-slope G a b|≤C := by
    have hI (t : ℝ) (ht : t∈Icc a b) : |t|<1 := abs_lt.mpr
      ⟨(abs_lt.mp ha).1.trans_le ht.1,ht.2.trans_lt (abs_lt.mp hb).2⟩
    have hd (t : ℝ) (ht : t∈Icc a b) : DifferentiableAt ℝ (F-G) t :=
      (h t (hI t ht)).1.sub (h t (hI t ht)).2.1
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope' (F-G) hab
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ioo_subset_Icc_self ht)).differentiableWithinAt)
    obtain ⟨hF,hG,hb⟩ := h t (hI t (Ioo_subset_Icc_self ht))
    rw [←deriv_sub hF hG,he] at hb
    rwa [show slope F a b-slope G a b=slope (F-G) a b by simp only [slope_def_field,Pi.sub_apply]; ring]
  rcases eq_or_ne y x with e|e
  · rw [e,dslope_same,dslope_same]; exact (h x hx).2.2
  rw [dslope_of_ne _ e,dslope_of_ne _ e]
  rcases e.lt_or_gt with hlt|hlt
  · rw [slope_comm F,slope_comm G]; exact aux y x hy hx hlt
  exact aux x y hx hy hlt

theorem moving_spatial_chords {ι : Type*} {l : Filter ι}
    {p : WienerCoeffs} {q : ι→WienerCoeffs} {x : ℝ} {y : ι→ℝ}
    (hx : |x|<1) (hp : Tendsto q l (𝓝 p)) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i => dslope (lanfordRealCoeffMap (q i)) x (y i)) l (𝓝 (deriv (lanfordRealCoeffMap p) x)) ∧
    Tendsto (fun i => dslope (deriv (lanfordRealCoeffMap (q i))) x (y i)) l
      (𝓝 (deriv (deriv (lanfordRealCoeffMap p)) x)) := by
  have hg (u : WienerCoeffs) (t : ℝ) (ht : |t|<1) := lanfordRealCoeffMap_analyticAt u ht.le
  have hclose (f : WienerCoeffs→ℝ→ℝ) (hd : ∀ u t, |t|<1 → DifferentiableAt ℝ (f u) t)
      (hB : ∀ u t, |t|<1 → |deriv (f u) t-deriv (f p) t|≤8*‖u-p‖) :
      Tendsto (fun i => dslope (f (q i)) x (y i)) l (𝓝 (deriv (f p) x)) := by
    have hfix : Tendsto (fun i => dslope (f p) x (y i)) l (𝓝 (deriv (f p) x)) := by
      have h := (continuousAt_dslope_same.mpr (hd p x hx)).tendsto.comp hy
      rw [dslope_same] at h
      exact h
    have hzero : Tendsto (fun i => (8:ℝ)*‖q i-p‖) l (𝓝 0) := by
      simpa only [sub_self,norm_zero,mul_zero] using
        (hp.sub (tendsto_const_nhds (x:=p))).norm.const_mul (8:ℝ)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hy.abs.eventually (gt_mem_nhds hx),hzero.eventually (gt_mem_nhds (half_pos hε)),
      Metric.tendsto_nhds.mp hfix (ε/2) (half_pos hε)] with i hi hne he
    have hh := dslope_close (F:=f (q i)) (G:=f p) hx hi (fun t ht =>
      ⟨hd _ _ ht,hd _ _ ht,hB _ _ ht⟩)
    rw [Real.dist_eq] at he ⊢
    exact (abs_sub_le _ (dslope (f p) x (y i)) _).trans_lt
      ((add_lt_add (hh.trans_lt hne) he).trans_eq (add_halves ε))
  constructor
  · refine hclose lanfordRealCoeffMap (fun u t ht => (hg u t ht).differentiableAt) ?_
    intro u t ht
    have hh := (lanford_coeff_value_slope_errors u p ht).2
    have h3 : |t|^3≤1 := pow_le_one₀ (abs_nonneg t) ht.le
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [ht,h3]) (norm_nonneg _))
  · refine hclose (fun u => deriv (lanfordRealCoeffMap u))
      (fun u t ht => (hg u t ht).deriv.differentiableAt) ?_
    intro u t ht
    have hh := (chord_jet_bounds u p ht ht.le le_rfl le_rfl).2.2
    exact hh.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

#print axioms moving_spatial_chords
end
end FeigenbaumTangency.LanfordFlipBox
