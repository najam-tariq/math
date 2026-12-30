import Witness.FlipMovingIdentity

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

private theorem scalar_error {l : Filter ℝ} {U V U' b' W b d : ℝ→ℝ} {A B W₀ D : ℝ}
    (hb' : Tendsto b' l (𝓝 B)) (hw : Tendsto W l (𝓝 W₀))
    (hbt : Tendsto b l (𝓝 B)) (hd : Tendsto d l (𝓝 D))
    (hu : IsBoundedUnder (· ≤ ·) l (norm ∘ U))
    (hv : IsBoundedUnder (· ≤ ·) l (norm ∘ V))
    (hu' : IsBoundedUnder (· ≤ ·) l (norm ∘ U')) :
    Tendsto (fun t => (b' t-B)*U' t+(W t*b t+A*d t-(W₀*B+A*D))*U t+(W t-W₀)*V t) l (𝓝 0) := by
  have e₁ := hb'.sub_const B
  have e₂ := ((hw.mul hbt).add (hd.const_mul A)).sub_const (W₀*B+A*D)
  have e₃ := hw.sub_const W₀
  rw [sub_self] at e₁ e₂ e₃
  simpa only [zero_add] using ((e₁.zero_mul_isBoundedUnder_le hu').add
    (e₂.zero_mul_isBoundedUnder_le hu)).add (e₃.zero_mul_isBoundedUnder_le hv)

set_option maxHeartbeats 420000 in
theorem moving_slope_limit {Q : ℝ→WienerCoeffs} {X : ℝ→ℝ} {s : ℝ}
    (hQ : ContinuousAt Q s) (hX : ContinuousAt X s)
    (hx : |X s|<1) (hy : |lanfordRealCoeffMap (Q s) (X s)|<1)
    (hcycle : ∀ᶠ t in 𝓝 s, lanfordRealCoeffMap (Q t) (lanfordRealCoeffMap (Q t) (X t))=X t)
    (hflip : twiceSlope (Q s) (X s)= -1)
    (hb : ∃ M : ℝ, ∀ᶠ t in 𝓝[≠] s, ‖slope Q s t‖≤M) :
    Tendsto (fun t => slope (fun r => twiceSlope (Q r) (X r)) s t-
      contactForm (Q s) (slope Q s t) (X s)) (𝓝[≠] s) (𝓝 0) := by
  let x := X s
  let F := lanfordRealCoeffMap (Q s)
  let y := F x
  let Y := fun t => lanfordRealCoeffMap (Q t) (X t)
  let U := fun t => lanfordRealCoeffDirection (slope Q s t)
  let A := deriv F x
  let B := deriv F y
  let C := deriv (deriv F) x
  let D := deriv (deriv F) y
  let b' := fun t => deriv (lanfordRealCoeffMap (Q t)) (Y t)
  let a := fun t => spatialChord (Q t) x (X t)
  let b := fun t => spatialChord (Q t) y (Y t)
  let c := fun t => slopeChord (Q t) x (X t)
  let d := fun t => slopeChord (Q t) y (Y t)
  let W := fun t => motionWeight A (b' t) (c t) (d t) (a t) (b t)
  let W₀ := motionWeight A B C D A B
  let l := 𝓝[≠] s
  have hq : Tendsto Q l (𝓝 (Q s)) := hQ.tendsto.mono_left nhdsWithin_le_nhds
  have hxt : Tendsto X l (𝓝 x) := hX.tendsto.mono_left nhdsWithin_le_nhds
  have hyt : Tendsto Y l (𝓝 y) :=
    by simpa only [comp_def,Y,y,F,x] using (lanford_coefficient_map_joint_continuousAt (Q s) hx).tendsto.comp (hq.prodMk_nhds hxt)
  have hb' : Tendsto b' l (𝓝 B) :=
    by simpa only [comp_def,b',B,y,F,x] using (lanford_coefficient_slope_joint_continuousAt (Q s) hy).tendsto.comp (hq.prodMk_nhds hyt)
  have ha : Tendsto a l (𝓝 A) := (moving_spatial_chords hx hq hxt).1
  have hc : Tendsto c l (𝓝 C) := (moving_spatial_chords hx hq hxt).2
  have hbt : Tendsto b l (𝓝 B) := (moving_spatial_chords hy hq hyt).1
  have hd : Tendsto d l (𝓝 D) := (moving_spatial_chords hy hq hyt).2
  have hden : 1-B*A≠0 := by rw [show B*A= -1 from hflip]; norm_num
  have hlim := (tendsto_const_nhds (x:=(1:ℝ))).sub (hbt.mul ha)
  have hw : Tendsto W l (𝓝 W₀) :=
    ((hb'.mul hc).add ((hd.const_mul A).mul ha)).div hlim hden
  obtain ⟨M,hM⟩ := hb
  have hU (u : ℝ) (hu : |u|<1) :
      IsBoundedUnder (· ≤ ·) l (norm ∘ fun t => U t u) ∧
      IsBoundedUnder (· ≤ ·) l (norm ∘ fun t => deriv (U t) u) := by
    constructor
    · apply isBoundedUnder_of_eventually_le (a:=2*M)
      filter_upwards [hM] with t ht
      rw [comp_apply,Real.norm_eq_abs]
      exact (direction_bounds (slope Q s t) hu).1.trans (mul_le_mul_of_nonneg_left ht (by norm_num))
    · apply isBoundedUnder_of_eventually_le (a:=2*M)
      filter_upwards [hM] with t ht
      rw [comp_apply,Real.norm_eq_abs]
      exact (direction_bounds (slope Q s t) hu).2.trans (mul_le_mul_of_nonneg_left ht (by norm_num))
  have herr := scalar_error (U:=fun t => U t x) (V:=fun t => U t y)
    (U':=fun t => deriv (U t) x) (A:=A) hb' hw hbt hd (hU x hx).1 (hU y hy).1 (hU x hx).2
  refine herr.congr' ?_
  filter_upwards [hlim.eventually_ne hden,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hcycle]
    with t hne ht he
  rw [slope_def_field]
  exact (moving_slope_identity Q (show t≠s from ht) hx hy hcycle.self_of_nhds he hflip hne).symm

#print axioms moving_slope_limit
end
end FeigenbaumTangency.LanfordFlipBox
