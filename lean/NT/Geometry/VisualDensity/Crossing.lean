import NT.Shared.VisualGeometry.Profile
import NT.Shared.VisualGeometry.Lorentz

open Real Set Filter
open scoped Topology

namespace GromovVisual
noncomputable section

def slope (r : ℝ) : ℝ := sinh r / cosh r

theorem slope_pos {r : ℝ} (hr : 0 < r) : 0 < slope r :=
  div_pos (sinh_pos_iff.mpr hr) (cosh_pos _)

theorem slope_lt_one (r : ℝ) : slope r < 1 :=
  (div_lt_one (cosh_pos _)).mpr (sinh_lt_cosh r)

theorem slope_limit : Tendsto slope atTop (𝓝 1) := by
  have he : Tendsto (fun r : ℝ => exp (-r)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hn : Tendsto (fun r : ℝ => exp (-r) / cosh r) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => div_nonneg (exp_pos _).le (cosh_pos _).le) (fun r => ?_) he
    exact div_le_self (exp_pos _).le (one_le_cosh r)
  have hc : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h2 := hc.sub hn
  have heq (r : ℝ) : 1-exp (-r)/cosh r = slope r := by
    rw [slope,← cosh_sub_sinh]
    field_simp [(cosh_pos r).ne']
    ring
  simpa only [sub_zero] using h2.congr heq

theorem cosh_large : Tendsto cosh atTop atTop := by
  have hh := tendsto_exp_atTop.atTop_div_const (show (0:ℝ)<2 by norm_num)
  refine tendsto_atTop_mono (fun r => ?_) hh
  rw [cosh_eq]; linarith only [(exp_pos (-r)).le]

theorem exists_mirror {d : ℝ} (hd : 0 < d) :
    ∃ L>0, 1 / cosh d < slope L := by
  have hc : 1 / cosh d < 1 := (div_lt_one (cosh_pos _)).mpr (one_lt_cosh.mpr hd.ne')
  exact ((slope_limit.eventually_const_lt hc).and (eventually_gt_atTop 0)).exists.imp
    (fun x ⟨h,hp⟩ => ⟨hp,h⟩)

theorem cosh_sinh_large {d : ℝ} (hd : 0 < d) {z : ℝ → ℝ}
    (hz : Tendsto z atTop (𝓝 0)) :
    ∀ᶠ r : ℝ in atTop, 2 < cosh r * sinh (z r + d) := by
  have hs : 0 < sinh (d/2) := sinh_pos_iff.mpr (by linarith)
  have hz' := hz.eventually_const_lt (show -d/2 < 0 by linarith)
  filter_upwards [hz',cosh_large.eventually_gt_atTop (2 / sinh (d/2))] with r hr hr'
  have h1 := (div_lt_iff₀ hs).mp hr'
  have h2 : sinh (d/2) ≤ sinh (z r + d) := sinh_le_sinh.mpr (by linarith)
  exact h1.trans_le (mul_le_mul_of_nonneg_left h2 (cosh_pos _).le)

def meridian (r z θ p : ℝ) : Vec := Xr r z θ + p • Xz r z

def tangentSpan (v u : Vec) : Set Vec := {x | ∃ a b : ℝ, x = a • v + b • u}

theorem meridian_coord_pos {b r z θ : ℝ} (hb : 0 < b) (hr : b < r)
    (hz : z < 0) (ht : -z ≤ speed b r/2) : 0 < meridian r z θ (speed b r) 3 := by
  have hp := speed_pos hb hr
  have hs := sinh_le_mul_cosh (neg_nonneg.mpr hz.le)
  rw [sinh_neg,cosh_neg] at hs
  have hg := mul_le_mul_of_nonneg_right hs (sinh_nonneg_iff.mpr (hb.trans hr).le)
  have h0 : (-z)*sinh r ≤ (speed b r/2)*cosh r :=
    mul_le_mul ht (sinh_lt_cosh r).le (sinh_nonneg_iff.mpr (hb.trans hr).le) (by positivity)
  have h1 := mul_le_mul_of_nonneg_right h0 (cosh_pos z).le
  have h2 := mul_pos hp (mul_pos (cosh_pos r) (cosh_pos z))
  simp [meridian,Xr,Xz,Pi.add_apply]
  nlinarith only [hg,h1,h2]

theorem mirror_not_in_tangent {r z θ p L : ℝ} (hL : 0 < L)
    (h : 0 < meridian r z θ p 3) :
    E L ∉ tangentSpan (meridian r z θ p) (Xθ r θ) := by
  rintro ⟨u,v,he⟩
  have h3 := congrFun he 3
  have h0 := congrFun he 0
  simp [E,Pi.add_apply,Xθ] at h3 h0
  have hu := h3.resolve_right h.ne'
  rw [hu,zero_mul] at h0
  exact (sinh_pos_iff.mpr hL).ne' h0

theorem angular_dot_mirror {r θ L : ℝ} (hr : 0 < r) (hθ : 0 < sin θ) :
    dot (Xθ r θ) (E L) ≠ 0 := by
  simp [dot,Xθ,E,(sinh_pos_iff.mpr hr).ne',hθ.ne',(cosh_pos L).ne']

theorem angular_reflection_outside {v u e : Vec} (he : e ∉ tangentSpan v u) (hu : dot u e≠0) :
    J e u ∉ tangentSpan v u := by
  rintro ⟨c,d,h⟩
  let m := 2*dot u e
  have hm : m ≠ 0 := mul_ne_zero two_ne_zero hu
  refine he ⟨-c/m,(1-d)/m,?_⟩
  ext i
  have hi := congrFun h i
  change u i-m*e i=c*v i+d*u i at hi
  change e i=(-c/m)*v i+((1-d)/m)*u i
  field_simp [hm]
  nlinarith only [hi]

def mirrorCos (L r z : ℝ) : ℝ := slope L * cosh z / slope r

theorem mirrorCos_limit (L : ℝ) {z : ℝ → ℝ} (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun r => mirrorCos L r (z r)) atTop (𝓝 (slope L)) := by
  have hc := (continuous_cosh.continuousAt (x := 0)).tendsto.comp hz
  simpa [mirrorCos] using (hc.const_mul (slope L)).div slope_limit one_ne_zero

theorem fixed_angle {L r z : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hc : mirrorCos L r z < 1) :
    ∃ θ, 0 < sin θ ∧ dot (X r z θ) (E L) = 0 := by
  have hp : 0 < mirrorCos L r z :=
    div_pos (mul_pos (slope_pos hL) (cosh_pos _)) (slope_pos hr)
  refine ⟨arccos (mirrorCos L r z),?_,?_⟩
  · rw [sin_arccos,sqrt_pos]
    nlinarith only [(mul_pos (sub_pos.mpr hc) (show 0 < 1+mirrorCos L r z by linarith))]
  · rw [dot_mirror,cos_arccos (by linarith) hc.le]
    unfold mirrorCos slope
    field_simp [(cosh_pos r).ne',(cosh_pos L).ne',(sinh_pos_iff.mpr hr).ne']
    ring

theorem observer_crossing {b L r : ℝ} (hb : 0 < b) (hL : 0 < L) (hr : b < r)
    (hz : height b r < 0) (hc : mirrorCos L r (height b r) < 1) :
    ∃ θ, let z := height b r
      dot (X r z θ) (E L) = 0 ∧ X r z θ ∉ plane (N 0) ∧
      J (E L) (Xθ r θ) ∉ tangentSpan (meridian r z θ (speed b r)) (Xθ r θ) := by
  obtain ⟨θ,hθ,hfix⟩ := fixed_angle hL (hb.trans hr) hc
  refine ⟨θ,hfix,?_,?_⟩
  · intro hp
    have h := hp.2
    rw [dot_plane,sub_zero] at h
    exact (mul_ne_zero (cosh_pos _).ne' (ne_of_lt (sinh_neg_iff.mpr hz))) h
  · apply angular_reflection_outside
      (mirror_not_in_tangent hL (meridian_coord_pos hb hr hz _))
      (angular_dot_mirror (hb.trans hr) hθ)
    simpa [height] using tail_le_speed_half hb hr

#print axioms observer_crossing

end
end GromovVisual
