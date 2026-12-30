import NT.Geometry.AsymptoticArea.Nesting

open Real Set Filter GromovVisual
open scoped Topology

namespace GromovArea
noncomputable section

def lc (x : ℝ) : ℝ := log (cosh x)
def lc' (x : ℝ) : ℝ := sinh x / cosh x

theorem lc_deriv (x : ℝ) : HasDerivAt lc (lc' x) x := by
  exact (hasDerivAt_cosh x).log (cosh_pos x).ne'

theorem lc'_norm (x : ℝ) : |lc' x| ≤ 1 := by
  have h := cosh_sq_sub_sinh_sq x
  have hc := cosh_pos x
  rw [lc',abs_div,abs_of_pos hc,div_le_one hc]
  exact (sq_le_sq₀ (abs_nonneg _) hc.le).mp (by
    rw [sq_abs]
    linarith only [h])

theorem lc'_lower {x : ℝ} (hx : 1 ≤ x) : (1:ℝ)/2 ≤ lc' x := by
  have hc := cosh_pos x
  have hs := hx.trans (self_le_sinh_iff.mpr (by linarith))
  have h := cosh_sq_sub_sinh_sq x
  rw [lc',le_div_iff₀ hc]
  have hQ : cosh x^2 ≤ (2*sinh x)^2 := by
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ sinh x+1 by linarith)]
  have hB : cosh x ≤ 2*sinh x := le_of_pow_le_pow_left₀ two_ne_zero (by linarith) hQ
  linarith only [hB]

theorem lc_cont : Continuous lc := continuous_iff_continuousAt.mpr fun x => (lc_deriv x).continuousAt

theorem lc_nonneg (x : ℝ) : 0 ≤ lc x := log_nonneg (one_le_cosh _)

theorem lc_strict : StrictMonoOn lc (Ici 0) := by
  intro x hx y hy h
  exact log_lt_log (cosh_pos _) (cosh_strictMonoOn hx hy h)

theorem lc_lip (x y : ℝ) : |lc x-lc y| ≤ |x-y| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (f := lc) (C := 1) (fun t _ => (lc_deriv t).differentiableAt)
    (fun t _ => by rw [(lc_deriv t).deriv,Real.norm_eq_abs]; exact lc'_norm t)
    (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using h

theorem lc_lower (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) : |x-y| ≤ 2*|lc x-lc y| := by
  have hM : MonotoneOn (fun r => lc r-r/2) (Ici 1) := by
    have hD (t : ℝ) := (lc_deriv t).sub ((hasDerivAt_id t).div_const 2)
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (hD t).continuousAt.continuousWithinAt)
      (fun t _ => (hD t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Ici] at ht
    rw [(hD t).deriv]
    linarith only [lc'_lower ht.le]
  have D (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hle : x ≤ y) :
      |x-y| ≤ 2*|lc x-lc y| := by
    have h := hM hx hy hle
    have h2 : lc x ≤ lc y := lc_strict.monotoneOn (zero_le_one.trans hx) (zero_le_one.trans hy) hle
    rw [abs_of_nonpos (sub_nonpos.mpr hle),abs_of_nonpos (sub_nonpos.mpr h2)]
    linarith only [h]
  obtain h | h := le_total x y
  · exact D x y hx hy h
  · simpa only [abs_sub_comm] using D y x hy hx h

def shell (a : ℝ) (r z : ℝ) : ℝ := lc r + lc (z-a)

theorem shell_axis (a r z θ : ℝ) : -dot (X 0 a 0) (X r z θ) = cosh r*cosh (z-a) := by
  simp [dot,X,cosh_sub]
  ring

theorem sphere_iff {a r z θ R : ℝ} :
    -dot (X 0 a 0) (X r z θ) = cosh R ↔ shell a r z = lc R := by
  rw [shell_axis,shell,lc,lc,lc,← log_mul (cosh_pos r).ne' (cosh_pos _).ne']
  exact (log_injOn_pos.eq_iff (mul_pos (cosh_pos _) (cosh_pos _)) (cosh_pos _)).symm

theorem ball_iff {a r z θ R : ℝ} :
    -dot (X 0 a 0) (X r z θ) ≤ cosh R ↔ shell a r z ≤ lc R := by
  rw [shell_axis,shell,lc,lc,lc,← log_mul (cosh_pos r).ne' (cosh_pos _).ne']
  exact (log_le_log_iff (mul_pos (cosh_pos _) (cosh_pos _)) (cosh_pos _)).symm

theorem shell_bounds {a r z : ℝ} (hr : 0 ≤ r) (hz : |z-a| ≤ 2*a) :
    lc r ≤ shell a r z ∧ shell a r z ≤ lc (r+2*a) := by
  refine ⟨le_add_of_nonneg_right (lc_nonneg _),?_⟩
  have ha : 0 ≤ 2*a := (abs_nonneg _).trans hz
  have hc : cosh (z-a) ≤ cosh (2*a) := cosh_le_cosh.mpr (by simpa [abs_of_nonneg ha] using hz)
  rw [shell,lc,lc,lc,← log_mul (cosh_pos r).ne' (cosh_pos _).ne']
  apply log_le_log (mul_pos (cosh_pos _) (cosh_pos _))
  calc
    _ ≤ cosh r*cosh (2*a) := mul_le_mul_of_nonneg_left hc (cosh_pos _).le
    _ ≤ cosh (r+2*a) := by
      rw [cosh_add]
      exact le_add_of_nonneg_right (mul_nonneg (sinh_nonneg_iff.mpr hr) (sinh_nonneg_iff.mpr ha))

def planeZ (a : ℝ) (up : Bool) : ℝ := if up then a else -a

structure EndData (a b : ℝ) (z : ℝ → ℝ) where
  b_nonneg : 0 ≤ b
  z_bounds : ∀ r ≥ b, |z r-a| ≤ 2*a
  z_cont : ContinuousOn z (Ici b)
  shell_mono : ∃ T ≥ b, StrictMonoOn (fun r => shell a r (z r)) (Ici T)

structure Cut (a b R : ℝ) (z : ℝ → ℝ) where
  r : ℝ
  admissible : b ≤ r
  lower : R-2*a ≤ r
  upper : r ≤ R
  onSphere : shell a r (z r) = lc R
  inside : ∀ u ≥ b, shell a u (z u) ≤ lc R ↔ u ≤ r
  boundary : ∀ u ≥ b, shell a u (z u) = lc R ↔ u = r

theorem EndData.cut {a b : ℝ} {z : ℝ → ℝ} (D : EndData a b z) :
    ∀ᶠ R : ℝ in atTop, Nonempty (Cut a b R z) := by
  obtain ⟨T,hT,hM⟩ := D.shell_mono
  have ha : 0 ≤ 2*a := (abs_nonneg _).trans (D.z_bounds b le_rfl)
  have hT0 : 0 ≤ T := D.b_nonneg.trans hT
  filter_upwards [eventually_gt_atTop (T+2*a)] with R hR
  have hTR : T < R-2*a := by linarith
  have hBR : b ≤ R-2*a := hT.trans hTR.le
  have hRR : R-2*a ≤ R := by linarith
  have hC : ContinuousOn (fun r => shell a r (z r)) (Icc (R-2*a) R) :=
    (lc_cont.continuousOn.add (lc_cont.comp_continuousOn (D.z_cont.sub continuousOn_const))).mono
      (fun _ hr => hBR.trans hr.1)
  have hI : lc R ∈ Icc (shell a (R-2*a) (z (R-2*a))) (shell a R (z R)) := by
    have h := (shell_bounds (D.b_nonneg.trans hBR) (D.z_bounds _ hBR)).2
    rw [sub_add_cancel] at h
    exact ⟨h,(shell_bounds (D.b_nonneg.trans (hBR.trans hRR)) (D.z_bounds _ (hBR.trans hRR))).1⟩
  obtain ⟨r,hr,hS⟩ := intermediate_value_Icc hRR hC hI
  have hrT : T ≤ r := hTR.le.trans hr.1
  have Aux (u : ℝ) (hu : b ≤ u) (hsmall : u < T) : shell a u (z u) < lc R := by
    apply (shell_bounds (D.b_nonneg.trans hu) (D.z_bounds _ hu)).2.trans_lt
    apply lc_strict
    · change 0 ≤ u+2*a; linarith only [ha,D.b_nonneg,hu]
    · change 0 ≤ R; linarith only [hT0,ha,hR]
    · linarith only [hsmall,hR]
  refine ⟨⟨r,hBR.trans hr.1,hr.1,hr.2,hS,?_,?_⟩⟩
  · intro u hu
    by_cases h : u < T
    · exact iff_of_true (Aux u hu h).le (h.le.trans hrT)
    · rw [← hS]
      exact hM.le_iff_le (le_of_not_gt h) hrT
  · intro u hu
    by_cases h : u < T
    · exact iff_of_false (Aux u hu h).ne (h.trans_le hrT).ne
    · rw [← hS]
      exact ⟨hM.injOn (le_of_not_gt h) hrT,fun h => congrArg (fun u => shell a u (z u)) h⟩

theorem speed_fast (b : ℝ) (hb : 0 < b) :
    ∃ K>0, ∀ r≥b+1, speed b r ≤ K*exp (-2*r) ∧
      cosh r*speed b r ≤ K*exp (-2*r) := by
  let r₀ := b+1
  have hr₀ : b<r₀ := by dsimp [r₀]; linarith
  let K := exp (2*r₀)*(cosh r₀*speed b r₀)
  have hK : 0<K := mul_pos (exp_pos _) (mul_pos (cosh_pos _) (speed_pos hb hr₀))
  refine ⟨K,hK,fun r hr => ?_⟩
  have h := scaled_speed_decay hb hr₀ hr
  have he : exp (-2*(r-r₀))*(cosh r₀*speed b r₀)=K*exp (-2*r) := by
    dsimp [K]
    rw [show -2*(r-r₀) = 2*r₀ + -2*r by ring,exp_add]
    ring
  rw [he] at h
  exact ⟨(le_mul_of_one_le_left (speed_pos hb (hr₀.trans_le hr)).le (one_le_cosh _)).trans h,h⟩

theorem tail_fast (b : ℝ) (hb : 0 < b) :
    ∃ K>0, ∀ r≥b+1, tail b r ≤ K*exp (-3*r) := by
  obtain ⟨K,hK,h⟩ := speed_fast b hb
  refine ⟨K,hK,fun r hr => ?_⟩
  have hcosh : exp r/2 ≤ cosh r := by rw [cosh_eq]; linarith only [(exp_pos (-r)).le]
  have hr' : b<r := by linarith
  have hB := tail_le_speed_half hb hr'
  have hC := mul_le_mul_of_nonneg_left hB (cosh_pos r).le
  have hT := tail_pos hb hr' (speed_integrable hb.le)
  have h0 := mul_le_mul_of_nonneg_right hcosh hT.le
  have hD := h0.trans hC
  have hh := (h r hr).2
  have hpos := exp_pos r
  have hDiv : tail b r ≤ (K*exp (-2*r))/exp r := (le_div_iff₀ hpos).mpr (by
    nlinarith only [hD,hh])
  rw [div_eq_mul_inv,mul_assoc,← exp_neg,← exp_add,show -2*r+-r= -3*r by ring] at hDiv
  exact hDiv

theorem zEnd_cont {a b : ℝ} (hb : 0 ≤ b) (up : Bool) : ContinuousOn (zEnd a b up) (Ici b) := by
  have H : ContinuousOn (fun r => a-tail b r) (Ici b) := continuousOn_const.sub (tail_cont hb)
  cases up
  · change ContinuousOn (fun r => -(a-tail b r)) (Ici b)
    exact H.neg
  · exact H

theorem zEnd_deriv {a b r : ℝ} (hb : 0<b) (hr : b<r) (up : Bool) :
    HasDerivAt (zEnd a b up) (if up then speed b r else -speed b r) r := by
  cases up
  · simpa [zEnd] using ((tail_deriv hb hr).const_sub a).neg
  · simpa [zEnd] using (tail_deriv hb hr).const_sub a

theorem cat_end_data {a b : ℝ} (hb : 0<b) (ha : opening b=a) (up : Bool) :
    EndData a b (zEnd a b up) := by
  refine ⟨hb.le,?_,zEnd_cont hb.le up,?_⟩
  · intro r hr
    have h := zEnd_bounds hb hr ha up
    exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2,opening_pos hb,ha]⟩
  · obtain ⟨K,hK,h⟩ := speed_fast b hb
    have hL : Tendsto (fun r : ℝ => K*exp (-2*r)) atTop (𝓝 0) := by
      have hN : Tendsto (fun r : ℝ => -2*r) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by norm_num)
      simpa using (tendsto_exp_atBot.comp hN).const_mul K
    obtain ⟨T,hT⟩ := eventually_atTop.mp (hL.eventually_lt_const (by norm_num : (0:ℝ)<1/4))
    let U := max T (max (b+1) 1)
    have hBU : b≤U := (show b≤b+1 by linarith).trans ((le_max_left _ _).trans (le_max_right _ _))
    refine ⟨U,hBU,strictMonoOn_of_deriv_pos (convex_Ici _)
      ((lc_cont.continuousOn.add (lc_cont.comp_continuousOn ((zEnd_cont hb.le up).sub
        continuousOn_const))).mono (Ici_subset_Ici.mpr hBU)) ?_⟩
    intro r hr
    rw [interior_Ici] at hr
    have hrb := hBU.trans_lt hr
    have hDR := (lc_deriv r).add ((lc_deriv (zEnd a b up r-a)).comp r
      ((zEnd_deriv (a := a) hb hrb up).sub_const a))
    have hspeed := (h r ((le_max_left _ _).trans ((le_max_right _ _).trans hr.le))).1.trans_lt
      (hT r ((le_max_left _ _).trans hr.le))
    have hlow := lc'_lower ((le_max_right _ _).trans ((le_max_right _ _).trans hr.le))
    have hbd := lc'_norm (zEnd a b up r-a)
    have hsp := speed_pos hb hrb
    change HasDerivAt (fun r => shell a r (zEnd a b up r)) _ r at hDR
    rw [hDR.deriv]
    have h₁ := (abs_le.mp hbd).1
    have h₂ := (abs_le.mp hbd).2
    have hC := mul_le_mul_of_nonneg_right h₁ hsp.le
    have hD := mul_le_mul_of_nonneg_right h₂ hsp.le
    cases up <;> simp at * <;> nlinarith only [hlow,hspeed,hC,hD]

theorem plane_end_data {a : ℝ} (ha : 0<a) (up : Bool) :
    EndData a 0 (fun _ => planeZ a up) := by
  refine ⟨le_rfl,?_,continuousOn_const,⟨0,le_rfl,?_⟩⟩
  · intro r hr
    cases up
    · simp [planeZ,show -a-a = -(2*a) by ring,abs_of_pos (show 0<2*a by positivity)]
    · simp [planeZ,ha.le]
  · intro r hr t ht h
    have hh := lc_strict hr ht h
    unfold shell
    linarith only [hh]

#print axioms EndData.cut
#print axioms cat_end_data

end
end GromovArea
