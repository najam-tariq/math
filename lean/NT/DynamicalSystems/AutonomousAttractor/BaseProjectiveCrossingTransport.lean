import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveScheduledSeedVisits

namespace AutonomousStrange.BaseProjective

open Set Function
open scoped BigOperators NNReal
noncomputable section

private def sineLipschitzConstant : ℝ≥0 := ⟨2*Real.pi,by positivity⟩

/-- The exact sine forcing has the same Lipschitz bound on the
quotient circle as on the line. -/
theorem baseSine_lipschitz_bound : LipschitzWith sineLipschitzConstant BaseSine.sine := by
  let f (u : ℝ) := Real.sin (2*Real.pi*u)
  have hScale : LipschitzWith sineLipschitzConstant (fun u : ℝ => 2*Real.pi*u) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    change |2*Real.pi*u-2*Real.pi*v| ≤ (2*Real.pi)*|u-v|
    rw [←mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity)]
  have hPer : Periodic f 1 := by
    intro u
    unfold f
    rw [mul_add,mul_one,Real.sin_add_two_pi]
  have hL : LipschitzWith sineLipschitzConstant f := by
    simpa only [f,Function.comp_def,one_mul] using Real.lipschitzWith_sin.comp hScale
  have he : hPer.lift=BaseSine.sine := by
    funext x
    obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (circleTest_coe true u).symm
  rw [←he]
  exact periodic_lift_lipschitz hPer hL

/-- A concrete global torus distortion bound for transporting a
checked strip crossing through a shorter forward return. -/
theorem scaledBaseReturn_lipschitz_bound (b α τ : ℝ) (hb₀ : 0<b) (hb : 24 ≤ b) :
    LipschitzWith ⟨b^5,by positivity⟩
      (baseReturn (α,scaleAnisotropy b hb₀,τ) : Torus→Torus) := by
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  have hb₁ : 1 ≤ b := by linarith
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have hChord (θ x y : UnitAddCircle) : dist (fiberForward p θ x) (fiberForward p θ y) ≤
      (2*b^4)*dist x y := by
    have h := scaledFiberForward_chord_global b α τ hb₀ hb₁ θ x y
    calc
      _ ≤ fiberChord (fiberForward p θ x) (fiberForward p θ y)/4 := fiber_dist_le_chord _ _
      _ ≤ (b^4*fiberChord x y)/4 := div_le_div_of_nonneg_right h (by norm_num)
      _ ≤ (b^4*(2*Real.pi*dist x y))/4 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (fiberChord_le_dist x y) (by positivity)) (by norm_num)
      _ = (Real.pi/2)*(b^4*dist x y) := by ring
      _ ≤ 2*(b^4*dist x y) := mul_le_mul_of_nonneg_right
        (by linarith only [Real.pi_lt_four]) (by positivity)
      _ = _ := by ring
  have hKick (θ ψ x : UnitAddCircle) : dist (fiberForward p θ x) (fiberForward p ψ x) ≤
      (2*Real.pi)*dist θ ψ := by
    change dist (stretch p.2.1 x+BaseSine.forcing θ+(τ:UnitAddCircle))
      (stretch p.2.1 x+BaseSine.forcing ψ+(τ:UnitAddCircle)) ≤ _
    rw [dist_add_right,dist_add_left]
    have hL := (circle_quotient_lipschitz.comp baseSine_lipschitz_bound).dist_le_mul θ ψ
    simpa only [BaseSine.forcing,Function.comp_def,sineLipschitzConstant,one_mul,NNReal.coe_mk] using hL
  have h₁ : dist z.1 w.1 ≤ dist z w := by rw [Prod.dist_eq]; exact le_max_left _ _
  have h₂ : dist z.2 w.2 ≤ dist z w := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hbig : 2*b^4+2*Real.pi ≤ b^5 := by
    have hp : 1 ≤ b^4 := one_le_pow₀ hb₁
    have hh : (10:ℝ)*b^4 ≤ b^5 := by
      rw [show (5:ℕ)=1+4 by decide,pow_add,pow_one]
      exact mul_le_mul_of_nonneg_right (by linarith only [hb]) (by positivity)
    nlinarith only [hp,hh,Real.pi_lt_four]
  change dist (baseReturn p z) (baseReturn p w) ≤ b^5*dist z w
  rw [Prod.dist_eq]
  apply max_le
  · change dist (z.1+(α:UnitAddCircle)) (w.1+(α:UnitAddCircle)) ≤ _
    rw [dist_add_right]
    exact h₁.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (one_le_pow₀ hb₁ : 1 ≤ b^5) (dist_nonneg (x := z) (y := w)))
  · change dist (fiberForward p z.1 z.2) (fiberForward p w.1 w.2) ≤ _
    calc
      _ ≤ dist (fiberForward p z.1 z.2) (fiberForward p z.1 w.2)+
          dist (fiberForward p z.1 w.2) (fiberForward p w.1 w.2) := dist_triangle _ _ _
      _ ≤ (2*b^4)*dist z.2 w.2+(2*Real.pi)*dist z.1 w.1 :=
        add_le_add (hChord z.1 z.2 w.2) (hKick z.1 w.1 w.2)
      _ ≤ (2*b^4+2*Real.pi)*dist z w := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity))
          (mul_le_mul_of_nonneg_left h₁ (by positivity))
      _ ≤ _ := mul_le_mul_of_nonneg_right hbig dist_nonneg

/-- Forward strip graphs have bounded phase variation on an
actual terminal lift, independently of the long return time. -/
theorem TerminalOverlapStage.forward_curve_dist_le {ι : Type*}
    [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α τ : ℝ) (hb : 24 ≤ b) (hb₀ : 0<b)
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {previous parent : Set UnitAddCircle} {split s : ℕ} (hs : 0<s)
    (hratio : (∑ i, ((size i+2:ℕ):ℝ)/((horizon i+1:ℕ):ℝ)) ≤ 1/30)
    {x : UnitAddCircle} (hx : x∈firstContracting b)
    {J : Set ℝ} (hJ : Convex ℝ J) (hmem : ∀ u∈J, (u:UnitAddCircle)∈parent) :
    let a := scaleAnisotropy b hb₀
    let p : Parameter := (α,a,τ)
    let G := firstForwardStripCurve α a id (fun _ => τ) x s
    TerminalOverlapStage b p level size horizon previous parent split s →
    (∀ u∈J, dist (G u) 0<1/4) →
    ∀ u∈J, ∀ v∈J, dist (G u) (G v) ≤ 4*Real.pi*|u-v| := by
  dsimp only
  let a := scaleAnisotropy b hb₀
  let G := firstForwardStripCurve α a id (fun _ => τ) x s
  let f (u : ℝ) := smallAngleLift (G u)
  intro D hSmall
  have hD (u : ℝ) (hu : u∈J) : ∃ d, HasDerivAt f d u ∧ |d| ≤ 4*Real.pi := by
    have h0 : (0:UnitAddCircle)∈firstExpanding b := interior_subset (firstExpanding_zero_interior b hb₀)
    obtain ⟨⟨d,hd,he⟩,_⟩ := TerminalOverlapStage.directional_angular b α hb hb₀
      (hasDerivAt_id u) (hasDerivAt_const u τ) hs hratio hx h0 D (hmem u hu)
    simp only [id_eq,mul_one,add_zero,stripKickBound,abs_one,abs_zero] at he
    have hInv : b⁻¹ ≤ (1/24:ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) hb
    have hh := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr hb₀.le) hInv 2) (show 0 ≤ 2*Real.pi by positivity)
    have he' : |d-BaseSine.slope (u:UnitAddCircle)| ≤ 2*Real.pi := by
      nlinarith only [he,hh,Real.pi_pos]
    have hS : |BaseSine.slope (u:UnitAddCircle)| ≤ 2*Real.pi := by
      simpa only [mul_one,add_zero,stripKickBound,abs_one,abs_zero] using angularKick_abs_le (u:UnitAddCircle) 1 0
    refine ⟨d,hd.smallAngleLift (hSmall u hu),?_⟩
    have h := abs_add_le (d-BaseSine.slope (u:UnitAddCircle)) (BaseSine.slope (u:UnitAddCircle))
    rw [sub_add_cancel] at h
    linarith only [h,hS,he']
  intro u hu v hv
  have h := hJ.norm_image_sub_le_of_norm_deriv_le (f := f)
    (fun u hu => (hD u hu).choose_spec.1.differentiableAt)
    (fun u hu => by
      obtain ⟨d,hd,hb⟩ := hD u hu
      rw [hd.deriv,Real.norm_eq_abs]
      exact hb) hv hu
  rw [←smallAngleLift_dist_eq (hSmall u hu) (hSmall v hv)]
  exact h

theorem forwardStrip_end_phase (p : Parameter) {s : ℕ} (hs : 0<s) (θ x : UnitAddCircle) :
    (((baseReturn p)^[s]) (forwardPhaseSeed p s θ x)).1=θ+(p.1:UnitAddCircle) := by
  rw [baseReturn_first_iterate]
  change (θ-(s-1) • (p.1:UnitAddCircle))+s • (p.1:UnitAddCircle)=_
  have he : s=(s-1)+1 := by omega
  nth_rw 2 [he]
  rw [add_nsmul,one_nsmul,←add_assoc,sub_add_cancel]

set_option maxHeartbeats 650000 in
/-- Two nearby seeds in the same forward strip differ after
the long return by the fiber thickness and the variation of a
reference graph. The shorter remaining transport multiplies
that error by at most b^(5n). -/
theorem TerminalOverlapStage.transport_seed_error {ι : Type*}
    [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α τ : ℝ) (hb : 24 ≤ b) (hb₀ : 0<b)
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {previous parent : Set UnitAddCircle} {split s n : ℕ} (hs : 0<s)
    (hratio : (∑ i, ((size i+2:ℕ):ℝ)/((horizon i+1:ℕ):ℝ)) ≤ 1/30)
    (htail : 60*(∑ i, (size i+2)) ≤ s)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstContracting b)
    {J : Set ℝ} (hJ : Convex ℝ J) (hmem : ∀ u∈J, (u:UnitAddCircle)∈parent) :
    let a := scaleAnisotropy b hb₀
    let p : Parameter := (α,a,τ)
    let G := firstForwardStripCurve α a id (fun _ => τ) x s
    TerminalOverlapStage b p level size horizon previous parent split s →
    (∀ u∈J, dist (G u) 0<1/4) →
    ∀ u∈J, ∀ v∈J,
      dist (((baseReturn p)^[s+n]) (forwardPhaseSeed p s (v:UnitAddCircle) y))
        (((baseReturn p)^[s+n]) (forwardPhaseSeed p s (u:UnitAddCircle) x)) ≤
        b^(5*n)*((b⁻¹)^(s/2)/2+4*Real.pi*|v-u|) := by
  dsimp only
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let F := baseReturn p
  let G := firstForwardStripCurve α a id (fun _ => τ) x s
  intro D hSmall u hu v hv
  let vu := (F^[s]) (forwardPhaseSeed p s (v:UnitAddCircle) x)
  let vv := (F^[s]) (forwardPhaseSeed p s (v:UnitAddCircle) y)
  let uu := (F^[s]) (forwardPhaseSeed p s (u:UnitAddCircle) x)
  have hWidth := (TerminalOverlapStage.strip_widths b α τ hb hratio htail hs D).1
  have hvu : vu∈criticalForwardStrip b p parent s :=
    ⟨_,forwardPhaseSeed_mem b p parent s (hmem v hv) hx,rfl⟩
  have hvv : vv∈criticalForwardStrip b p parent s :=
    ⟨_,forwardPhaseSeed_mem b p parent s (hmem v hv) hy,rfl⟩
  have hSame : vv.1=vu.1 := (forwardStrip_end_phase p hs _ _).trans (forwardStrip_end_phase p hs _ _).symm
  have hW := hWidth vv hvv vu hvu hSame
  have hVar := TerminalOverlapStage.forward_curve_dist_le b α τ hb hb₀ hs hratio hx hJ hmem D hSmall v hv u hu
  have hVar' : dist vu.2 uu.2 ≤ 4*Real.pi*|v-u| := by
    rw [←forwardStripCurve_eq_iterate α a τ x s v,←forwardStripCurve_eq_iterate α a τ x s u]
    exact hVar
  have hBound : dist vv uu ≤ (b⁻¹)^(s/2)/2+4*Real.pi*|v-u| := by
    rw [Prod.dist_eq]
    apply max_le
    · change dist (((F^[s]) (forwardPhaseSeed p s (v:UnitAddCircle) y)).1)
        (((F^[s]) (forwardPhaseSeed p s (u:UnitAddCircle) x)).1) ≤ _
      rw [forwardStrip_end_phase p hs,forwardStrip_end_phase p hs,dist_add_right]
      have h := circle_dist_le_lift_dist v u
      exact h.trans (by
        have h₁ := mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_three] : (1:ℝ) ≤ 4*Real.pi)
          (abs_nonneg (v-u))
        simpa only [one_mul] using h₁.trans (le_add_of_nonneg_left (by positivity)))
    · exact (dist_triangle vv.2 vu.2 uu.2).trans (add_le_add hW hVar')
  have hLip := ((scaledBaseReturn_lipschitz_bound b α τ hb₀ hb).iterate n).dist_le_mul vv uu
  change dist ((F^[n]) vv) ((F^[n]) uu) ≤ (b^5)^n*dist vv uu at hLip
  rw [←pow_mul] at hLip
  rw [add_comm s n,iterate_add_apply,iterate_add_apply]
  exact hLip.trans (mul_le_mul_of_nonneg_left hBound (by positivity))

#print axioms baseSine_lipschitz_bound
#print axioms scaledBaseReturn_lipschitz_bound
#print axioms TerminalOverlapStage.forward_curve_dist_le
#print axioms forwardStrip_end_phase
#print axioms TerminalOverlapStage.transport_seed_error

end
end AutonomousStrange.BaseProjective
