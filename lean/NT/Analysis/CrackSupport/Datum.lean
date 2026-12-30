import NT.Analysis.CrackSupport.Scales

namespace MumfordShah

open Set Real MeasureTheory Filter
open scoped Topology ContDiff

/-- Smooth cutoff with prescribed inner and outer radii. -/
structure Cutoff (p q : ℝ) where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  nonneg : ∀ x, 0 ≤ f x
  leOne : ∀ x, f x ≤ 1
  one : ∀ x, |x|≤p → f x=1
  zero : ∀ x, q ≤ |x| → f x=0

noncomputable def smoothCutoff {p q : ℝ} (hp : 0≤p) (hpq : p<q) : Cutoff p q := by
  let F := fun x : ℝ => (q^2-x^2)/(q^2-p^2)
  have hd : 0<q^2-p^2 := by nlinarith only [hpq,hp,mul_pos (sub_pos.mpr hpq) (by linarith : 0<q+p)]
  refine ⟨smoothTransition ∘ F,?_,fun x => smoothTransition.nonneg _,
    fun x => smoothTransition.le_one _,?_,?_⟩
  · apply smoothTransition.contDiff.comp
    unfold F
    fun_prop
  · intro x hx
    apply smoothTransition.one_of_one_le
    have hs : x^2≤p^2 := by
      rw [← sq_abs x]
      gcongr
    exact (one_le_div hd).mpr (by linarith only [hs])
  · intro x hx
    apply smoothTransition.zero_of_nonpos
    have hq : 0≤q := hp.trans hpq.le
    have hs : q^2≤x^2 := by
      rw [← sq_abs x]
      gcongr
    exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hs]) hd.le

noncomputable def bump : Cutoff (1/2) 1 := smoothCutoff (by norm_num) (by norm_num)
noncomputable def xPatch : Cutoff 2 3 := smoothCutoff (by norm_num) (by norm_num)
noncomputable def halo : Cutoff 13 14 := smoothCutoff (by norm_num) (by norm_num)
noncomputable def yPatch : Cutoff 1 2 := smoothCutoff (by norm_num) (by norm_num)

/-- j=0 is the first printed site c_1=1/2. -/
noncomputable def center (j : ℕ) : ℝ := ((2:ℝ)^(j+1))⁻¹
noncomputable def radius (j : ℕ) : ℝ := center j/1024
noncomputable def siteEta (j : ℕ) : ℝ := contrast (dyadicScale (j+1))
noncomputable def siteH (j : ℕ) : ℝ := notchHalfHeight (dyadicScale (j+1))

theorem center_pos (j : ℕ) : 0<center j := by unfold center; positivity
theorem radius_pos (j : ℕ) : 0<radius j := by unfold radius; exact div_pos (center_pos j) (by norm_num)
theorem eta_pos (j : ℕ) : 0<siteEta j := exp_pos _
theorem height_pos (j : ℕ) : 0<siteH j := by
  unfold siteH notchHalfHeight fidelity dyadicScale
  exact inv_pos.mpr (pow_pos (pow_pos (pow_pos (by norm_num : (0:ℝ)<2) _) _) _)

theorem radius_eq (j : ℕ) : radius j = (dyadicScale (j+1))⁻¹ := by
  unfold radius center dyadicScale
  rw [show (2:ℝ)^(j+1+10)=(2:ℝ)^(j+1)*1024 by rw [pow_add]; norm_num, mul_inv]
  rfl

theorem center_step (j : ℕ) : center (j+1)=center j/2 := by
  unfold center
  rw [pow_succ, mul_inv]
  ring

theorem center_le (j : ℕ) : center j≤1/2 := by
  have hp : (2:ℝ)^1 ≤ (2:ℝ)^(j+1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  simpa [center] using (inv_anti₀ (by norm_num : (0:ℝ)<2) (by simpa using hp))

theorem centers_halved {i j : ℕ} (h : i<j) : center j≤center i/2 := by
  rw [← center_step]
  unfold center
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def InHalo (j : ℕ) (x : ℝ) : Prop := |x-center j|<14*radius j

theorem halos_disjoint {i j : ℕ} (h : i≠j) {x : ℝ} (hi : InHalo i x) :
    ¬InHalo j x := by
  have aux : ∀ {i j : ℕ}, i<j → InHalo i x → InHalo j x → False := by
    intro i j hij hxi hxj
    have hc := centers_halved hij
    have hi' := abs_lt.mp hxi
    have hj' := abs_lt.mp hxj
    unfold radius at hi' hj'
    linarith only [hc,hi'.1,hj'.2,center_pos i]
  rcases lt_or_gt_of_ne h with hlt|hgt
  · exact aux hlt hi
  · exact fun hj => aux hgt hj hi

theorem halo_inside_square (j : ℕ) {x : ℝ} (hx : InHalo j x) : 0<x ∧ x<1 := by
  have h := abs_lt.mp hx
  unfold radius at h
  constructor <;> linarith only [h.1,h.2,center_pos j,center_le j]

theorem eta_le_center (j : ℕ) : siteEta j≤center j := by
  unfold siteEta contrast dyadicScale center
  rw [pow_add,show -((2:ℝ)^(j+1)*2^10)/4 = -((2:ℝ)^(j+1)*256) by ring,exp_neg]
  apply inv_anti₀ (by positivity)
  have hh := add_one_le_exp ((2:ℝ)^(j+1)*256)
  linarith only [hh,pow_pos (by norm_num : (0:ℝ)<2) (j+1)]

noncomputable def slopeTerm (j : ℕ) (x : ℝ) : ℝ :=
  siteEta j*bump.f ((x-center j)/radius j) -
    siteEta j^3*halo.f ((x-center j)/radius j)

noncomputable def notchTerm (j : ℕ) (x y : ℝ) : ℝ :=
  siteEta j*(x-center j)*xPatch.f ((x-center j)/radius j)*
    yPatch.f ((y-1/2)/siteH j)

noncomputable def slope (x : ℝ) : ℝ := 1+∑' j, slopeTerm j x
noncomputable def baseDatum (x : ℝ) : ℝ := ∫ u in (0:ℝ)..x, slope u
noncomputable def datum (x y : ℝ) : ℝ := baseDatum x-2*∑' j, notchTerm j x y

theorem slope_continuous : Continuous slope := by
  have hS : Summable (fun j => 2*center j) := by
    have hh := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1:ℝ)/2<1)).mul_left 1
    apply hh.congr
    intro j
    unfold center
    simp [pow_succ]
  apply continuous_const.add
  refine continuous_tsum (f:=slopeTerm) ?_ hS ?_
  · intro j
    exact (continuous_const.mul (bump.smooth.continuous.comp
      ((continuous_id.sub continuous_const).div_const _))).sub
      (continuous_const.mul (halo.smooth.continuous.comp
      ((continuous_id.sub continuous_const).div_const _)))
  · intro j x
    rw [Real.norm_eq_abs]
    have he := eta_pos j
    have he1 : siteEta j≤1 := (eta_le_center j).trans ((center_le j).trans (by norm_num))
    have hcube : siteEta j^3 ≤ siteEta j := by
      have hsq : siteEta j^2≤1 := by nlinarith only [he.le,he1,mul_nonneg (sub_nonneg.mpr he1) he.le]
      rw [pow_succ]
      exact mul_le_of_le_one_left he.le hsq
    unfold slopeTerm
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg he.le,abs_of_nonneg (pow_nonneg he.le _),
      abs_of_nonneg (bump.nonneg _),abs_of_nonneg (halo.nonneg _)]
    have h₁ := mul_le_mul_of_nonneg_left (bump.leOne ((x-center j)/radius j)) he.le
    have h₂ := mul_le_mul_of_nonneg_left (halo.leOne ((x-center j)/radius j)) (pow_nonneg he.le 3)
    linarith only [h₁,h₂,hcube,eta_le_center j]

theorem baseDatum_derivative (x : ℝ) : HasDerivAt baseDatum (slope x) x :=
  intervalIntegral.integral_hasDerivAt_right (slope_continuous.intervalIntegrable _ _)
    slope_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter slope_continuous.continuousAt

theorem outside_coordinate {j : ℕ} {x : ℝ} (hx : ¬InHalo j x) :
    14 ≤ |(x-center j)/radius j| := by
  rw [abs_div,abs_of_pos (radius_pos j),le_div_iff₀ (radius_pos j)]
  exact le_of_not_gt hx

theorem local_slope {j : ℕ} {x : ℝ} (hx : InHalo j x) :
    slope x=1+slopeTerm j x := by
  unfold slope
  rw [tsum_eq_single j]
  intro k hk
  have h := outside_coordinate (halos_disjoint hk.symm hx)
  rw [slopeTerm,bump.zero _ ((by norm_num : (1:ℝ)≤14).trans h),halo.zero _ h]
  ring

theorem local_datum {j : ℕ} {x : ℝ} (hx : InHalo j x) (y : ℝ) :
    datum x y=baseDatum x-2*notchTerm j x y := by
  unfold datum
  rw [tsum_eq_single j]
  intro k hk
  have h := outside_coordinate (halos_disjoint hk.symm hx)
  rw [notchTerm,xPatch.zero _ ((by norm_num : (3:ℝ)≤14).trans h),mul_zero,zero_mul]

/-- Gradient norm squared for the paper's Euclidean coordinates, using
the two partial derivatives. -/
noncomputable def gradSq (g : ℝ→ℝ→ℝ) (x y : ℝ) : ℝ :=
  deriv (fun a => g a y) x ^ 2 + deriv (g x) y ^ 2

theorem close_inHalo {j : ℕ} {x : ℝ} (hx : |x-center j|<12*radius j) :
    InHalo j x := hx.trans (by linarith only [radius_pos j])

theorem gradient_buffer {j : ℕ} {x y : ℝ}
    (hx₁ : 4*radius j < |x-center j|) (hx₂ : |x-center j|<12*radius j) :
    gradSq datum x y = (1-siteEta j^3)^2 ∧ gradSq datum x y<1 := by
  have hx := close_inHalo hx₂
  have hx' : 4 < |(x-center j)/radius j| ∧ |(x-center j)/radius j|<12 := by
    rw [abs_div,abs_of_pos (radius_pos j),lt_div_iff₀ (radius_pos j),
      div_lt_iff₀ (radius_pos j)]
    exact ⟨hx₁,hx₂⟩
  have hs : slope x=1-siteEta j^3 := by
    rw [local_slope hx,slopeTerm,bump.zero _ ((by norm_num : (1:ℝ)≤4).trans hx'.1.le),
      halo.one _ (hx'.2.le.trans (by norm_num))]
    ring
  have hlocal a (ha₁ : 4*radius j < |a-center j|) (ha₂ : |a-center j|<12*radius j) (v : ℝ) :
      datum a v=baseDatum a := by
    have hp : 3 ≤ |(a-center j)/radius j| := by
      rw [abs_div,abs_of_pos (radius_pos j),le_div_iff₀ (radius_pos j)]
      linarith only [ha₁,radius_pos j]
    rw [local_datum (close_inHalo ha₂) v,notchTerm,xPatch.zero _ hp,mul_zero,zero_mul,mul_zero,sub_zero]
  have hcont : Continuous (fun a : ℝ => |a-center j|) := (continuous_id.sub continuous_const).abs
  have hnear : (fun a => datum a y) =ᶠ[𝓝 x] baseDatum := by
    filter_upwards [(hcont.continuousAt (x:=x)).eventually_const_lt hx₁,
      (hcont.continuousAt (x:=x)).eventually_lt_const hx₂] with a ha₁ ha₂
    exact hlocal a ha₁ ha₂ y
  have hxD : deriv (fun a => datum a y) x=1-siteEta j^3 := by
    rw [hnear.deriv_eq,(baseDatum_derivative x).deriv,hs]
  have hyD : deriv (datum x) y=0 := by
    rw [show datum x=(fun _ => baseDatum x) from funext (hlocal x hx₁ hx₂),deriv_const]
  unfold gradSq
  rw [hxD,hyD,zero_pow (by decide : (2:ℕ)≠0),add_zero]
  have h0 := pow_pos (eta_pos j) 3
  have h1 : siteEta j^3≤1 := by
    have h := (eta_le_center j).trans (center_le j)
    exact pow_le_one₀ (eta_pos j).le (h.trans (by norm_num))
  exact ⟨rfl,(sq_lt_one_iff_abs_lt_one _).mpr (abs_lt.mpr (by constructor <;> linarith only [h0,h1]))⟩

theorem gradient_notch {j : ℕ} {x y : ℝ}
    (hx : |x-center j|<2*radius j) (hy : |y-1/2|<siteH j) :
    gradSq datum x y<1 := by
  have hx' : |(x-center j)/radius j|<2 := by
    rwa [abs_div,abs_of_pos (radius_pos j),div_lt_iff₀ (radius_pos j)]
  have hlocal a v (ha : |a-center j|<2*radius j) (hv : |v-1/2|<siteH j) :
      datum a v=baseDatum a-2*siteEta j*(a-center j) := by
    have hX : |(a-center j)/radius j|≤2 := by
      rw [abs_div,abs_of_pos (radius_pos j),div_le_iff₀ (radius_pos j)]
      exact ha.le
    have hY : |(v-1/2)/siteH j|≤1 := by
      rw [abs_div,abs_of_pos (height_pos j),div_le_iff₀ (height_pos j),one_mul]
      exact hv.le
    have hh := close_inHalo (ha.trans (by linarith only [radius_pos j]))
    rw [local_datum hh v,notchTerm,xPatch.one _ hX,yPatch.one _ hY]
    ring
  have hcont : Continuous (fun a : ℝ => |a-center j|) := (continuous_id.sub continuous_const).abs
  have hnear : (fun a => datum a y) =ᶠ[𝓝 x] (fun a => baseDatum a-2*siteEta j*(a-center j)) := by
    filter_upwards [(hcont.continuousAt (x:=x)).eventually_lt_const hx] with a ha
    exact hlocal a y ha hy
  have hdx : deriv (fun a => datum a y) x=slope x-2*siteEta j := by
    have hd := (baseDatum_derivative x).sub
      (((hasDerivAt_id x).sub_const (center j)).const_mul (2*siteEta j))
    rw [hnear.deriv_eq]
    simpa using hd.deriv
  have hcontY : Continuous (fun v : ℝ => |v-1/2|) := (continuous_id.sub continuous_const).abs
  have hnearY : datum x =ᶠ[𝓝 y] fun _ => baseDatum x-2*siteEta j*(x-center j) := by
    filter_upwards [(hcontY.continuousAt (x:=y)).eventually_lt_const hy] with v hv
    exact hlocal x v hx hv
  have hdy : deriv (datum x) y=0 := by rw [hnearY.deriv_eq,deriv_const]
  have hs : slope x=1+siteEta j*bump.f ((x-center j)/radius j)-siteEta j^3 := by
    rw [local_slope (close_inHalo (hx.trans (by linarith only [radius_pos j]))),
      slopeTerm,halo.one _ (hx'.le.trans (by norm_num))]
    ring
  have hb := bump.leOne ((x-center j)/radius j)
  have hb₀ := bump.nonneg ((x-center j)/radius j)
  have he₀ := eta_pos j
  have he₁ := (eta_le_center j).trans (center_le j)
  have hp : 0<siteEta j^3 := pow_pos he₀ 3
  have hp' : siteEta j^3≤(1/2:ℝ)^3 :=
    pow_le_pow_left₀ he₀.le he₁ _
  have hu : slope x-2*siteEta j<1 := by nlinarith only [hs,hp,he₀,mul_le_of_le_one_right he₀.le hb]
  have hl : -1<slope x-2*siteEta j := by
    linarith only [hs,he₁,hp',mul_nonneg he₀.le hb₀]
  rw [gradSq,hdx,hdy,zero_pow (by decide : (2:ℕ)≠0),add_zero]
  exact (sq_lt_one_iff_abs_lt_one _).mpr (abs_lt.mpr ⟨hl,hu⟩)

#print axioms gradient_buffer
#print axioms gradient_notch

end MumfordShah
