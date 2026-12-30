import Witness.LanfordTopJet

namespace FeigenbaumTangency
open Set Function
noncomputable section

theorem LanfordCoefficientEnclosure.raw_slope_abs_upper {u : ℝ} {ν : ℕ→ℝ}
    (H : LanfordCoefficientEnclosure u ν) {x : ℝ} (hx : |x|≤1) :
    |deriv (lanfordRawMap u ν) x|≤((37:ℝ)/10)*|x| := by
  let z := (x^2-1)/(5/2)
  have hsq : x^2≤1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hz : |z|≤(2:ℝ)/5 := by
    dsimp [z]
    rw [abs_le]
    exact ⟨by linarith only [sq_nonneg x],by linarith only [hsq]⟩
  obtain ⟨h₁,h₂,h₃⟩ := H.series_bounds hz
  have hDer := (lanfordRawMap_hasDerivAt (u:=u) H.coarse.2.2.1 (hz.trans_lt (by norm_num))).deriv
  rw [hDer,abs_neg]
  have hb : |lanfordSeries u ν z|≤(16128:ℝ)/10000 := by
    rw [abs_of_nonneg (by linarith only [h₁])]
    exact h₂
  calc
    _ ≤ |2*x*lanfordSeries u ν z|+|x^2*((4/5)*x)*deriv (lanfordSeries u ν) z| := abs_add_le _ _
    _ ≤ (2*|x|)*((16128:ℝ)/10000)+((4/5)*|x|)*((532:ℝ)/1000) := by
      simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
        abs_of_nonneg (by norm_num : (0:ℝ)≤4/5),abs_of_nonneg (sq_nonneg x)]
      refine add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) ?_
      apply mul_le_mul _ h₃ (abs_nonneg _) (by positivity)
      calc
        _ ≤ (1:ℝ)*((4/5:ℝ)*|x|) := mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = _ := one_mul _
    _ ≤ _ := by linarith only [abs_nonneg x]

theorem LanfordBranchSetup.slope_abs_upper {u : ℝ} {ν : ℕ→ℝ}
    {F ψ W U : ℝ→ℝ} {a q : ℝ} (B : LanfordBranchSetup u ν F a ψ W U q)
    (H : LanfordCoefficientEnclosure u ν) {x : ℝ} (hx : |x|≤1) :
    |deriv F x|≤((37:ℝ)/10)*|x| := by
  rw [(B.agrees_near_old x (abs_le.mp hx)).deriv_eq]
  exact H.raw_slope_abs_upper hx

/-- The two terms involving the fourth derivative of the
test function in the fourth derivative of the real return. -/
def realReturnFourthPrincipal (F h : ℝ→ℝ) (x : ℝ) : ℝ :=
  let U := fun y => F 1*y
  let V := F ∘ U
  (F 1)⁻¹*((deriv V x)^4*iteratedDeriv 4 h (V x)+
    deriv F (V x)*(deriv U x)^4*iteratedDeriv 4 h (U x))

/-- Keep the contracting top term and the weak remainder
separate rather than only bounding their sum. -/
theorem LanfordBranchSetup.normalized_return_fourth_order_split {u : ℝ} {ν : ℕ→ℝ}
    {F ψ W U₀ : ℝ→ℝ} {a q : ℝ} (B : LanfordBranchSetup u ν F a ψ W U₀ q)
    (H : LanfordCoefficientEnclosure u ν) :
    ∃ C≥0, ∀ h : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder h →
      ∀ E≥0, ∀ J≥0, FiniteJetBound 3 h (Icc (-1:ℝ) 1) E →
      (∀ x∈Icc (-1:ℝ) 1, |iteratedDeriv 4 h x|≤J) →
      ∀ x∈Icc (-1:ℝ) 1, |realReturnFourthPrincipal F h x|≤((3:ℝ)/5)*J ∧
        |iteratedDeriv 4 (normalizedRealReturnTangent F h) x-realReturnFourthPrincipal F h x|≤C*E := by
  let I := Icc (-1:ℝ) 1
  let s := F 1
  let U := fun x : ℝ => s*x
  let V := F ∘ U
  let A := deriv F ∘ V
  let T := fun x => A x*deriv F (U x)*x-normalizedRealReturn F x
  have hF := B.branch.smoothF
  have hU : ContDiff ℝ shapeSmoothOrder U := contDiff_const.mul contDiff_id
  have hV := hF.comp hU
  have hd : ContDiff ℝ shapeSmoothOrder (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
  have hA := hd.comp hV
  have hR : ContDiff ℝ shapeSmoothOrder (normalizedRealReturn F) := (hF.comp hV).div_const _
  have hT : ContDiff ℝ shapeSmoothOrder T := ((hA.mul (hd.comp hU)).mul contDiff_id).sub hR
  have hsa : |s|=a := by rw [show s=F 1 from rfl,B.branch.right_endpoint,abs_neg,abs_of_pos B.branch.scale_pos]
  have hs : |s|≤(2:ℝ)/5 := hsa ▸ B.scale_interval.2.le
  have hsi : |s⁻¹|≤(1000:ℝ)/399 := by
    rw [abs_inv,hsa]
    exact (inv_anti₀ (by norm_num : (0:ℝ)<399/1000) B.scale_interval.1.le).trans (by norm_num)
  have hUabs (x : ℝ) (hx : x∈I) : |U x|≤(2:ℝ)/5 := by
    change |s*x|≤_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (abs_nonneg s)).trans (by rwa [mul_one])
  have hUI : MapsTo U I I := fun x hx => abs_le.mp ((hUabs x hx).trans (by norm_num))
  have hVI : MapsTo V I I := by
    intro x hx
    have h := B.chart.old_mapsTo (hUI hx)
    change F (U x) ∈ Icc (-1:ℝ) 1
    exact ⟨by linarith only [h.1,B.branch.scale_lt_one],h.2⟩
  have hUd (x : ℝ) : deriv U x=s := by
    have he := (hasDerivAt_id x).const_mul s
    simpa only [U,id_eq,mul_one] using he.deriv
  have hVd (x : ℝ) (hx : x∈I) : |deriv V x|≤(3:ℝ)/5 := by
    rw [show deriv V x=deriv F (U x)*deriv U x from
      deriv_comp x (hF.differentiable (by simp [shapeSmoothOrder]) (U x))
        (hU.differentiable (by simp [shapeSmoothOrder]) x),hUd,abs_mul]
    have h := B.slope_abs_upper H (abs_le.mpr (hUI hx))
    have h₁ := h.trans (mul_le_mul_of_nonneg_left (hUabs x hx) (by norm_num))
    exact (mul_le_mul h₁ hs (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨Dᵥ,hDᵥ,hBV⟩ := weighted_pullback_fourth_low_order_bound V (fun _ => 1)
    hV contDiff_const isCompact_Icc hVI
  obtain ⟨Dᵤ,hDᵤ,hBU⟩ := weighted_pullback_fourth_low_order_bound U A hU hA isCompact_Icc hUI
  obtain ⟨Dₜ,hDₜ,hBT⟩ := exists_finite_jet_bound hT 4 (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  let K := Dᵥ+Dᵤ+Dₜ
  let Q := ((3:ℝ)/5)^4+((37:ℝ)/10)*((2:ℝ)/5)^4
  refine ⟨((1000:ℝ)/399)*K,by dsimp [K]; positivity,fun h hh E hE J hJ hlow htop x hx => ?_⟩
  have hv := hBV h hh E hE hlow x hx
  simp only [one_mul] at hv
  have hu := hBU h hh E hE hlow x hx
  let X := iteratedDeriv 4 (h ∘ V) x
  let Y := iteratedDeriv 4 (fun y => A y*h (U y)) x
  let Z := h 1*iteratedDeriv 4 T x
  let X₀ := (deriv V x)^4*iteratedDeriv 4 h (V x)
  let Y₀ := A x*(deriv U x)^4*iteratedDeriv 4 h (U x)
  have hX : |X-X₀|≤Dᵥ*E := hv
  have hY : |Y-Y₀|≤Dᵤ*E := hu
  have hA₀ : |A x|≤(37:ℝ)/10 := by
    have h := B.slope_abs_upper H (abs_le.mpr (hVI hx))
    exact h.trans (mul_le_of_le_one_right (by norm_num) (abs_le.mpr (hVI hx)))
  have hX₀ : |X₀|≤((3:ℝ)/5)^4*J := by
    dsimp [X₀]
    rw [abs_mul,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hVd x hx) 4)
      (htop _ (hVI hx)) (abs_nonneg _) (by positivity)
  have hY₀ : |Y₀|≤((37:ℝ)/10)*((2:ℝ)/5)^4*J := by
    dsimp [Y₀]
    rw [abs_mul,abs_mul,abs_pow,hUd]
    exact mul_le_mul (mul_le_mul hA₀ (pow_le_pow_left₀ (abs_nonneg _) hs 4)
      (by positivity) (by norm_num)) (htop _ (hUI hx)) (abs_nonneg _) (by positivity)
  have hZ : |Z|≤Dₜ*E := by
    have h1 : |h 1|≤E := by simpa only [iteratedDeriv_zero] using hlow 0 (by omega) 1 (by norm_num)
    dsimp [Z]
    rw [abs_mul,mul_comm Dₜ E]
    exact mul_le_mul h1 (hBT 4 le_rfl x hx) (abs_nonneg _) hE
  have hNT : |X+Y+Z-(X₀+Y₀)|≤K*E := by
    rw [show X+Y+Z-(X₀+Y₀)=((X-X₀)+(Y-Y₀))+Z by ring]
    have hB := abs_add_le (X-X₀) (Y-Y₀)
    have hB' := abs_add_le ((X-X₀)+(Y-Y₀)) Z
    dsimp only [K]
    linarith only [hB,hB',hX,hY,hZ]
  have hP : realReturnFourthPrincipal F h x=s⁻¹*(X₀+Y₀) := rfl
  have hT_eq : normalizedRealReturnTangent F h=(fun y =>
      s⁻¹*(h (V y)+A y*h (U y)+h 1*T y)) := by
    funext y
    rw [normalizedRealReturnTangent_apply]
    dsimp [T,A,V,U,s]
    rw [div_eq_mul_inv,mul_comm]
  have hF₁ := hh.comp hV
  have hF₂ := hA.mul (hh.comp hU)
  have hF₃ : ContDiff ℝ shapeSmoothOrder (fun y => h 1*T y) := contDiff_const.mul hT
  have h₄ : (↑(4:ℕ):WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  have hAdd₁ : iteratedDeriv 4 (fun y => h (V y)+A y*h (U y)) x=X+Y :=
    iteratedDeriv_fun_add (hF₁.of_le h₄).contDiffAt (hF₂.of_le h₄).contDiffAt
  have hAdd₂ : iteratedDeriv 4 (fun y => h (V y)+A y*h (U y)+h 1*T y) x=
      iteratedDeriv 4 (fun y => h (V y)+A y*h (U y)) x+
      iteratedDeriv 4 (fun y => h 1*T y) x :=
    iteratedDeriv_fun_add ((hF₁.add hF₂).of_le h₄).contDiffAt (hF₃.of_le h₄).contDiffAt
  have hTop : iteratedDeriv 4 (normalizedRealReturnTangent F h) x=s⁻¹*(X+Y+Z) := by
    rw [hT_eq,iteratedDeriv_const_mul_field,hAdd₂,hAdd₁,iteratedDeriv_const_mul_field]
  constructor
  · rw [hP,abs_mul]
    have hb : |X₀+Y₀|≤Q*J := by
      have h := abs_add_le X₀ Y₀
      dsimp only [Q]
      linarith only [h,hX₀,hY₀]
    calc
      _ ≤ ((1000:ℝ)/399)*(Q*J) := mul_le_mul hsi hb (abs_nonneg _) (by norm_num)
      _ = (((1000:ℝ)/399)*Q)*J := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [Q]) hJ
  · rw [hTop,hP,←mul_sub,abs_mul]
    exact (mul_le_mul hsi hNT (abs_nonneg _) (by norm_num)).trans_eq (by ring)

/-- The fourth derivative of the real return has a
strictly contracting leading jet term. The lower jet term
is separate and need not be a contraction. -/
theorem LanfordBranchSetup.normalized_return_fourth_order_estimate {u : ℝ} {ν : ℕ→ℝ}
    {F ψ W U₀ : ℝ→ℝ} {a q : ℝ} (B : LanfordBranchSetup u ν F a ψ W U₀ q)
    (H : LanfordCoefficientEnclosure u ν) :
    ∃ C≥0, ∀ h : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder h →
      ∀ E≥0, ∀ J≥0, FiniteJetBound 3 h (Icc (-1:ℝ) 1) E →
      (∀ x∈Icc (-1:ℝ) 1, |iteratedDeriv 4 h x|≤J) →
      ∀ x∈Icc (-1:ℝ) 1, |iteratedDeriv 4 (normalizedRealReturnTangent F h) x|≤
        ((3:ℝ)/5)*J+C*E := by
  obtain ⟨C,hC,hBound⟩ := B.normalized_return_fourth_order_split H
  refine ⟨C,hC,fun h hh E hE J hJ hLow hHigh x hx => ?_⟩
  have hp := hBound h hh E hE J hJ hLow hHigh x hx
  have h := abs_add_le (realReturnFourthPrincipal F h x)
    (iteratedDeriv 4 (normalizedRealReturnTangent F h) x-realReturnFourthPrincipal F h x)
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add hp.1 hp.2)

#print axioms LanfordBranchSetup.normalized_return_fourth_order_split

#print axioms LanfordCoefficientEnclosure.raw_slope_abs_upper
#print axioms LanfordBranchSetup.normalized_return_fourth_order_estimate

end
end FeigenbaumTangency
