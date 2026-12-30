import NT.DynamicalSystems.InformationDimension.CubicWindow

open Set Filter
open scoped Topology

namespace FOY
noncomputable section

def idealQ (P : Params) (r : ℝ) : ℝ := P.p + side P/r

def realM (P : Params) (r : ℝ) : ℝ := r^4 * idealQ P r / P.a (idealQ P r)
def mInt (P : Params) (r : ℝ) : ℤ := ⌊realM P r⌋
def realK (P : Params) (r : ℝ) : ℝ := (r^4-P.d*mInt P r)/P.a₀
def kInt (P : Params) (r : ℝ) : ℤ := ⌈realK P r⌉

def mCount (P : Params) (r : ℝ) : ℕ := (mInt P r).toNat
def kCount (P : Params) (r : ℝ) : ℕ := (kInt P r).toNat
def roundedQ (P : Params) (r : ℝ) : ℝ := (mCount P r:ℝ)/kCount P r

theorem idealQ_limit (P : Params) : Tendsto (idealQ P) atTop (𝓝 P.p) := by
  simpa [idealQ,div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul (side P)).const_add P.p

theorem floor_error (x : ℝ) : |(⌊x⌋ : ℝ)-x|≤1 := by
  have h₀ := Int.floor_le x
  have h₁ := Int.lt_floor_add_one x
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₀]⟩

theorem int_time_bounds (P : Params) (r : ℝ) :
    r^4 ≤ (kInt P r:ℝ)*P.a₀+P.d*mInt P r ∧
      (kInt P r:ℝ)*P.a₀+P.d*mInt P r < r^4+P.a₀ := by
  have h₀ := Int.le_ceil (realK P r)
  have h₁ := Int.ceil_lt_add_one (realK P r)
  unfold realK at h₀ h₁
  rw [div_le_iff₀ P.a₀_pos] at h₀
  have h₂ := mul_lt_mul_of_pos_right h₁ P.a₀_pos
  rw [add_mul,div_mul_cancel₀ _ P.a₀_pos.ne',one_mul] at h₂
  unfold kInt realK
  exact ⟨by linarith [h₀],by linarith [h₂]⟩

theorem rounded_counts_limit (P : Params) :
    Tendsto (fun r : ℝ => (mInt P r:ℝ)/r^4) atTop (𝓝 (P.p/P.A)) ∧
    Tendsto (fun r : ℝ => (kInt P r:ℝ)/r^4) atTop (𝓝 (1/P.A)) := by
  have hinv : Tendsto (fun r : ℝ => (r^4)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow,zero_pow (by decide : 4≠0)] using (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0)).pow 4
  have hq := idealQ_limit P
  have ha : Tendsto (fun r => P.a (idealQ P r)) atTop (𝓝 P.A) := by
    simpa only [Params.a] using (hq.const_mul P.d).const_add P.a₀
  have hm_err : Tendsto (fun r : ℝ => ((mInt P r:ℝ)-realM P r)/r^4) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hinv
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hr _),inv_eq_one_div]
    exact div_le_div_of_nonneg_right (floor_error _) (pow_nonneg hr.le _)
  have hm : Tendsto (fun r : ℝ => (mInt P r:ℝ)/r^4) atTop (𝓝 (P.p/P.A)) := by
    have h := hm_err.add (hq.div ha P.A_pos.ne')
    simp only [zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have hr4 : r^4≠0 := pow_ne_zero _ hr.ne'
    have he : realM P r/r^4=idealQ P r/P.a (idealQ P r) := by
      rw [realM]
      calc
        _ = (idealQ P r/P.a (idealQ P r)) * (r^4 * (r^4)⁻¹) := by simp only [div_eq_mul_inv]; ring
        _ = _ := by rw [mul_inv_cancel₀ hr4,mul_one]
    change ((mInt P r:ℝ)-realM P r)/r^4+idealQ P r/P.a (idealQ P r)=(mInt P r:ℝ)/r^4
    rw [sub_div,← he,sub_add_cancel]
  have hk_err : Tendsto (fun r : ℝ =>
      ((kInt P r:ℝ)*P.a₀+P.d*mInt P r-r^4)/r^4) atTop (𝓝 0) := by
    have hK : Tendsto (fun r : ℝ => P.a₀*(r^4)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hinv.const_mul P.a₀
    apply squeeze_zero' _ _ hK
    · exact Eventually.of_forall fun r => div_nonneg
        (sub_nonneg.mpr (int_time_bounds P r).1) (by positivity)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      rw [← div_eq_mul_inv]
      apply div_le_div_of_nonneg_right _ (pow_nonneg hr.le _)
      linarith only [(int_time_bounds P r).2]
  have hk : Tendsto (fun r : ℝ => (kInt P r:ℝ)/r^4) atTop (𝓝 (1/P.A)) := by
    have hg := ((hk_err.const_add (1:ℝ)).sub (hm.const_mul P.d)).div_const P.a₀
    have hA : (1+0-P.d*(P.p/P.A))/P.a₀ = 1/P.A := by
      field_simp [P.a₀_pos.ne',P.A_pos.ne']
      simp only [Params.a]
      ring
    rw [hA] at hg
    apply hg.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    field_simp [P.a₀_pos.ne',pow_ne_zero 4 hr.ne']
    ring
  exact ⟨hm,hk⟩

theorem rounded_count_order (P : Params) :
    ∀ᶠ r in atTop, 0 < mInt P r ∧ mInt P r < kInt P r := by
  obtain ⟨hm,hk⟩ := rounded_counts_limit P
  have h1 : 0 < P.p/P.A := div_pos P.p_pos P.A_pos
  have h2 : P.p/P.A < 1/P.A := div_lt_div_of_pos_right P.p_lt_one P.A_pos
  have hh := (hk.sub hm).eventually_const_lt (sub_pos.mpr h2)
  filter_upwards [eventually_gt_atTop (0:ℝ),hm.eventually_const_lt h1,hh] with r hr hm0 hd
  have he := pow_pos hr 4
  have hm0' : (0:ℝ) < mInt P r := (div_pos_iff_of_pos_right he).mp hm0
  have hlt : (mInt P r:ℝ) < kInt P r := (div_lt_div_iff_of_pos_right he).mp (sub_pos.mp hd)
  exact ⟨by exact_mod_cast hm0',by exact_mod_cast hlt⟩

theorem roundedQ_scaled (P : Params) (hd : 0≤P.d) :
    Tendsto (fun r : ℝ => r*(roundedQ P r-P.p)) atTop (𝓝 (side P)) := by
  have hQ : ∀ᶠ r in atTop, idealQ P r∈Ioo (0:ℝ) 1 :=
    (idealQ_limit P) (Ioo_mem_nhds P.p_pos P.p_lt_one)
  let C := (P.a₁+P.a₀)*P.a₁/P.a₀
  have hBound : ∀ᶠ r in atTop,
      |r*(roundedQ P r-P.p)-side P| ≤ C*(r⁻¹)^3 := by
    filter_upwards [hQ,rounded_count_order P,eventually_gt_atTop (0:ℝ)] with r hq hord hr
    let q := idealQ P r
    let m : ℝ := mInt P r
    let k : ℝ := kInt P r
    have hk : 0<k := by
      dsimp [k]
      exact_mod_cast hord.1.trans hord.2
    have hq₀ : 0<q := hq.1
    have hq₁ : q<1 := hq.2
    have ha := P.a_pos hq₀.le hq₁.le
    have ha1 : P.a q ≤ P.a₁ := by
      unfold Params.a
      nlinarith only [mul_nonneg hd (sub_nonneg.mpr hq₁.le),show P.a₀+P.d=P.a₁ by simp [Params.d]]
    have m_eq : (mCount P r:ℝ)=m := by
      change ((mInt P r).toNat:ℝ) = (mInt P r:ℝ)
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hord.1.le]
    have k_eq : (kCount P r:ℝ)=k := by
      change ((kInt P r).toNat:ℝ) = (kInt P r:ℝ)
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (hord.1.trans hord.2).le]
    have hStop := int_time_bounds P r
    change r^4≤k*P.a₀+P.d*m ∧ k*P.a₀+P.d*m<r^4+P.a₀ at hStop
    have hM : m≤r^4*q/P.a q := Int.floor_le _
    have hkBound : r^4/P.a₁≤k := by
      have h1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ ha).mp hM) hd
      have h2 := mul_le_mul_of_nonneg_left ha1 hk.le
      have h3 := mul_le_mul_of_nonneg_left hStop.1 ha.le
      apply (div_le_iff₀ P.a₁_pos).mpr
      simp only [Params.a] at h1 h2 h3
      have h₀ : r^4≤k*(P.a₀+P.d*q) := by
        apply (mul_le_mul_iff_right₀ P.a₀_pos).mp
        nlinarith only [h1,h3]
      exact h₀.trans h2
    have hDiff : |P.a₀*(m-k*q)| ≤ P.a₁+P.a₀ := by
      have hId : P.a₀*(m-k*q) =
          P.a q*(m-realM P r)-q*(k*P.a₀+P.d*m-r^4) := by
        unfold realM
        change _ = P.a q*(m-r^4*q/P.a q)-_
        field_simp [ha.ne']
        simp only [Params.a]
        ring
      rw [hId]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hq₀,
        abs_of_nonneg (sub_nonneg.mpr hStop.1)]
      have h1 := mul_le_mul_of_nonneg_left (floor_error (realM P r)) ha.le
      have h2 := mul_le_mul (hq₁.le) (show k*P.a₀+P.d*m-r^4≤P.a₀ by linarith only [hStop.2])
        (sub_nonneg.mpr hStop.1) (by norm_num : (0:ℝ) ≤ 1)
      rw [mul_one] at h1
      change P.a q*|m-realM P r|≤P.a q at h1
      linarith only [h1,h2,ha1]
    have hScaled : |m/k-q|≤(P.a₁+P.a₀)/(P.a₀*k) := by
      apply (le_div_iff₀ (mul_pos P.a₀_pos hk)).mpr
      rw [show m/k-q=(m-k*q)/k by field_simp [hk.ne'],
        abs_div,abs_of_pos hk]
      calc
        |m-k*q|/k*(P.a₀*k) = |P.a₀*(m-k*q)| := by
          rw [abs_mul,abs_of_pos P.a₀_pos]
          field_simp [hk.ne']
        _ ≤ _ := hDiff
    have hc₀ : 0<C := by dsimp [C]; positivity [P.a₁_pos,P.a₀_pos]
    have hT : |m/k-q|≤C/r^4 := by
      apply hScaled.trans
      apply (div_le_div_iff₀ (mul_pos P.a₀_pos hk) (pow_pos hr _)).mpr
      have hb := (div_le_iff₀ P.a₁_pos).mp hkBound
      calc
        _ ≤ (P.a₁+P.a₀)*(k*P.a₁) := mul_le_mul_of_nonneg_left hb (add_pos P.a₁_pos P.a₀_pos).le
        _ = C*(P.a₀*k) := by dsimp [C]; field_simp [P.a₀_pos.ne']
    have hSide : r*(q-P.p)=side P := by
      unfold q idealQ
      field_simp [hr.ne']
      ring
    rw [← hSide,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos hr]
    have hQeq : roundedQ P r=m/k := by simp [roundedQ,m_eq,k_eq]
    rw [hQeq]
    exact (mul_le_mul_of_nonneg_left hT hr.le).trans_eq (by
      rw [inv_pow]
      field_simp [hr.ne'])
  have hE := (tendsto_inv_atTop_zero.pow 3).const_mul C
  simp only [zero_pow (by decide : 3≠0),mul_zero] at hE
  have h := squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hBound hE
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h)

theorem roundedQ_punctured (P : Params) (hd : 0≤P.d) :
    Tendsto (roundedQ P) atTop (𝓝[≠] P.p) := by
  have hs := roundedQ_scaled P hd
  have hnorm : Tendsto (fun r : ℝ => r⁻¹*(r*(roundedQ P r-P.p))) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_inv_atTop_zero.mul hs
  have hZero : Tendsto (fun r : ℝ => roundedQ P r-P.p) atTop (𝓝 0) := by
    apply hnorm.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
  have hP := tendsto_sub_nhds_zero_iff.mp hZero
  rw [nhdsWithin, tendsto_inf]
  refine ⟨hP, tendsto_principal.mpr ?_⟩
  have hd' : 0 < |side P| := by rw [side_abs]; norm_num
  have hnorm' : 0 < ‖side P‖ := by simpa only [Real.norm_eq_abs] using hd'
  have hs' := hs.norm.eventually_const_lt hnorm'
  filter_upwards [hs'] with r hr
  have hn : r*(roundedQ P r-P.p)≠0 := by
    exact norm_pos_iff.mp hr
  intro he
  change roundedQ P r=P.p at he
  exact hn (by simp [he])

theorem rounded_window_gap (P : Params) (hd : 0≤P.d) (hK : P.K≠0) (hc : P.cubic≠0) :
    ∀ᶠ r in atTop, r^4*comparisonRate P (roundedQ P r) ≤ -(|P.cubic|/2)*r :=
  window_rate_gap P hK hc (roundedQ_punctured P hd) (roundedQ_scaled P hd)

#print axioms rounded_count_order
#print axioms rounded_window_gap

end
end FOY
