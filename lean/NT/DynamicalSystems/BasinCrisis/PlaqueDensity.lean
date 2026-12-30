import NT.DynamicalSystems.BasinCrisis.CoupledEscapeCone

namespace BasinCrisis

open Real Set Function MeasureTheory
open scoped Topology ENNReal

noncomputable section

set_option maxHeartbeats 500000 in
/-- On a single full image piece, the normalized pushforward
of length has density between `exp (-D)` and `exp D` with
respect to Lebesgue measure on the unit interval. The logarithmic
derivative oscillation is used only within that piece. -/
theorem unit_plaque_pushforward_density (g : ℝ→ℝ) (hg : Differentiable ℝ g)
    (hPos : ∀ x, 0<deriv g x) {a b t D : ℝ} (hab : a<b)
    (ha : g a=t) (hb : g b=t+1)
    (hDist : ∀ x∈Icc a b, ∀ y∈Icc a b, |log (deriv g x)-log (deriv g y)|≤D)
    (S : Set ℝ) (hS : MeasurableSet S) (hT : S⊆Icc t (t+1)) :
    ENNReal.ofReal (exp (-D))*volume S ≤ volume (Icc a b ∩ g ⁻¹' S)/ENNReal.ofReal (b-a) ∧
    volume (Icc a b ∩ g ⁻¹' S)/ENNReal.ofReal (b-a) ≤ ENNReal.ofReal (exp D)*volume S := by
  let A := Icc a b ∩ g ⁻¹' S
  let q := b-a
  have hq : 0<q := sub_pos.mpr hab
  have hm : StrictMono g := strictMono_of_deriv_pos hPos
  have hsA : MeasurableSet A := measurableSet_Icc.inter (hS.preimage hg.continuous.measurable)
  have hIm : g '' A=S := by
    refine subset_antisymm (fun _ hy => ?_) (fun s hs => ?_)
    · obtain ⟨x,hx,rfl⟩ := hy
      exact hx.2
    · have hs' : s∈Icc (g a) (g b) := by rw [ha,hb]; exact hT hs
      obtain ⟨x,hx,hgX⟩ := intermediate_value_Icc hab.le hg.continuous.continuousOn hs'
      exact ⟨x,⟨hx,by change g x∈S; rw [hgX]; exact hs⟩,hgX⟩
  obtain ⟨r,hr,hMean⟩ := exists_deriv_eq_slope g hab hg.continuous.continuousOn hg.differentiableOn
  rw [ha,hb,show t+1-t=1 by ring] at hMean
  have hD (x : ℝ) (hx : x∈A) :
      exp (-D)/q ≤ deriv g x ∧ deriv g x ≤ exp D/q := by
    have h := abs_le.mp (hDist x hx.1 r (Ioo_subset_Icc_self hr))
    have hh (e : ℝ) : log (exp e/q)=e+log (deriv g r) := by
      rw [log_div (exp_pos e).ne' hq.ne',log_exp,hMean,
        log_div (by norm_num) hq.ne',log_one]
      ring
    constructor
    · apply (log_le_log_iff (div_pos (exp_pos _) hq) (hPos _)).1
      rw [hh]
      linarith only [h.1]
    · apply (log_le_log_iff (hPos _) (div_pos (exp_pos _) hq)).1
      rw [hh]
      linarith only [h.2]
  have hInt := lintegral_deriv_eq_volume_image_of_monotoneOn hsA
    (fun x _ => (hg x).hasDerivAt.hasDerivWithinAt) (hm.monotone.monotoneOn A)
  rw [hIm] at hInt
  have hV {c : ℝ} : (∫⁻ _ in A, ENNReal.ofReal c)=ENNReal.ofReal c*volume A := by
    rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have hLow : ENNReal.ofReal (exp (-D)/q)*volume A ≤ volume S := by
    rw [←hV,←hInt]
    exact lintegral_mono_ae ((ae_restrict_mem hsA).mono fun {x} hx => ENNReal.ofReal_le_ofReal (hD x hx).1)
  have hUp : volume S ≤ ENNReal.ofReal (exp D/q)*volume A := by
    rw [←hV,←hInt]
    exact lintegral_mono_ae ((ae_restrict_mem hsA).mono fun {x} hx => ENNReal.ofReal_le_ofReal (hD x hx).2)
  have hAfin : volume A≠∞ := ne_of_lt
    ((measure_mono (μ:=volume) (inter_subset_left : A⊆Icc a b)).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
  have hSfin : volume S≠∞ := ne_of_lt
    ((measure_mono (μ:=volume) hT).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
  have hRfin (c : ℝ) : ENNReal.ofReal c*volume A≠∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAfin
  have hRealLow := ENNReal.toReal_mono hSfin hLow
  have hRealUp := ENNReal.toReal_mono (hRfin _) hUp
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le hq.le)] at hRealLow hRealUp
  have hQfin : volume A / ENNReal.ofReal q≠∞ :=
    ENNReal.div_ne_top hAfin (ENNReal.ofReal_pos.mpr hq).ne'
  have hScaled (c : ℝ) : ENNReal.ofReal (exp c)*volume S≠∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfin
  change ENNReal.ofReal (exp (-D))*volume S ≤ volume A/ENNReal.ofReal q ∧
    volume A/ENNReal.ofReal q ≤ ENNReal.ofReal (exp D)*volume S
  constructor
  · apply (ENNReal.toReal_le_toReal (hScaled _) hQfin).1
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,ENNReal.toReal_div,ENNReal.toReal_ofReal hq.le]
    calc
      exp (-D)*(volume S).toReal ≤ exp (-D)*(exp D/q*(volume A).toReal) :=
        mul_le_mul_of_nonneg_left hRealUp (exp_pos _).le
      _ = (volume A).toReal/q := by rw [exp_neg]; field_simp [(exp_pos D).ne']
  · apply (ENNReal.toReal_le_toReal hQfin (hScaled _)).1
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,ENNReal.toReal_div,ENNReal.toReal_ofReal hq.le]
    calc
      (volume A).toReal/q = exp D*(exp (-D)/q*(volume A).toReal) := by rw [exp_neg]; field_simp [(exp_pos D).ne']
      _ ≤ exp D*(volume S).toReal := mul_le_mul_of_nonneg_left hRealLow (exp_pos _).le

/-- The normalized horizontal length on any full piece of an
actual pushed plaque has controlled density with respect to a
unit interval. The constant separates the horizontal Hessian
and horizontal feedback from the full curvature bound. -/
theorem lifted_unit_plaque_pushforward_density {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : ℝ×Z→ℝ×Z) (hF : ContDiff ℝ 2 F)
    {K : Set (ℝ×Z)} {Λ A B H : ℝ} (D : HorizontalConeJetBounds F K Λ A B H)
    {Hₓ : ℝ} (hHₓ : 0≤Hₓ)
    (hHorizontal : ∀ y∈K, ∀ v : Z, ‖v‖≤1 →
      |(fderiv ℝ (fderiv ℝ F) y (1,v) (1,v)).1|≤Hₓ)
    (z : Z) (hK : ∀ n t, (F^[n]) (t,z)∈K) (n : ℕ) :
    let g (t : ℝ) := (((F^[n]) (t,z))).1
    let D₀ := ((Hₓ+A*(2*H/(Λ^2-A-B)))/Λ)/(Λ-1)
    ∀ a b t : ℝ, a<b → g a=t → g b=t+1 →
    ∀ S : Set ℝ, MeasurableSet S → S⊆Icc t (t+1) →
      ENNReal.ofReal (exp (-D₀))*volume S ≤ volume (Icc a b ∩ g ⁻¹' S)/ENNReal.ofReal (b-a) ∧
      volume (Icc a b ∩ g ⁻¹' S)/ENNReal.ofReal (b-a) ≤ ENNReal.ofReal (exp D₀)*volume S := by
  let g (n : ℕ) (t : ℝ) := (((F^[n]) (t,z))).1
  let L := (Hₓ+A*(2*H/(Λ^2-A-B)))/Λ
  have hL : 0≤L := div_nonneg
    (add_nonneg hHₓ (mul_nonneg D.horizontalCross_nonneg
      (div_nonneg (mul_nonneg (by norm_num) D.hessian_nonneg) (by linarith only [D.curvature_room]))))
    (zero_lt_one.trans D.expander).le
  obtain ⟨J,h0,hDiff,hStep,hJ,hLog⟩ := lifted_horizontal_jacobian_sharp F hF D hHₓ hHorizontal z hK
  obtain ⟨hGrow,hDist⟩ := horizontal_iterate_log_distortion g J D.expander hL h0 hDiff hStep hJ hLog
  have hPos (x : ℝ) : 0<deriv (g n) x := (pow_pos (zero_lt_one.trans D.expander) n).trans_le (hGrow n x)
  dsimp only
  intro a b t hab ha hb S hS hST
  refine unit_plaque_pushforward_density (g n) (hDiff n) hPos hab ha hb ?_ S hS hST
  intro x hx y hy
  change x∈Icc a b at hx
  change y∈Icc a b at hy
  have hMono : Monotone (g n) := (strictMono_of_deriv_pos hPos).monotone
  have hX : (g n x)∈Icc t (t+1) := ⟨by rw [←ha]; exact hMono hx.1,by rw [←hb]; exact hMono hx.2⟩
  have hY : (g n y)∈Icc t (t+1) := ⟨by rw [←ha]; exact hMono hy.1,by rw [←hb]; exact hMono hy.2⟩
  have hWidth : |g n x-g n y|≤1 := abs_le.mpr ⟨by linarith only [hX.1,hY.2],by linarith only [hX.2,hY.1]⟩
  exact (hDist n x y).trans ((mul_le_mul_of_nonneg_left hWidth (div_nonneg hL (by linarith only [D.expander]))).trans_eq (mul_one _))

#print axioms unit_plaque_pushforward_density
#print axioms lifted_unit_plaque_pushforward_density

end
end BasinCrisis
