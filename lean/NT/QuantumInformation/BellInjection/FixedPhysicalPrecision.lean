import NT.QuantumInformation.BellInjection.GrowingPhysicalPrecision
import NT.QuantumInformation.BellInjection.GibbsWeights

open Filter Set MeasureTheory
open scoped Classical Topology
namespace FastScramblers
noncomputable section

lemma fixed_cutGrid_error_limits (d : ℕ) (hd : 0<d) {γ : ℝ} (hγ : 0≤γ) (hγ₁ : γ≤1) :
    Tendsto (fun n : ℕ => ((n:ℝ)^2)⁻¹) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ((n:ℝ)^2)⁻¹+4*cutGridInterpolationError n γ) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ((n:ℝ)^2)⁻¹+
      20*(1+(n/2:ℕ)*Real.log (d:ℝ))*cutGridInterpolationError n γ) atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow (k : ℕ) (hk : k≠0) : Tendsto (fun n : ℕ => ((n:ℝ)^k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hk).comp hcast)
  have hΔ : ∀ᶠ n in atTop,cutGridInterpolationError n γ≤2/((n:ℝ)^4) :=
    (eventually_gt_atTop (0:ℕ)).mono (fun _ hn => cutGridInterpolationError_le hn hγ hγ₁)
  have hΔ₀ (n : ℕ) : 0≤cutGridInterpolationError n γ := by unfold cutGridInterpolationError; positivity
  have hδ : Tendsto (fun n => cutGridInterpolationError n γ) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall hΔ₀) hΔ ?_
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_const_nhds (x := (2:ℝ))).mul (hpow 4 (by decide))
  have hl := Real.log_nonneg (show (1:ℝ)≤d by exact_mod_cast (show 1≤d from hd))
  let C : ℝ := 40*(1+Real.log (d:ℝ))
  have hE : Tendsto (fun n : ℕ => 20*(1+(n/2:ℕ)*Real.log (d:ℝ))*cutGridInterpolationError n γ)
      atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun n : ℕ => C/(n:ℝ)^3) (Filter.Eventually.of_forall (fun n => ?_)) ?_ ?_
    · exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg zero_le_one
        (mul_nonneg (Nat.cast_nonneg _) hl))) (hΔ₀ n)
    · filter_upwards [hΔ,eventually_ge_atTop (1:ℕ)] with n hn hn₁
      have x₀ : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
      have x₁ : 1≤(n:ℝ) := by exact_mod_cast hn₁
      have hx : ((n/2:ℕ):ℝ)≤n := by exact_mod_cast Nat.div_le_self n 2
      have ha := mul_le_mul_of_nonneg_right hx hl
      have hcoef : 20*(1+(n/2:ℕ)*Real.log (d:ℝ))≤20*(1+Real.log (d:ℝ))*(n:ℝ) := by
        nlinarith only [ha,x₁]
      calc
        _ ≤ (20*(1+Real.log (d:ℝ))*(n:ℝ))*(2/((n:ℝ)^4)) :=
          mul_le_mul hcoef hn (hΔ₀ n) (mul_nonneg (by linarith) (Nat.cast_nonneg n))
        _ = C/(n:ℝ)^3 := by unfold C; field_simp [x₀.ne']; ring
    · change Tendsto (fun n : ℕ => C/(n:ℝ)^3) atTop (𝓝 0)
      simpa only [div_eq_mul_inv,mul_zero] using (tendsto_const_nhds (x := C)).mul (hpow 3 (by decide))
  have h₂ := hpow 2 (by decide)
  exact ⟨h₂, by simpa only [add_zero,mul_zero] using h₂.add ((tendsto_const_nhds (x := (4:ℝ))).mul hδ),
    by simpa only [add_zero] using h₂.add hE⟩

lemma exists_fixed_scaled_dephasing_window (d : ℕ) (hd : 0<d) {γ q : ℝ} (hγ : 0<γ) (hq : 0<q) :
    ∃ T>0,(d:ℝ)^6*dephasingEnvelope d γ T (1/4)≤q := by
  let x : ℝ := d
  have hx : 0<x := Nat.cast_pos.mpr hd
  let u : ℝ := max 1 (-Real.log (q/x^6))
  have hu₁ : 1≤u := le_max_left _ _
  have hu : 0<u := by linarith
  let T : ℝ := Real.sqrt (8*x^4*u)/γ
  have hT : 0<T := div_pos (Real.sqrt_pos.mpr (by positivity)) hγ
  have hsq : (γ*T)^2=8*x^4*u := by
    unfold T
    rw [mul_div_cancel₀ _ hγ.ne',Real.sq_sqrt (by positivity)]
  have he : dephasingEnvelope d γ T (1/4)=Real.exp (-u) := by
    unfold dephasingEnvelope
    change Real.exp (-(1/4:ℝ)*(γ*T)^2/(2*x^4))=_
    rw [hsq]
    congr 1
    field_simp [hx.ne']
    <;> ring
  refine ⟨T,hT,?_⟩
  rw [he]
  have hlog : -u≤Real.log (q/x^6) := neg_le.mp (le_max_right _ _)
  have hr := (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (div_pos hq (by positivity)))
  change x^6*Real.exp (-u)≤q
  exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (by field_simp [hx.ne'])

/-- A single positive fixed coupling parameter can also meet any
specified bound on the spectral Gibbs trace distance at fixed β.
This is a separate choice from the dimension and time window. -/
theorem exists_fixed_thermal_coupling (β : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ γ : ℝ,0<γ ∧ γ≤1 ∧ ∀ (d m n : ℕ) [NeZero d] [NeZero m],0<n →
      gibbsDiagonalDistance d (J := Fin n) m (collectiveScale γ n) β≤ε := by
  let X := Real.log (1+ε^2)
  let Y := 2*β^2+1
  let γ := min 1 (Real.sqrt (X/Y))
  have hX : 0<X := Real.log_pos (by nlinarith only [sq_pos_of_pos hε])
  have hY : 0<Y := by unfold Y; positivity
  have hY' : 2*β^2≤Y := le_add_of_nonneg_right zero_le_one
  have hroot := Real.sqrt_pos.mpr (div_pos hX hY)
  have hγ : 0<γ := lt_min zero_lt_one hroot
  have hγ₂ : γ^2≤X/Y := by
    have h := (sq_le_sq₀ hγ.le hroot.le).mpr (min_le_right _ _)
    rwa [Real.sq_sqrt (div_nonneg hX.le hY.le)] at h
  have hγβ : 2*β^2*γ^2≤X := by
    calc
      _ ≤ 2*β^2*(X/Y) := mul_le_mul_of_nonneg_left hγ₂ (by positivity)
      _ ≤ Y*(X/Y) := mul_le_mul_of_nonneg_right hY' (by positivity)
      _ = X := by field_simp [hY.ne']
  refine ⟨γ,hγ,min_le_left _ _,?_⟩
  intro d m n _ _ hn
  refine (gibbsDiagonalDistance_le d (J := Fin n) m (collectiveScale γ n) β).trans ?_
  rw [Fintype.card_fin]
  have hpr : (2*(n:ℝ)*β^2*(collectiveScale γ n)^2)=2*β^2*γ^2 := by
    unfold collectiveScale
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
    <;> ring
  rw [hpr]
  apply Real.sqrt_le_iff.mpr
  refine ⟨hε.le,?_⟩
  have h := Real.exp_le_exp.mpr hγβ
  rw [show X=Real.log (1+ε^2) from rfl,Real.exp_log (by positivity)] at h
  linarith only [h]

/-- For any prescribed positive tolerance and a fixed positive
coupling parameter at most one, choose an even local dimension once
and a constant time window. Every sufficiently large even system
then has one reservoir meeting that tolerance on every physical cut
and normalized pure referenced input. -/
theorem fixed_dimension_allPhysical_precision {ε γ : ℝ} (hε : 0<ε) (hγ : 0<γ) (hγ₁ : γ≤1) :
    ∃ (m : ℕ) (_hm : NeZero m) (_hd : NeZero (2*m)), 2≤m ∧
      ∃ T>0, ∀ᶠ n : ℕ in atTop,Even n →
        ∃ ξ, @AllPhysicalCutPrecision (2*m) _hd n m _hm (Site (2*m)) _ _ _ rfl γ T ε ξ := by
  obtain ⟨m,hm⟩ := exists_nat_ge (max 2 (max (8/ε) (128/ε^2)))
  have hm₂ : 2≤m := by exact_mod_cast (le_max_left (2:ℝ) _).trans hm
  let d : ℕ := 2*m
  let x : ℝ := d
  have hd₄ : 4≤d := by dsimp [d]; omega
  have hd : 0<d := by omega
  have hx : 0<x := Nat.cast_pos.mpr hd
  have hx₁ : 1≤x := by unfold x; exact_mod_cast (show 1≤d from hd)
  have hmx : (m:ℝ)≤x := by
    unfold x d
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hDinv : 1/x≤ε/8 := by
    have h := ((le_max_left (8/ε) (128/ε^2)).trans (le_max_right (2:ℝ) _)).trans (hm.trans hmx)
    have hh := (div_le_iff₀ hε).mp h
    apply (div_le_iff₀ hx).mpr
    linarith only [hh]
  have hDinv2 : 1/x^2≤ε/8 := by
    have hxs : x≤x^2 := by nlinarith only [hx₁,sq_nonneg (x-1)]
    exact (div_le_div_of_nonneg_left (by norm_num) hx hxs).trans hDinv
  have hDroot : Real.sqrt (2/x)≤ε/8 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have h := ((le_max_right (8/ε) (128/ε^2)).trans (le_max_right (2:ℝ) _)).trans (hm.trans hmx)
    have hh := (div_le_iff₀ (sq_pos_of_pos hε)).mp h
    apply (div_le_iff₀ hx).mpr
    nlinarith only [hh]
  let q := min (ε/8) 1
  have hq : 0<q := lt_min (by positivity) zero_lt_one
  obtain ⟨T,hT,hZ⟩ := exists_fixed_scaled_dephasing_window d hd hγ hq
  let Z := (d:ℝ)^6*dephasingEnvelope d γ T (1/4)
  have hZ₀ : 0≤Z := by unfold Z dephasingEnvelope; positivity
  have hZ₁ : Z≤1 := hZ.trans (min_le_right _ _)
  have hZε : Z≤ε/8 := hZ.trans (min_le_left _ _)
  have hTr : scramblingTraceBudget d γ T≤ε/8 := by
    unfold scramblingTraceBudget
    have hD : (d:ℝ)^2*((d:ℝ)^4*dephasingEnvelope d γ T (1/4))=Z := by unfold Z; ring
    rw [hD]
    exact (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hx.le)).trans hDroot
  have hEn : scramblingEntropyBudget d γ T≤ε/4 := by
    unfold scramblingEntropyBudget
    have hD : (d:ℝ)^2*((d:ℝ)^4*dephasingEnvelope d γ T (1/4))=Z := by unfold Z; ring
    rw [hD,Real.log_mul (by positivity) (by positivity)]
    have hlogZ := Real.log_le_sub_one_of_pos (show 0<1+Z by positivity)
    have hlogD := Real.log_le_sub_one_of_pos (show 0<1+1/x^2 by positivity)
    change Real.log (1+Z)+Real.log (1+1/x^2)≤_
    linarith only [hlogZ,hlogD,hDinv2,hZε]
  have hΔ : uniformCutError d γ T≤ε/8 := by
    unfold uniformCutError
    apply le_trans _ hZε
    unfold Z
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx₁ (by decide)) (by unfold dephasingEnvelope; positivity)
  have hiTr : Real.sqrt (1/x)≤ε/8 :=
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by norm_num) hx.le)).trans hDroot
  have hiEn : Real.log (1+1/x)≤ε/8 := by
    have h := Real.log_le_sub_one_of_pos (show 0<1+1/x by positivity)
    linarith only [hDinv,h]
  letI hm' : NeZero m := ⟨by omega⟩
  letI hd' : NeZero d := ⟨hd.ne'⟩
  obtain ⟨h₀,h₁,h₂⟩ := fixed_cutGrid_error_limits d hd hγ.le hγ₁
  have he := eventually_fixed_joint_largestCut d m (R := Site d) (rfl : d=2*m) hd₄ (ZMod.card d) hγ.le hT.le
  have hq₂ : (0:ℝ)<ε/2 := by positivity
  refine ⟨m,hm',hd',hm₂,T,hT,?_⟩
  filter_upwards [he,h₀.eventually (eventually_lt_nhds hq₂),h₁.eventually (eventually_lt_nhds hq₂),
      h₂.eventually (eventually_lt_nhds hq₂)] with n he h₀' h₁' h₂' hn
  obtain ⟨ξ,hξ⟩ := he hn
  have h := joint_largestCut_to_allPhysical d m (R := Site d) (rfl : d=2*m) γ T ξ hξ
  refine ⟨ξ,?_,?_⟩
  · intro S hs
    have hh := h.1 S hs
    change Real.sqrt (1/(d:ℝ))≤ε/8 at hiTr
    change Real.log (1+1/(d:ℝ))≤ε/8 at hiEn
    exact ⟨hh.1.trans (by linarith only [hiTr,h₀',hε]),hh.2.trans (by linarith only [hiEn,h₀',hε])⟩
  · intro S ψ t hs ht
    have hh := h.2 S ψ t hs ht
    exact ⟨hh.1.trans (by unfold cutGridInterpolationError at h₁'; linarith only [hTr,hΔ,h₁',hε]),
      hh.2.trans (by unfold cutGridInterpolationError at h₂'; linarith only [hEn,h₂',hε])⟩

#print axioms exists_fixed_scaled_dephasing_window
#print axioms exists_fixed_thermal_coupling
#print axioms fixed_dimension_allPhysical_precision

end
end FastScramblers
