import NT.Analysis.CrackSupport.Datum

namespace MumfordShah

open Set Filter Real Function
open scoped Topology ContDiff

theorem scale_pos (j : ℕ) : 0<dyadicScale (j+1) := by unfold dyadicScale; positivity

theorem scale_ge_one (j : ℕ) : 1≤dyadicScale (j+1) :=
  one_le_pow₀ (by norm_num : (1:ℝ)≤2)

theorem center_summable : Summable center := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1:ℝ)/2<1)).mul_left (1/2)
  apply h.congr
  intro j
  simp [center,pow_succ,div_eq_mul_inv,mul_comm]

theorem finite_le_infty (k : ℕ) : (k:WithTop ℕ∞) ≤ ∞ := by
  rw [← WithTop.coe_natCast]
  exact WithTop.coe_le_coe.mpr le_top

theorem smooth_compact_derivative_bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (m : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k g x‖≤C := by
  have hb (k : ℕ) := (hgc.iteratedFDeriv k).exists_bound_of_continuous
    (hg.continuous_iteratedFDeriv (m:=k) (finite_le_infty k))
  induction m with
  | zero =>
    obtain ⟨B,hB⟩ := hb 0
    exact ⟨max 0 B,le_max_left _ _,fun k hk x => by
      have he : k=0 := by omega
      subst k
      exact (hB x).trans (le_max_right 0 B)⟩
  | succ m ih =>
    obtain ⟨C,hC,hCb⟩ := ih
    obtain ⟨B,hB⟩ := hb (m+1)
    refine ⟨max C B,hC.trans (le_max_left _ _),fun k hk x => ?_⟩
    by_cases he : k=m+1
    · exact he ▸ (hB x).trans (le_max_right _ _)
    · exact (hCb k (by omega) x).trans (le_max_left _ _)

theorem affine_derivative_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E→L[ℝ] F) (b : F) (x : E) {D : ℝ} (hD : 0≤D) (hT : ‖T‖≤D)
    {k : ℕ} (hk : 1≤k) :
    ‖iteratedFDeriv ℝ k (fun x => T x+b) x‖≤D^k := by
  have hd : fderiv ℝ (fun x => T x+b) = fun _ => T :=
    funext fun x => (T.hasFDerivAt (x:=x)).add_const b |>.fderiv
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  rw [← norm_iteratedFDeriv_fderiv,hd]
  cases i with
  | zero => simpa only [norm_iteratedFDeriv_zero,zero_add,pow_one] using hT
  | succ i =>
    rw [iteratedFDeriv_const_of_ne (by simp),Pi.zero_apply,norm_zero]
    exact pow_nonneg hD _

/-- Affinely rescaling a fixed compactly supported smooth profile by any
linear norms bounded by t_j^12 still gives a smooth sum, since all amplitudes
are bounded by exp(-t_j/4). This includes the accumulation edge x=0. -/
theorem smooth_dyadic_profile_series {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (T : ℕ → E→L[ℝ] F) (b : ℕ → F) (a : ℕ → ℝ)
    (hT : ∀ j, ‖T j‖≤(dyadicScale (j+1))^12)
    (ha : ∀ j, |a j| ≤ siteEta j) :
    let f := fun j x => a j*g (T j x+b j)
    (ContDiff ℝ ∞ fun x => ∑' j, f j x) ∧ (∀ x, Summable fun j => f j x) := by
  dsimp
  let A : ℕ → E → F := fun j x => T j x+b j
  have hA j : ContDiff ℝ ∞ (A j) := (T j).contDiff.add contDiff_const
  have hF j : ContDiff ℝ ∞ (fun x => a j*g (A j x)) := contDiff_const.mul (hg.comp (hA j))
  have hbound (k : ℕ) : ∀ᶠ j : ℕ in atTop, ∀ x,
      ‖iteratedFDeriv ℝ k (fun x => a j*g (A j x)) x‖≤center j := by
    obtain ⟨B,hB,hBk⟩ := smooth_compact_derivative_bounds hg hgc k
    have ht := ((power_exp_decays (12*k+1) (a:=1/4) (by norm_num)).const_mul
      ((k.factorial:ℝ)*B)).comp
      (dyadicScale_diverges.comp (tendsto_add_atTop_nat 1))
    rw [mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with j hj x
    let t := dyadicScale (j+1)
    have h0 : 0<t := scale_pos j
    have hc : t⁻¹≤center j := by
      rw [← radius_eq]
      unfold radius
      linarith only [center_pos j]
    have hf := norm_iteratedFDeriv_comp_le hg (hA j) (finite_le_infty k) x
      (fun i hi => hBk i hi (A j x)) (fun i hi _ =>
        affine_derivative_bound (T j) (b j) x (pow_nonneg h0.le 12) (hT j) hi)
    have hs : 0≤(k.factorial:ℝ)*B*(t^12)^k := by positivity
    change (k.factorial:ℝ)*B*(t^(12*k+1)*exp (-(1/4)*t))<1 at hj
    calc
      _ = |a j| * ‖iteratedFDeriv ℝ k (g ∘ A j) x‖ := by
        change ‖iteratedFDeriv ℝ k (fun x => a j • (g ∘ A j) x) x‖ = _
        rw [iteratedFDeriv_const_smul_apply' ((hg.comp (hA j)).contDiffAt.of_le (finite_le_infty k)),
          norm_smul,Real.norm_eq_abs]
      _ ≤ siteEta j*((k.factorial:ℝ)*B*(t^12)^k) := mul_le_mul (ha j) hf (norm_nonneg _) (eta_pos j).le
      _ ≤ t⁻¹ := by
        rw [← one_div,le_div_iff₀ h0]
        change exp (-t/4)*((k.factorial:ℝ)*B*(t^12)^k)*t≤1
        rw [show -t/4=-(1/4)*t by ring, ← pow_mul]
        rw [pow_add,pow_one] at hj
        linarith only [hj,show exp (-(1/4)*t)*((k.factorial:ℝ)*B*t^(12*k))*t =
          (k.factorial:ℝ)*B*(t^(12*k)*t*exp (-(1/4)*t)) by ring]
      _ ≤ _ := hc
  constructor
  · apply contDiff_tsum_of_eventually (v:=fun _ => center) hF (fun _ _ => center_summable)
    intro k _
    rw [Nat.cofinite_eq_atTop]
    exact hbound k
  · intro x
    apply Summable.of_norm_bounded_eventually center_summable
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hbound 0] with j hj
    simpa only [norm_iteratedFDeriv_zero] using hj x

theorem cutoff_compact {p q : ℝ} (K : Cutoff p q) : HasCompactSupport K.f := by
  apply HasCompactSupport.intro (K:=Icc (-q) q) isCompact_Icc
  intro x hx
  apply K.zero
  by_contra! hh
  have ha := abs_lt.mp hh
  exact hx ⟨ha.1.le,ha.2.le⟩

noncomputable def baseLinear (j : ℕ) : ℝ→L[ℝ] ℝ :=
  (dyadicScale (j+1)) • ContinuousLinearMap.id ℝ ℝ

theorem baseLinear_norm (j : ℕ) : ‖baseLinear j‖≤(dyadicScale (j+1))^12 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0≤(dyadicScale (j+1))^12)
  intro x
  change ‖(dyadicScale (j+1)) • x‖≤_
  rw [norm_smul,Real.norm_eq_abs (dyadicScale (j+1)),abs_of_pos (scale_pos j)]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (scale_ge_one j) (by norm_num)) (norm_nonneg _)

theorem base_affine_eval (j : ℕ) (x : ℝ) :
    baseLinear j x - baseLinear j (center j) = (x-center j)/radius j := by
  change dyadicScale (j+1)*x-dyadicScale (j+1)*center j = _
  rw [radius_eq,div_inv_eq_mul]
  ring

theorem smooth_slope : ContDiff ℝ ∞ slope := by
  let a := fun j => siteEta j^3
  have ha j : |a j| ≤ siteEta j := by
    have h0 := eta_pos j
    have h1 := (eta_le_center j).trans ((center_le j).trans (show (1:ℝ)/2≤1 by norm_num))
    change |siteEta j^3| ≤ _
    rw [abs_of_nonneg (pow_nonneg h0.le _),pow_succ]
    exact mul_le_of_le_one_left h0.le (pow_le_one₀ h0.le h1)
  let b := fun j => -baseLinear j (center j)
  have hₗ := smooth_dyadic_profile_series bump.smooth (cutoff_compact bump) baseLinear b siteEta
    baseLinear_norm (fun j => by rw [abs_of_pos (eta_pos j)])
  have hᵣ := smooth_dyadic_profile_series halo.smooth (cutoff_compact halo) baseLinear b a baseLinear_norm ha
  simp only [b,← sub_eq_add_neg,base_affine_eval] at hₗ hᵣ
  have he : slope = fun x => 1+ (∑' j, siteEta j*bump.f ((x-center j)/radius j)) -
      (∑' j, siteEta j^3*halo.f ((x-center j)/radius j)) := by
    funext x
    let L := fun j => siteEta j*bump.f ((x-center j)/radius j)
    let R := fun j => a j*halo.f ((x-center j)/radius j)
    have hsub : (∑' j, (L j - R j)) = (∑' j, L j)-(∑' j, R j) :=
      (hₗ.2 x).tsum_sub (hᵣ.2 x)
    change 1+(∑' j, (L j - R j)) = 1+(∑' j, L j)-(∑' j, R j)
    rw [hsub]
    ring
  rw [he]
  exact (contDiff_const.add hₗ.1).sub hᵣ.1

theorem smooth_baseDatum : ContDiff ℝ ∞ baseDatum := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (baseDatum_derivative x).differentiableAt,?_⟩
  rw [show deriv baseDatum = slope from funext fun x => (baseDatum_derivative x).deriv]
  exact smooth_slope

noncomputable def patchProfile (z : ℝ×ℝ) : ℝ :=
  z.1*xPatch.f z.1*yPatch.f z.2

theorem patchProfile_smooth : ContDiff ℝ ∞ patchProfile :=
  (contDiff_fst.mul (xPatch.smooth.comp contDiff_fst)).mul (yPatch.smooth.comp contDiff_snd)

theorem patchProfile_compact : HasCompactSupport patchProfile := by
  apply HasCompactSupport.intro (K:=Icc (-3:ℝ) 3 ×ˢ Icc (-2:ℝ) 2)
    (isCompact_Icc.prod isCompact_Icc)
  intro x hx
  by_cases h : 3≤|x.1|
  · simp [patchProfile,xPatch.zero _ h]
  · have h' : 2≤|x.2| := by
      by_contra! h₂
      have h₁ := abs_lt.mp (lt_of_not_ge h)
      have h₂' := abs_lt.mp h₂
      exact hx ⟨⟨h₁.1.le,h₁.2.le⟩,⟨h₂'.1.le,h₂'.2.le⟩⟩
    simp [patchProfile,yPatch.zero _ h']

noncomputable def patchLinear (j : ℕ) : (ℝ×ℝ)→L[ℝ] (ℝ×ℝ) :=
  ((dyadicScale (j+1)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (((dyadicScale (j+1))^12) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem patchLinear_norm (j : ℕ) : ‖patchLinear j‖≤(dyadicScale (j+1))^12 := by
  let t := dyadicScale (j+1)
  apply ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg (scale_pos j).le _)
  intro x
  change ‖(t*x.1,t^12*x.2)‖≤t^12*‖x‖
  rw [Prod.norm_def,norm_mul,norm_mul,Real.norm_eq_abs t,abs_of_pos (scale_pos j),
    Real.norm_eq_abs (t^12),abs_of_nonneg (pow_nonneg (scale_pos j).le _)]
  apply max_le
  · exact (mul_le_mul_of_nonneg_right (le_self_pow₀ (scale_ge_one j) (by norm_num))
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left
      (le_max_left _ _) (pow_nonneg (scale_pos j).le _))
  · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg (scale_pos j).le _)

theorem patch_affine_eval (j : ℕ) (p : ℝ×ℝ) :
    patchLinear j p-patchLinear j (center j,1/2) =
      ((p.1-center j)/radius j,(p.2-1/2)/siteH j) := by
  have hh : siteH j = ((dyadicScale (j+1))^12)⁻¹ := by
    unfold siteH notchHalfHeight fidelity
    rw [← pow_mul]
  rw [radius_eq,hh,div_inv_eq_mul,div_inv_eq_mul]
  ext <;> dsimp [patchLinear] <;> ring

/-- The actual two-dimensional datum is globally C∞, including across the
accumulation edge of the notches. Its two partial derivatives are the
ones checked on the notch and buffer regions in Datum.lean. -/
theorem smooth_fixed_datum : ContDiff ℝ ∞ (fun z : ℝ×ℝ => datum z.1 z.2) := by
  let a := fun j => siteEta j*radius j
  have ha j : |a j| ≤ siteEta j := by
    have hR : radius j≤1 := by unfold radius; linarith only [center_le j]
    change |siteEta j*radius j| ≤ _
    rw [abs_of_pos (mul_pos (eta_pos j) (radius_pos j))]
    exact mul_le_of_le_one_right (eta_pos j).le hR
  let b := fun j => -patchLinear j (center j,1/2)
  have hh := smooth_dyadic_profile_series patchProfile_smooth patchProfile_compact
    patchLinear b a patchLinear_norm ha
  simp only [b,← sub_eq_add_neg,patch_affine_eval] at hh
  have he (j : ℕ) (z : ℝ×ℝ) :
      a j*patchProfile ((z.1-center j)/radius j,(z.2-1/2)/siteH j) =
        notchTerm j z.1 z.2 := by
    dsimp [a,patchProfile,notchTerm]
    field_simp [(radius_pos j).ne']
  have hs := hh.1
  simp_rw [he] at hs
  exact (smooth_baseDatum.comp contDiff_fst).sub (hs.const_smul (2:ℝ))

#print axioms smooth_fixed_datum

end MumfordShah
