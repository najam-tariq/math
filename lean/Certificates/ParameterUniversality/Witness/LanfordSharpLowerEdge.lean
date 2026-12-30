import Witness.LanfordNextBracketExclusion

namespace FeigenbaumTangency
open Set Filter Function
open LanfordGrid
open scoped Topology
noncomputable section

/-- The segment version of the derivative-modulus estimate needs no
extra margin for an entire translated ball around the fixed point. -/
theorem lanford_return_quadratic_on_segment {p q : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hq : q∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) :
    ‖lanfordWeightedReturn q-lanfordWeightedReturn p-lanfordReturnDerivative p (q-p)‖≤
      150000*‖q-p‖^2 := by
  let A := lanfordReturnDerivative p
  let f := fun x : WienerCoeffs => lanfordWeightedReturn x-A x
  let df := fun x => lanfordReturnDerivative x-A
  let D := Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) ∩ Metric.closedBall p ‖q-p‖
  have hpD : p∈D := ⟨hp,Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hqD : q∈D := ⟨hq,Metric.mem_closedBall.mpr (by rw [dist_eq_norm])⟩
  have hDeriv (x : WienerCoeffs) (hx : x∈D) : HasFDerivWithinAt f (df x) D x :=
    ((lanfordWeightedReturn_hasFDerivAt
      (lanfordUnweight_domain_of_weighted_dist hx.1)).sub (A.hasFDerivAt (x:=x))).hasFDerivWithinAt
  have hBound (x : WienerCoeffs) (hx : x∈D) : ‖df x‖≤150000*‖q-p‖ := by
    have hx' : ‖x-p‖≤‖q-p‖ := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx.2
    exact (lanfordReturnDerivative_variation_le hx.1 hp).trans (mul_le_mul_of_nonneg_left hx' (by norm_num))
  have hb := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜:=ℝ) hDeriv hBound
    ((convex_closedBall _ _).inter (convex_closedBall _ _)) hpD hqD
  have he : f q-f p=lanfordWeightedReturn q-lanfordWeightedReturn p-A (q-p) := by
    dsimp only [f]
    rw [map_sub]
    abel
  rw [he] at hb
  exact hb.trans_eq (by ring)

/-- Near the origin the inverse error is quadratic in the actual
phase coordinate, with a fully explicit constant. -/
theorem LanfordCertifiedPhaseGraph.inverse_residual_quadratic {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) {y : ℝ} (hy : |y|≤lanfordPhaseRadius) :
    |y-g.lam*g.b y|≤(4000000000:ℝ)*y^2 := by
  let x := g.b y
  let A := lanfordReturnDerivative p
  let E := fun z : ℝ => g.Γ z-(p+z • g.e)
  let B := g.Γ x
  have hρ : (g.lam-1/100)⁻¹≤1 := by
    apply inv_le_one_of_one_le₀
    linarith only [g.lam_lower]
  have hX : |x|≤|y| := (g.inverse_size y hy).trans (mul_le_of_le_one_left (abs_nonneg _) hρ)
  have hx := hX.trans hy
  have hB := g.domain x hx
  have hFix : lanfordWeightedReturn p=p := by
    unfold lanfordWeightedReturn
    rw [lanfordWeightedNewton_fixed_implies_return_fixed hN,lanfordWeight_unweight]
  have hAx : ‖A‖≤6 := lanfordReturn_derivative_norm_le_six hp
  have hNorm : ‖B-p‖≤3*|y| := by
    have h := norm_sub_le_norm_sub_add_norm_sub B (p+x • g.e) p
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at h
    have hE := g.quadratic x hx
    rw [←sq_abs] at hE
    have hSmall : (446250000:ℝ)*|x|≤3/2 := by
      rw [lanfordPhaseRadius_eq] at hx
      linarith only [hx]
    have hBig := mul_le_mul_of_nonneg_right hSmall (abs_nonneg x)
    have hLin := mul_le_mul_of_nonneg_left g.e_norm (abs_nonneg x)
    nlinarith only [h,hE,hBig,hLin,hX]
  have hE₁ : ‖E y‖≤446250000*y^2 := g.quadratic y hy
  have hE₂ : ‖E x‖≤446250000*y^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hX 2
    rw [sq_abs,sq_abs] at h
    exact (g.quadratic x hx).trans (mul_le_mul_of_nonneg_left h (by norm_num))
  have hR : ‖g.Γ y-p-A (B-p)‖≤1350000*y^2 := by
    have hh := lanford_return_quadratic_on_segment hp hB
    rw [hFix,g.inverse_return _ hy] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hNorm 2)
      (by norm_num)).trans_eq (by rw [mul_pow,sq_abs]; ring))
  have hAxis : (y-g.lam*x) • g.e=(g.Γ y-p-A (B-p))+A (E x)-E y := by
    have hh : A (x • g.e)= (g.lam*x) • g.e := by
      rw [map_smul,show A g.e=g.lam • g.e from g.right_eigen,smul_smul,mul_comm]
    dsimp only [E,B]
    simp only [map_sub,map_add,hh,sub_smul]
    abel
  have hUnit := (g.ell.le_opNorm g.e).trans (mul_le_of_le_one_left (norm_nonneg _) g.left_norm)
  rw [g.left_e,norm_one] at hUnit
  have hE : ‖A (E x)‖≤6*(446250000*y^2) :=
    (A.le_opNorm _).trans (mul_le_mul hAx hE₂ (norm_nonneg _) (by norm_num))
  calc
    _ ≤ ‖(y-g.lam*x) • g.e‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact le_mul_of_one_le_right (abs_nonneg _) hUnit
    _ ≤ ‖g.Γ y-p-A (B-p)‖+‖A (E x)‖+‖E y‖ := by
      rw [hAxis]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by linarith only [hR,hE,hE₁,sq_nonneg y]

theorem LanfordCertifiedPhaseGraph.trial_seed_abs_small {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) {s : ℝ} (hs : s∈Icc (0:ℝ) (5/12)) :
    |g.seedCoord s|≤(3:ℝ)/10^21 := by
  have hE : |g.ell trialVector|≤(115:ℝ)/100 := by
    rw [←Real.norm_eq_abs]
    exact (g.ell.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) g.left_norm).trans LanfordGrid.trialVector_norm)
  have hI := lanfordDepth32_input_bound_extended s hs
  rw [LanfordCertifiedPhaseGraph.seedCoord,abs_mul]
  exact (mul_le_mul hI hE (abs_nonneg _) (by norm_num : (0:ℝ)≤16/10^22)).trans (by norm_num)

theorem LanfordCertifiedPhaseGraph.previousAmplitude_sharp {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) {s : ℝ} (hs : s∈Icc (0:ℝ) (5/12)) :
    (1-1/(10^9:ℝ))*s ≤ g.lam*g.previousAmplitude s := by
  let k := g.seedCoord 1
  have hk : k<0 := g.seedSlope_neg hp hN
  have hS := g.trial_seed_abs_small hs
  have hDom := ((g.extended_seed_preparation hp hN).2 s hs).1
  have hR := g.inverse_residual_quadratic hp hN hDom
  have hSmall : (4000000000:ℝ)*|g.seedCoord s|≤1/10^9 := by linarith only [hS]
  have hR' := hR.trans (show (4000000000:ℝ)*(g.seedCoord s)^2≤
      (1/10^9)*|g.seedCoord s| by
    rw [←sq_abs]
    nlinarith only [mul_le_mul_of_nonneg_right hSmall (abs_nonneg (g.seedCoord s))])
  let a := g.previousAmplitude s
  have hA : g.b (g.seedCoord s)=k*a := by
    rw [←g.previousAmplitude_coord hk.ne,g.seedCoord_linear]
  rw [hA,g.seedCoord_linear s] at hR'
  change |k*s-g.lam*(k*a)|≤1/10^9 * |k*s| at hR'
  rw [show k*s-g.lam*(k*a)=k*(s-g.lam*a) by ring,abs_mul,abs_mul,abs_of_nonneg hs.1,
    mul_left_comm (1/(10^9:ℝ))] at hR'
  have hC := le_of_mul_le_mul_left hR' (abs_pos.mpr hk.ne)
  linarith only [(abs_le.mp hC).2]

/-- The sharp phase calculation extends the same next-depth window
through 0.08923, without a new coefficient replay. -/
theorem LanfordCertifiedPhaseGraph.next_bracket_seam_sharp {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p)
    (hLo : (4669201609101:ℝ)/10^12≤g.lam)
    (hHi : g.lam≤(4669201609105:ℝ)/10^12) :
    ∀ x∈Icc (g.previousAmplitude lanfordDepth32High) ((8923:ℝ)/100000),
      ∃ s∈Icc lanfordDepth32High (5/12),
        g.previousAmplitude s=x ∧
        ∀ (c d : ℝ) (n : ℕ),
          d*g.trialAmplitude c x*((Real.sqrt g.lam)⁻¹)^n=
          d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^(n+1) := by
  have hOrd : lanfordDepth32High≤(5:ℝ)/12 := by norm_num [lanfordDepth32High]
  have hHigh : 0≤lanfordDepth32High := by norm_num [lanfordDepth32High]
  have hD (s : ℝ) (hs : s∈Icc lanfordDepth32High (5/12)) : |g.seedCoord s|≤lanfordPhaseRadius :=
    ((g.extended_seed_preparation hp hN).2 s ⟨hHigh.trans hs.1,hs.2⟩).1
  have hB := g.previousAmplitude_sharp hp hN (s:=(5:ℝ)/12) (by norm_num)
  have hR : g.lam*(8923/100000) < (1-1/(10^9:ℝ))*(5/12) := by linarith only [hHi]
  have hCut : (8923:ℝ)/100000 < g.previousAmplitude (5/12) :=
    lt_of_mul_lt_mul_left (hR.trans_le hB) (by linarith only [hLo])
  intro x hx
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hOrd (g.previousAmplitude_continuous hD)
    (show x∈Icc (g.previousAmplitude lanfordDepth32High) (g.previousAmplitude (5/12)) from
      ⟨hx.1,hx.2.trans hCut.le⟩)
  refine ⟨s,hs,he,?_⟩
  rw [←he]
  exact g.previousAmplitude_time (g.seedSlope_neg hp hN).ne (hD s hs)

/-- Read the positive next-depth endpoint at the same exact signed
time on the sharper lower strip. -/
theorem LanfordCertifiedPhaseGraph.actual_next_bracket_exclusion_sharp {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p)
    (hLo : (4669201609101:ℝ)/10^12≤g.lam)
    (hHi : g.lam≤(4669201609105:ℝ)/10^12)
    {G : ℝ → ℝ → ℝ} {c β : ℝ} (hc : c < 0) (hβ : 0 < β)
    (hLocal : ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
      ∀ x : ℝ, |x| ≤ lanfordPhaseRadius → g.K*|x| ≤ (1:ℝ)/2 → g.κ x=c*τ^2 →
      ∀ y∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n) y-
        lanfordRealCoeffMap (g.Γ x) y| ≤ ε)
    (hPrefix : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β → ∀ j ≤ n,
      finiteNormalizedTimeReturn G j (τ*((Real.sqrt g.lam)⁻¹)^n) 1 < 0)
    {d : ℝ} (hd : |d|=1) :
    ∀ᶠ n : ℕ in atTop, ∀ s∈Icc (g.previousAmplitude lanfordDepth32High) ((8923:ℝ)/100000),
      ¬ IsPeriodicPt (G (d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n)) (2^(n+34)) (0:ℝ) := by
  let I := Icc lanfordDepth32High ((5:ℝ)/12)
  let T := fun (n : ℕ) (s : ℝ) => d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n
  have hI : IsCompact I := isCompact_Icc
  have hSub : I ⊆ Ioc (0:ℝ) (5/12) := fun s hs =>
    ⟨(by norm_num [lanfordDepth32High] : 0<lanfordDepth32High).trans_le hs.1,hs.2⟩
  have hExt : I ⊆ lanfordExtendedCrossing := Icc_subset_Icc_left (by norm_num [lanfordDepth32High])
  have hIt := g.actual_moving_itinerary (N:=32) hp hNewton hI hSub hc hβ hLocal hPrefix
    (fun j hj s hs => g.extended_reference_windows hp hNewton j hj s (hExt hs)) d hd
  have hP : ∀ᶠ n : ℕ in atTop, ∀ s∈I, 0<finiteNormalizedTimeReturn G (n+32) (T n s) 1 :=
    (hIt.1 32 le_rfl).eventually_pos_endpoint hI (fun s hs =>
      (by norm_num : (0:ℝ)<1/10^8).trans_le (g.next_bracket_extension_positive hp hNewton s hs))
  have hNo : ∀ᶠ n in atTop, ∀ s∈I, ¬ IsPeriodicPt (G (T n s)) (2^(n+33)) (0:ℝ) := by
    filter_upwards [hP,hIt.2] with n hpN hPre s hs hPer
    have hDen := raw_scale_ne_zero_of_finite_prefix (G:=G) (t:=T n s) (n:=n+32)
      (by omega) (fun j hj => (hPre s hs j hj).ne)
    have hRaw : realReturnScale (G (T n s)) (n+32+1)=0 := by
      rw [show n+32+1=n+33 by omega]
      exact hPer
    have hz := hpN s hs
    rw [finite_return_endpoint_raw_ratio hDen.1 hDen.2,hRaw,zero_div] at hz
    exact (lt_irrefl _ hz).elim
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hNo] with n hn x hx
  obtain ⟨s,hs,_,hTime⟩ := g.next_bracket_seam_sharp hp hNewton hLo hHi x hx
  change ¬ IsPeriodicPt (G (T n x)) (2^(n+34)) (0:ℝ)
  rw [show T n x=T (n+1) s from hTime c d n,show n+34=n+1+33 by omega]
  exact hn s hs

#print axioms LanfordCertifiedPhaseGraph.actual_next_bracket_exclusion_sharp
#print axioms lanford_return_quadratic_on_segment
#print axioms LanfordCertifiedPhaseGraph.inverse_residual_quadratic
#print axioms LanfordCertifiedPhaseGraph.next_bracket_seam_sharp

end
end FeigenbaumTangency
