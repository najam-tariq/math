import Witness.LanfordNextBracketExclusion

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology BigOperators
noncomputable section

/-- The derivative variation also controls a difference between two
perturbed inputs, relative to the derivative at the fixed point. -/
theorem lanford_return_difference_quadratic {p q w : WienerCoeffs} {r : ℝ}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hq : q∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hw : w∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hq' : ‖q-p‖≤r) (hw' : ‖w-p‖≤r) :
    ‖lanfordWeightedReturn q-lanfordWeightedReturn w-lanfordReturnDerivative p (q-w)‖≤
      150000*r*‖q-w‖ := by
  let A := lanfordReturnDerivative p
  let f := fun x : WienerCoeffs => lanfordWeightedReturn x-A x
  let df := fun x => lanfordReturnDerivative x-A
  let D := Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) ∩ Metric.closedBall p r
  have hqD : q∈D := ⟨hq,Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])⟩
  have hwD : w∈D := ⟨hw,Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])⟩
  have hDeriv (x : WienerCoeffs) (hx : x∈D) : HasFDerivWithinAt f (df x) D x :=
    ((lanfordWeightedReturn_hasFDerivAt
      (lanfordUnweight_domain_of_weighted_dist hx.1)).sub (A.hasFDerivAt (x:=x))).hasFDerivWithinAt
  have hBound (x : WienerCoeffs) (hx : x∈D) : ‖df x‖≤150000*r := by
    have hx' : ‖x-p‖≤r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx.2
    exact (lanfordReturnDerivative_variation_le hx.1 hp).trans (mul_le_mul_of_nonneg_left hx' (by norm_num))
  have hb := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜:=ℝ) hDeriv hBound
    ((convex_closedBall _ _).inter (convex_closedBall _ _)) hwD hqD
  have he : f q-f w=lanfordWeightedReturn q-lanfordWeightedReturn w-A (q-w) := by
    dsimp only [f]
    rw [map_sub]
    abel
  rwa [he] at hb

/-- A two-point version of the sharp inverse estimate, using the
actual seed scale. It controls the contracting inverse independently of
the separation of the two trial coordinates. -/
theorem LanfordCertifiedPhaseGraph.inverse_small_secant {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    {x y : ℝ} (hx : |x|≤(3:ℝ)/10^21) (hy : |y|≤(3:ℝ)/10^21) :
    |g.b y-g.b x|≤|y-x|/3 ∧
      |y-x-g.lam*(g.b y-g.b x)|≤(4000000000:ℝ)*max |x| |y| * |y-x| := by
  let r := max |x| |y|
  let a := g.b x
  let b := g.b y
  let A := lanfordReturnDerivative p
  let u := g.Γ a
  let v := g.Γ b
  have hr : r≤(3:ℝ)/10^21 := max_le hx hy
  have hR : r≤lanfordPhaseRadius := hr.trans (by rw [lanfordPhaseRadius_eq]; norm_num)
  have hxR : |x|≤lanfordPhaseRadius := (le_max_left _ _).trans hR
  have hyR : |y|≤lanfordPhaseRadius := (le_max_right _ _).trans hR
  have hr0 : 0≤r := (abs_nonneg x).trans (le_max_left _ _)
  have hρ : (g.lam-1/100)⁻¹≤1 := by
    apply inv_le_one_of_one_le₀
    linarith only [g.lam_lower]
  have hA : |a|≤r := ((g.inverse_size x hxR).trans
    (mul_le_of_le_one_left (abs_nonneg x) hρ)).trans (le_max_left _ _)
  have hB : |b|≤r := ((g.inverse_size y hyR).trans
    (mul_le_of_le_one_left (abs_nonneg y) hρ)).trans (le_max_right _ _)
  have hDomain (z : ℝ) (hz : |z|≤r) : ‖g.Γ z-p‖≤3*r := by
    have h := norm_sub_le_norm_sub_add_norm_sub (g.Γ z) (p+z • g.e) p
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at h
    have hE := g.quadratic z (hz.trans hR)
    rw [←sq_abs] at hE
    have hSmall : (446250000:ℝ) * |z|≤3/2 := by linarith only [hr,hz]
    have hBig := mul_le_mul_of_nonneg_right hSmall (abs_nonneg z)
    have hLin := mul_le_mul_of_nonneg_left g.e_norm (abs_nonneg z)
    nlinarith only [h,hE,hBig,hLin,hz]
  have hE₁ : ‖g.Γ y-g.Γ x-(y-x) • g.e‖≤446250000*r * |y-x| := by
    simpa only [r,max_comm] using g.chord_quad y x hyR hxR
  have hE₂ : ‖v-u-(b-a) • g.e‖≤446250000*r * |b-a| :=
    (g.chord_quad b a (hB.trans hR) (hA.trans hR)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (max_le hB hA) (by norm_num)) (abs_nonneg _))
  have hDiff : ‖v-u‖≤3*|b-a| := by
    have h := norm_sub_le_norm_sub_add_norm_sub (v-u) ((b-a) • g.e) 0
    rw [sub_zero,sub_zero,norm_smul,Real.norm_eq_abs] at h
    have hs : (446250000:ℝ)*r≤3/2 := by linarith only [hr]
    have hS := mul_le_mul_of_nonneg_right hs (abs_nonneg (b-a))
    have he := mul_le_mul_of_nonneg_left g.e_norm (abs_nonneg (b-a))
    linarith only [h,hE₂,hS,he]
  have hT : ‖g.Γ y-g.Γ x-A (v-u)‖ ≤ (1350000*r) * |b-a| := by
    have h := lanford_return_difference_quadratic hp (g.domain b (hB.trans hR))
      (g.domain a (hA.trans hR)) (hDomain b hB) (hDomain a hA)
    rw [g.inverse_return _ hyR,g.inverse_return _ hxR] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hDiff (by positivity)).trans_eq (by ring))
  have hAx : ‖A‖≤6 := lanfordReturn_derivative_norm_le_six hp
  have hAerr : ‖A (v-u-(b-a) • g.e)‖≤6*(446250000*r * |b-a|) :=
    (A.le_opNorm _).trans (mul_le_mul hAx hE₂ (norm_nonneg _) (by norm_num))
  have hAxis : ((y-x)-g.lam*(b-a)) • g.e =
      (g.Γ y-g.Γ x-A (v-u))+A (v-u-(b-a) • g.e)-
      (g.Γ y-g.Γ x-(y-x) • g.e) := by
    have he : A ((b-a) • g.e)=(g.lam*(b-a)) • g.e := by
      rw [map_smul,show A g.e=g.lam • g.e from g.right_eigen,smul_smul,mul_comm]
    rw [map_sub A (v-u) ((b-a) • g.e),he,sub_smul]
    abel
  have hUnit := (g.ell.le_opNorm g.e).trans (mul_le_of_le_one_left (norm_nonneg _) g.left_norm)
  rw [g.left_e,norm_one] at hUnit
  have hRes : |(y-x)-g.lam*(b-a)|≤446250000*r * |y-x|+(3000000000:ℝ)*r * |b-a| := by
    calc
      _ ≤ ‖((y-x)-g.lam*(b-a)) • g.e‖ := by
        rw [norm_smul,Real.norm_eq_abs]
        exact le_mul_of_one_le_right (abs_nonneg _) hUnit
      _ ≤ ‖g.Γ y-g.Γ x-A (v-u)‖+‖A (v-u-(b-a) • g.e)‖+‖g.Γ y-g.Γ x-(y-x) • g.e‖ := by
        rw [hAxis]
        exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by nlinarith only [hT,hAerr,hE₁,mul_nonneg hr0 (abs_nonneg (b-a))]
  have hCon : |b-a|≤|y-x|/3 := by
    have hP : g.lam>0 := by linarith only [g.lam_lower]
    have h := abs_add_le ((y-x)-g.lam*(b-a)) (-(y-x))
    rw [show (y-x)-g.lam*(b-a)+-(y-x)=-(g.lam*(b-a)) by ring,
      abs_neg,abs_mul,abs_of_pos hP,abs_neg] at h
    have h₁ : (446250000:ℝ)*r≤1/100 := by linarith only [hr]
    have h₂ : (3000000000:ℝ)*r≤1/100 := by linarith only [hr]
    have ht := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (y-x))
    have hu := mul_le_mul_of_nonneg_right h₂ (abs_nonneg (b-a))
    have hLamProd := mul_le_mul_of_nonneg_right g.lam_lower (abs_nonneg (b-a))
    nlinarith only [h,hRes,ht,hu,hLamProd,abs_nonneg (y-x)]
  refine ⟨hCon,?_⟩
  have hh := mul_le_mul_of_nonneg_left hCon (show 0≤(3000000000:ℝ)*r by positivity)
  exact hRes.trans (by nlinarith only [hh,mul_nonneg hr0 (abs_nonneg (y-x))])


private theorem inverse_small_iter {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    {z : ℝ} (hz : |z|≤(3:ℝ)/10^21) (n : ℕ) :
    |(g.b^[n]) z|≤((1:ℝ)/3)^n*|z| := by
  have hzR : |z|≤lanfordPhaseRadius := hz.trans (by rw [lanfordPhaseRadius_eq]; norm_num)
  have hρ : (g.lam-1/100)⁻¹≤(1:ℝ)/3 := by
    have hp : 0<g.lam-1/100 := by linarith only [g.lam_lower]
    have h3 : (3:ℝ)≤g.lam-1/100 := by linarith only [g.lam_lower]
    simpa only [one_div] using (inv_le_inv₀ hp (by norm_num : (0:ℝ)<3)).2 h3
  have hρ₀ : 0≤(g.lam-1/100)⁻¹ := inv_nonneg.mpr (by linarith only [g.lam_lower])
  exact (g.inverse_iter_bound hzR n).1.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ₀ hρ n) (abs_nonneg _))

private theorem inverse_small_iter_in {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    {z : ℝ} (hz : |z|≤(3:ℝ)/10^21) (n : ℕ) :
    |(g.b^[n]) z|≤(3:ℝ)/10^21 :=
  (inverse_small_iter g hz n).trans
    ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans hz)

private theorem phase_limit_small {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hLam : g.lam≤5) {z : ℝ} (hz : |z|≤(3:ℝ)/10^21) :
    Tendsto (fun n : ℕ => g.lam^n*(g.b^[n]) z) atTop (𝓝 (g.κ z)) := by
  have hlam : 0<g.lam := by linarith only [g.lam_lower]
  have hIn (n : ℕ) : |(g.b^[n]) z|≤lanfordPhaseRadius :=
    (inverse_small_iter_in g hz n).trans (by rw [lanfordPhaseRadius_eq]; norm_num)
  have hId (n : ℕ) : g.κ z=g.lam^n*g.κ ((g.b^[n]) z) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = _ := ih
        _ = _ := by
          rw [iterate_succ_apply',g.phase_scale _ (hIn n),pow_succ]
          field_simp [hlam.ne']
  have hPower : Tendsto (fun n : ℕ => (g.lam/9)^n) atTop (𝓝 (0:ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_of_pos (div_pos hlam (by norm_num))]; linarith)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun n => dist_nonneg) _ (by simpa only [mul_zero] using hPower.const_mul (g.K*z^2))
  intro n
  rw [Real.dist_eq,hId n,←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg hlam.le _),abs_sub_comm]
  have hI := pow_le_pow_left₀ (abs_nonneg _) (inverse_small_iter g hz n) 2
  rw [sq_abs,mul_pow,sq_abs,pow_right_comm (1/3:ℝ) n 2,show (1/3:ℝ)^2=1/9 by norm_num] at hI
  have h := (g.phase_quad _ (hIn n)).trans (mul_le_mul_of_nonneg_left hI g.K_nonneg)
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hlam.le _)).trans_eq ?_
  rw [show (g.lam/9)^n=g.lam^n*((1:ℝ)/9)^n by rw [div_pow,div_pow,one_pow,one_div,div_eq_mul_inv]]
  ring

/-- On the tiny seed interval the linearizing phase has a uniform
two-point bound. The proof sums the normalized inverse secants. -/
theorem LanfordCertifiedPhaseGraph.phase_small_lipschitz {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hLam : g.lam≤5) {x y : ℝ} (hx : |x|≤(3:ℝ)/10^21) (hy : |y|≤(3:ℝ)/10^21) :
    |g.κ y-g.κ x|≤2 * |y-x| := by
  let r := max |x| |y|
  let u := fun n => (g.b^[n]) x
  let v := fun n => (g.b^[n]) y
  let D := fun n => g.lam^n*(v n-u n)
  let q := g.lam/9
  have hlam : 0<g.lam := by linarith only [g.lam_lower]
  have hq : 0≤q := by dsimp only [q]; positivity
  have hq₁ : q<1 := by dsimp only [q]; linarith
  have hr := max_le hx hy
  have hr0 : 0≤r := (abs_nonneg x).trans (le_max_left _ _)
  have hU (n : ℕ) := inverse_small_iter_in g hx n
  have hV (n : ℕ) := inverse_small_iter_in g hy n
  have hMax (n : ℕ) : max |u n| |v n|≤((1:ℝ)/3)^n*r :=
    max_le ((inverse_small_iter g hx n).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
      ((inverse_small_iter g hy n).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
  have hD (n : ℕ) : |v n-u n|≤((1:ℝ)/3)^n * |y-x| := by
    induction n with
    | zero => simp [v,u]
    | succ n ih =>
      have h := (g.inverse_small_secant hp (hU n) (hV n)).1
      change |g.b (v n)-g.b (u n)|≤_ at h
      have h' := h.trans (div_le_div_of_nonneg_right ih (by norm_num))
      rw [show v (n+1)=g.b (v n) from iterate_succ_apply' _ _ _,
        show u (n+1)=g.b (u n) from iterate_succ_apply' _ _ _]
      exact h'.trans_eq (by rw [pow_succ]; ring)
  have hStep (n : ℕ) : |D (n+1)-D n|≤4000000000*r*q^n * |y-x| := by
    have h := (g.inverse_small_secant hp (hU n) (hV n)).2
    have hD' : D (n+1)-D n= -g.lam^n*((v n-u n)-g.lam*(v (n+1)-u (n+1))) := by
      dsimp only [D]
      rw [pow_succ]
      ring
    have hUn : u (n+1)=g.b (u n) := iterate_succ_apply' _ _ _
    have hVn : v (n+1)=g.b (v n) := iterate_succ_apply' _ _ _
    rw [hD',abs_mul,abs_neg,abs_of_nonneg (pow_nonneg hlam.le _),hUn,hVn]
    change |(v n-u n)-g.lam*(g.b (v n)-g.b (u n))|≤_ at h
    have hMid : 4000000000 * max |u n| |v n| * |v n-u n| ≤
        (4000000000*(((1:ℝ)/3)^n*r))*(((1:ℝ)/3)^n * |y-x|) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hMax n) (by norm_num)) (hD n)
        (abs_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_left (h.trans hMid) (pow_nonneg hlam.le n)).trans_eq ?_
    have hpow : q^n=g.lam^n*(((1:ℝ)/3)^n*((1:ℝ)/3)^n) := by
      dsimp only [q]
      rw [←mul_pow,←mul_pow]
      congr 1
      ring
    rw [hpow]
    ring
  have hN (n : ℕ) : |D n|≤ |y-x|+4000000000*r*(∑ j∈Finset.range n,q^j) * |y-x| := by
    induction n with
    | zero => simp [D,u,v]
    | succ n ih =>
      have hh : |D (n+1)|≤|D n|+|D (n+1)-D n| := by
        simpa only [add_sub_cancel] using abs_add_le (D n) (D (n+1)-D n)
      exact (hh.trans (add_le_add ih (hStep n))).trans_eq (by rw [Finset.sum_range_succ]; ring)
  have hSeries (n : ℕ) : (∑ j∈Finset.range n,q^j)≤9/4 := by
    rw [geom_sum_eq hq₁.ne]
    have hQ : q-1≠0 := sub_ne_zero.mpr hq₁.ne
    have hQ' : 1-q≠0 := (sub_pos.mpr hq₁).ne'
    have hEq : (q^n-1)/(q-1)=(1-q^n)/(1-q) := by
      field_simp [hQ,hQ']
      ring
    rw [hEq]
    refine (div_le_iff₀ (sub_pos.mpr hq₁)).2 ?_
    have hq' : q≤5/9 := by dsimp only [q]; linarith
    linarith only [pow_nonneg hq n,hq']
  have hB (n : ℕ) : |D n|≤2 * |y-x| := by
    have h0 := mul_le_mul_of_nonneg_left (hSeries n) (show 0≤(4000000000:ℝ)*r by positivity)
    have h1 : (4000000000:ℝ)*r*(9/4)≤1 := by linarith only [hr]
    have hh := mul_le_mul_of_nonneg_right (h0.trans h1) (abs_nonneg (y-x))
    linarith only [hN n,hh]
  have hLim : Tendsto (fun n => |D n|) atTop (𝓝 |g.κ y-g.κ x|) := by
    simpa only [D,u,v,←mul_sub] using ((phase_limit_small g hLam hy).sub (phase_limit_small g hLam hx)).abs
  exact le_of_tendsto_of_tendsto hLim tendsto_const_nhds (Eventually.of_forall hB)

#print axioms LanfordCertifiedPhaseGraph.phase_small_lipschitz
#print axioms lanford_return_difference_quadratic
#print axioms LanfordCertifiedPhaseGraph.inverse_small_secant

end
end FeigenbaumTangency
