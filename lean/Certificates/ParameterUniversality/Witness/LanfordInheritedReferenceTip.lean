import Witness.LanfordExtendedCrossingComplete

namespace FeigenbaumTangency
open Set Function
open LanfordGrid
noncomputable section

private theorem half_geometric_slope : ∀ n : ℕ, ((n:ℝ)+1)*((1:ℝ)/2)^n ≤ 1 := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    have h : (n:ℝ)+1+1≤2*((n:ℝ)+1) := by linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have hh := mul_le_mul_of_nonneg_right h (pow_nonneg (by norm_num : 0≤(1:ℝ)/2) n)
    linarith only [ih,hh]

/-- Direct coefficient estimate for evaluation on a half-disk. -/
theorem wienerEval_half_lipschitz (P : WienerCoeffs) {x y : ℝ}
    (hx : |x|≤(1:ℝ)/2) (hy : |y|≤(1:ℝ)/2) :
    |wienerEval x P-wienerEval y P|≤‖P‖*|x-y| := by
  have hPow (n : ℕ) : |x^n-y^n|≤|x-y| := by
    cases n with
    | zero => simp
    | succ n =>
      have hm := pow_le_pow_left₀ (le_trans (abs_nonneg x) (le_max_left _ _)) (max_le hx hy) n
      refine (abs_pow_sub_pow_le (a:=x) (b:=y) (n:=n+1)).trans ?_
      rw [Nat.add_sub_cancel,Nat.cast_succ,mul_assoc]
      have hh := (mul_le_mul_of_nonneg_left hm (by positivity : 0≤(n:ℝ)+1)).trans (half_geometric_slope n)
      exact mul_le_of_le_one_right (abs_nonneg _) hh
  have hX := wienerEval_terms_summable P (hx.trans (by norm_num))
  have hY := wienerEval_terms_summable P (hy.trans (by norm_num))
  have hDiff := hX.sub hY
  have hB (n : ℕ) : |P n*x^n-P n*y^n|≤|P n| * |x-y| := by
    rw [←mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (hPow n) (abs_nonneg _)
  have hBound := (wiener_abs_summable P).mul_right |x-y|
  have hAbs := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hB hBound
  have hh := norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hAbs :
    Summable (fun n => ‖P n*x^n-P n*y^n‖))
  simp only [Real.norm_eq_abs] at hh
  unfold wienerEval
  rw [←hX.tsum_sub hY]
  refine hh.trans ?_
  rw [wiener_norm_eq,←tsum_mul_right]
  exact hAbs.tsum_le_tsum hB hBound

private theorem tip_old_arg {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) :
    |(x^2-1)/(5/2)|≤(2:ℝ)/5 := by
  have hsq : x^2≤1 := by
    have h := mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1] : 0≤1+x)
    nlinarith only [h]
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) (by norm_num))]
  have hnon := sq_nonneg x
  linarith only [hnon]

private theorem tip_old_sq {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) : |x^2|≤1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx)

theorem lanfordWienerRealMap_tip_bound {P : WienerCoeffs} (hP : ‖P‖≤2)
    {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) :
    |lanfordWienerRealMap P x-1|≤2*x^2 := by
  unfold lanfordWienerRealMap lanfordWienerSquaredEval
  rw [sub_sub_cancel_left,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm (x^2)]
  exact mul_le_mul_of_nonneg_right ((wienerEval_abs_le ((tip_old_arg hx).trans (by norm_num)) P).trans hP)
    (sq_nonneg _)

/-- A coarse explicit bound is enough for the reference tip. -/
theorem lanfordWienerRealMap_old_lipschitz {P : WienerCoeffs} (hP : ‖P‖≤2)
    {x y : ℝ} (hx : x∈Icc (-1:ℝ) 1) (hy : y∈Icc (-1:ℝ) 1) :
    |lanfordWienerRealMap P x-lanfordWienerRealMap P y|≤6*|x-y| := by
  let z := fun t : ℝ => (t^2-1)/(5/2)
  have hZX : |z x|≤(1:ℝ)/2 := (tip_old_arg hx).trans (by norm_num)
  have hZY : |z y|≤(1:ℝ)/2 := (tip_old_arg hy).trans (by norm_num)
  have hz : |z x-z y|= (2:ℝ)/5*|x^2-y^2| := by
    dsimp only [z]
    rw [show (x^2-1)/(5/2)-(y^2-1)/(5/2)=(2:ℝ)/5*(x^2-y^2) by ring,
      abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ)/5)]
  have hSq : |x^2-y^2|≤2*|x-y| := by
    rw [show x^2-y^2=(x-y)*(x+y) by ring,abs_mul,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (abs_add_le _ _).trans (by linarith [(abs_le.mpr hx : |x|≤1),(abs_le.mpr hy : |y|≤1)])
  have hE := (wienerEval_half_lipschitz P hZX hZY).trans (mul_le_mul_of_nonneg_right hP (abs_nonneg _))
  rw [hz] at hE
  have hY := (wienerEval_abs_le (hZY.trans (by norm_num)) P).trans hP
  change |1-x^2*wienerEval (z x) P-(1-y^2*wienerEval (z y) P)| ≤ _
  rw [show 1-x^2*wienerEval (z x) P-(1-y^2*wienerEval (z y) P)=
    -(x^2*(wienerEval (z x) P-wienerEval (z y) P)+(x^2-y^2)*wienerEval (z y) P) by ring,
    abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul (tip_old_sq hx) hE (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hY (abs_nonneg (x^2-y^2))
  linarith only [h₁,h₂,hSq,abs_nonneg (x-y)]

/-- The terminal reference's raw fourth iterate cannot vanish away
from its own endpoint zero. The interior evaluations also survive
the compact moving-value comparison. -/
theorem lanford_reference_tip_nonzero {P : WienerCoeffs} (hP : ‖P‖≤2)
    (hA : |lanfordWienerRealMap P 1|<(1:ℝ)/250)
    (hn : lanfordWienerRealMap P 1≠0) :
    let H := lanfordWienerRealMap P
    H 1∈Ioo (-1:ℝ) 1 ∧ H (H 1)∈Ioo (0:ℝ) 1 ∧ H (H (H 1))≠0 := by
  let H := lanfordWienerRealMap P
  let a := H 1
  have hA' : |a| < (1:ℝ)/250 := hA
  have hA0 : a≠0 := hn
  have ha : a∈Ioo (-1:ℝ) 1 := abs_lt.mp (hA'.trans (by norm_num))
  have hOld : a∈Icc (-1:ℝ) 1 := Ioo_subset_Icc_self ha
  have hHead : P 0=1-a := by
    dsimp only [a,H,lanfordWienerRealMap,lanfordWienerSquaredEval]
    rw [one_pow,sub_self,zero_div,wienerEval_zero_arg,one_mul,sub_sub_cancel]
  let z := (a^2-1)/(5/2)
  have hz := tip_old_arg hOld
  have hZ := wienerEval_half_lipschitz P (x:=z) (y:=0) (hz.trans (by norm_num)) (by norm_num)
  rw [sub_zero,wienerEval_zero_arg,hHead] at hZ
  have hW := hZ.trans (mul_le_mul hP hz (abs_nonneg _) (by norm_num))
  have hPos : 0<wienerEval z P := by linarith only [(abs_le.mp hW).1,(abs_lt.mp hA').2]
  have hQ := lanfordWienerRealMap_tip_bound hP hOld
  have haSq : a^2 < (1:ℝ)/62500 := by
    have h' := mul_lt_mul_of_pos_left hA' (by norm_num : (0:ℝ)<1/250)
    rw [←sq_abs]
    nlinarith only [h',mul_le_mul_of_nonneg_right hA'.le (abs_nonneg a)]
  have hB : H a∈Ioo (0:ℝ) 1 := by
    refine ⟨by linarith only [(abs_le.mp hQ).1,haSq],?_⟩
    change 1-a^2*wienerEval z P<1
    have hh := mul_pos (sq_pos_of_ne_zero hA0) hPos
    linarith only [hh]
  have hBold : H a∈Icc (-1:ℝ) 1 := ⟨(by norm_num : (-1:ℝ)≤0).trans hB.1.le,hB.2.le⟩
  have hR := (lanfordWienerRealMap_old_lipschitz hP hBold (by norm_num : (1:ℝ)∈Icc (-1:ℝ) 1)).trans
    (mul_le_mul_of_nonneg_left hQ (by norm_num))
  refine ⟨ha,hB,?_⟩
  intro hzero
  change H (H a)=0 at hzero
  change |H (H a)-a|≤6*(2*a^2) at hR
  rw [hzero,zero_sub,abs_neg,←sq_abs] at hR
  have hLt : 12*|a| < 1 := by linarith only [hA']
  have hh := mul_lt_mul_of_pos_right hLt (abs_pos.mpr hA0)
  nlinarith only [hR,hh]

/-- The widened terminal tube meets both explicit numerical thresholds
in the reference tip argument. -/
theorem LanfordCertifiedPhaseGraph.inherited_reference_nonzero {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) (s : ℝ) (hs : s∈lanfordExtendedCrossing)
    (ha : lanfordRealCoeffMap (g.orbit 32 s) 1≠0) :
    let H := lanfordRealCoeffMap (g.orbit 32 s)
    H 1∈Ioo (-1:ℝ) 1 ∧ H (H 1)∈Ioo (0:ℝ) 1 ∧ H (H (H 1))≠0 := by
  let t := LanfordGrid.ExtendedCrossing.tube 12
  let q := g.orbit 32 s
  have hT : t.Contains q := (g.extended_crossing_chords hp hN 12 le_rfl).1 s hs
  have hP := Ball.guard_norm (t.input_sound hT)
    (show t.input.size≤2*LanfordGrid.unit by decide +kernel)
  have hA := Ball.head_interval (t.rawEndpointBall_sound hT)
  have hConst : (wienerConst (lanfordRealCoeffMap q 1)) 0=lanfordRealCoeffMap q 1 := by
    simp [wienerConst,wienerMonomial_apply]
  rw [hConst] at hA
  have hLo : -(LanfordGrid.unit:ℝ) < 250*(t.rawEndpointBall.headLower:ℝ) := by
    exact_mod_cast (show -LanfordGrid.unit < 250*t.rawEndpointBall.headLower by decide +kernel)
  have hHi : 250*(t.rawEndpointBall.headUpper:ℝ) < (LanfordGrid.unit:ℝ) := by
    exact_mod_cast (show 250*t.rawEndpointBall.headUpper < LanfordGrid.unit by decide +kernel)
  have hL : -((1:ℝ)/250) < (t.rawEndpointBall.headLower:ℝ)/(LanfordGrid.unit:ℝ) :=
    (lt_div_iff₀ unitR_pos).2 (by linarith only [hLo])
  have hH : (t.rawEndpointBall.headUpper:ℝ)/(LanfordGrid.unit:ℝ) < (1:ℝ)/250 :=
    (div_lt_iff₀ unitR_pos).2 (by linarith only [hHi])
  exact lanford_reference_tip_nonzero (by simpa only [Int.cast_ofNat] using hP)
    (abs_lt.mpr ⟨hL.trans_le hA.1,hA.2.trans_lt hH⟩) ha

#print axioms LanfordCertifiedPhaseGraph.inherited_reference_nonzero
#print axioms wienerEval_half_lipschitz
#print axioms lanfordWienerRealMap_old_lipschitz
#print axioms lanford_reference_tip_nonzero

end
end FeigenbaumTangency
