import NT.DynamicalSystems.BasinCrisis.QuarterSaddleContinuation

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology NNReal BasinCrisis

noncomputable section

/-- A contracting invariant center graph and a transverse
expanding eigenline, in actual lift coordinates. -/
def LiftedSaddleSplit (D : LiftOperator) : Prop :=
  ∃ (s : CenterVector→L[ℝ] ℝ) (C : CenterVector→L[ℝ] CenterVector),
    ‖C‖<1 ∧ (∀ v, D (s v,v)=(s (C v),C v)) ∧
    ∃ (u : LiftState) (a : ℝ), 1<a ∧ u.1-s u.2=1 ∧ D u=a • u

set_option maxHeartbeats 1100000 in
theorem lifted_saddle_split_of_blocks (D : LiftOperator)
    {B ρ : ℝ} (hB : 0≤B) (hρ : 0≤ρ) (hρB : ρ≤B)
    (ha : 8*(B+1)≤derivativeBlockA D)
    (hb : ‖derivativeBlockB D‖≤ρ) (hc : ‖derivativeBlockC D‖≤B)
    (hd : ‖derivativeBlockD D‖≤B)
    (hSmall : ‖derivativeBlockD D‖+2*ρ*B<1) :
    LiftedSaddleSplit D := by
  let a := derivativeBlockA D
  let b := derivativeBlockB D
  let c := derivativeBlockC D
  let d := derivativeBlockD D
  obtain ⟨S,hS,hSρ,hGraph⟩ := exists_dominated_center_graph (fun _ : Unit => ())
    continuous_const (fun _ => a) (fun _ => b) (fun _ => c) (fun _ => d)
    continuous_const continuous_const continuous_const continuous_const hB hρ hρB
    (fun _ => ha) (fun _ => hb) (fun _ => hc) (fun _ => hd)
  let s := S ()
  let C := centerForwardBlock c d s
  have hs : ‖s‖≤1 := (S.norm_coe_le_norm ()).trans hS
  have hsr : ‖s‖≤2*ρ := (S.norm_coe_le_norm ()).trans hSρ
  have hNorm : ‖C‖<1 := by
    have he := centerForwardBlock_norm_sub c d s
    have hh := norm_le_norm_sub_add C d
    have hbd : ‖s‖*‖c‖≤2*ρ*B := mul_le_mul hsr hc (norm_nonneg _) (by positivity)
    change ‖d‖+2*ρ*B<1 at hSmall
    change ‖C-d‖≤‖s‖*‖c‖ at he
    linarith only [hSmall,he,hh,hbd]
  have hAct (v : CenterVector) : D (s v,v)=(s (C v),C v) :=
    center_graph_action D a b c d (derivative_block_decompose D) s s (hGraph ()) v
  let lam := a-s c
  have hlam : 1 < lam := by
    have hh := (s.le_opNorm c).trans
      ((mul_le_mul_of_nonneg_right hs (norm_nonneg c)).trans (by simpa only [one_mul] using hc))
    have hh' := (le_abs_self (s c)).trans (by simpa only [Real.norm_eq_abs] using hh)
    dsimp [lam]
    linarith only [hh',ha,hB]
  have hlam₀ : 0 < lam := zero_lt_one.trans hlam
  let T (v : CenterVector) := lam⁻¹ • (c+C v)
  let K : ℝ≥0 := ⟨lam⁻¹ * ‖C‖,mul_nonneg (inv_nonneg.mpr hlam₀.le) (norm_nonneg _)⟩
  have hK : K<1 := by
    change lam⁻¹*‖C‖<1
    rw [←div_eq_inv_mul]
    exact (div_lt_one hlam₀).mpr (hNorm.trans hlam)
  have hTC : ContractingWith K T := by
    refine ⟨hK,LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    simp only [dist_eq_norm]
    have hEq : T v-T w=lam⁻¹ • C (v-w) := by
      dsimp only [T]
      rw [←smul_sub,show (c+C v)-(c+C w)=C v-C w by abel,←C.map_sub]
    rw [hEq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hlam₀.le)]
    exact (mul_le_mul_of_nonneg_left (C.le_opNorm _) (inv_nonneg.mpr hlam₀.le)).trans_eq (by dsimp [K]; ring)
  obtain ⟨v,hv,_⟩ := hTC.exists_fixedPoint 0 (edist_ne_top _ _)
  have hV : lam • v=c+C v := by
    change lam⁻¹ • (c+C v)=v at hv
    calc
      lam • v=lam • (lam⁻¹ • (c+C v)) := congrArg (fun w : CenterVector => lam • w) hv.symm
      _ = _ := by rw [smul_smul,mul_inv_cancel₀ hlam₀.ne',one_smul]
  have hS' : lam*s v=s c+s (C v) := by
    have h := congrArg (fun x => s x) hV
    simpa only [map_add,map_smul,smul_eq_mul] using h
  refine ⟨s,C,hNorm,hAct,(1+s v,v),lam,hlam,?_,?_⟩
  · exact add_sub_cancel_right _ _
  · have h : D (1+s v,v)=D (1,0)+D (s v,v) := by rw [←D.map_add]; simp
    rw [h,hAct]
    have hE : D (1,0)=(a,c) := rfl
    rw [hE]
    apply Prod.ext
    · change a+s (C v)=lam*(1+s v)
      rw [mul_add,mul_one,hS']
      dsimp [lam]
      ring
    · exact hV.symm

theorem derivativeBlockB_norm_sub_le (D E : LiftOperator) :
    ‖derivativeBlockB D-derivativeBlockB E‖≤‖D-E‖ := by
  refine (derivativeBlockB D-derivativeBlockB E).opNorm_le_bound (norm_nonneg _) fun v => ?_
  have h := (D-E).le_opNorm (0,v)
  rw [show ‖((0:ℝ),v)‖=‖v‖ by rw [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]] at h
  exact (norm_fst_le ((D-E) (0,v))).trans h

namespace QuarterSaddleData

variable {k : ℕ} {δ ν ε η μ : ℝ} (D : QuarterSaddleData k δ ν ε η μ)

theorem blockB_zero :
    derivativeBlockB (fderiv ℝ (referenceRealLift k δ ν ε η μ) D.p)=0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [derivativeBlockB_apply,D.center_derivative]
  rfl

theorem blockD_stable :
    ‖derivativeBlockD (fderiv ℝ (referenceRealLift k δ ν ε η μ) D.p)‖≤
      max D.angleFactor D.heightFactor := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((le_of_lt D.angle_stable.1).trans (le_max_left _ _))
  intro v
  rw [derivativeBlockD_apply]
  exact (norm_snd_le _).trans (D.center_contracts v)

end QuarterSaddleData

set_option maxHeartbeats 1800000 in
/-- For sufficiently large degree the continued interior
fixed point is a saddle for the actual lift derivative. A
nearby invariant plane contracts and its transverse
eigenline expands. -/
theorem continued_quarter_saddle {δ ν ε η μ ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0<δ) (hδ' : δ≤1/8) (hν : 0<ν) (hν' : ν<δ/(4*π))
    (hεB : ε*B₀<1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀)
    (hμ : μ≤0) (hμρ : |μ|≤ρ) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ r : ℝ, 0<r ∧
      ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L →
      Semiconj liftProjection L F →
      UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
      ∃ q : LiftState, q.2.2∈Ioo 0 highTop ∧ L q=q+deckTranslation (k:ℤ) 0 ∧
        F (liftProjection q)=liftProjection q ∧ LiftedSaddleSplit (fderiv ℝ L q) := by
  obtain ⟨k₀,B,hB,hBlock⟩ := uniform_reference_coupled_blocks δ ν ε η 0 0 highTop
  refine ⟨max k₀ 1,fun k hk => ?_⟩
  have hk' : 0<k := zero_lt_one.trans_le ((le_max_right _ _).trans hk)
  obtain ⟨D,hPersist⟩ := nearby_quarter_fixed_point P hδ hδ' hν hν' hεB hB₀ hμ hμρ hk'
  let R := referenceRealLift k δ ν ε η μ
  let d₀ := max D.angleFactor D.heightFactor
  have hd₀ : d₀<1 := max_lt D.angle_stable.2 D.height_stable.2
  have hB₀' : 0≤B := zero_le_one.trans hB
  let τ := min 1 ((1-d₀)/(2*(1+2*B)))
  have hDen : 0<2*(1+2*B) := by positivity
  have hτ : 0<τ := lt_min zero_lt_one (div_pos (sub_pos.mpr hd₀) hDen)
  have hτB : τ≤B := (min_le_left _ _).trans hB
  have hMargin : (d₀+τ)+2*τ*B<1 := by
    have hh : τ≤(1-d₀)/(2*(1+2*B)) := min_le_right _ _
    have hh' := (le_div_iff₀ hDen).mp hh
    linarith only [hh',hd₀]
  obtain ⟨a,ha,hClose⟩ := Metric.continuousAt_iff.1
    ((referenceRealLift_contDiff k δ ν ε η μ).continuous_fderiv (by norm_num)).continuousAt
    (τ/2) (half_pos hτ)
  obtain ⟨s,r₁,hs,hsa,hr₁,hF⟩ := hPersist a ha
  let r := min r₁ (min 1 (τ/2))
  have hr : 0<r := lt_min hr₁ (lt_min zero_lt_one (half_pos hτ))
  have hr₁' : r≤r₁ := min_le_left _ _
  have hrOne : r≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrτ : r≤τ/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,hr,fun L F hL hSemi hNear => ?_⟩
  have hJet : UniformLiftJetNear L R 0 highTop r₁ :=
    ⟨fun p hp => (hNear.map_error p hp).trans hr₁',
     fun p hp => (hNear.first_error p hp).trans hr₁',
     fun p hp => (hNear.second_error p hp).trans hr₁'⟩
  obtain ⟨q,hq,hBand,hFix,hProj,_⟩ := hF L F hL hSemi hJet
  let E := fderiv ℝ L q
  let T := fderiv ℝ R D.p
  have hInterior : q.2.2∈Icc 0 highTop := Ioo_subset_Icc_self hBand
  have hDist : ‖E-T‖≤τ := by
    have h' := hClose ((Metric.mem_closedBall.mp hq).trans_lt hsa)
    change dist (fderiv ℝ R q) T<τ/2 at h'
    rw [dist_eq_norm] at h'
    have hL' : ‖E-fderiv ℝ R q‖≤τ/2 := (hNear.first_error q hInterior).trans hrτ
    rw [show E-T=(E-fderiv ℝ R q)+(fderiv ℝ R q-T) by abel]
    exact (norm_add_le _ _).trans (by linarith only [hL',h'])
  obtain ⟨_,H,hFixedBand⟩ := hBlock k ((le_max_left _ _).trans hk)
  have hCommon := hFixedBand L hr.le hrOne
    (fun p hp => by rw [←reference_lift_height_first_eq k δ ν ε η μ 0]; exact hNear.first_error p hp)
    (fun p hp => by rw [←reference_lift_height_second_eq k δ ν ε η μ 0]; exact hNear.second_error p hp)
  obtain ⟨hEa,_,hEc,hEd⟩ := hCommon.2.2 q hInterior
  have hB' : ‖derivativeBlockB E‖≤τ := by
    have hh := (derivativeBlockB_norm_sub_le E T).trans hDist
    rw [D.blockB_zero,sub_zero] at hh
    exact hh
  have hD' : ‖derivativeBlockD E‖≤d₀+τ := by
    have hh := (derivativeBlockD_norm_sub_le E T).trans hDist
    have ht : ‖derivativeBlockD T‖≤d₀ := D.blockD_stable
    exact (norm_le_norm_sub_add (derivativeBlockD E) (derivativeBlockD T)).trans
      (by linarith only [hh,ht])
  have hSmall : ‖derivativeBlockD E‖+2*τ*B<1 :=
    (add_le_add hD' le_rfl).trans_lt hMargin
  exact ⟨q,hBand,hFix,hProj,lifted_saddle_split_of_blocks E hB₀' hτ.le hτB hEa hB' hEc hEd hSmall⟩

#print axioms lifted_saddle_split_of_blocks
#print axioms derivativeBlockB_norm_sub_le
#print axioms QuarterSaddleData.blockB_zero
#print axioms QuarterSaddleData.blockD_stable
#print axioms continued_quarter_saddle

end
end BasinCrisis
