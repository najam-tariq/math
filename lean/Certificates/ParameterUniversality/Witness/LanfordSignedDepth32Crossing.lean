import Witness.LanfordDepth32PhaseBracket

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- Backward iteration preserves the negative side, stays in the chart,
and converges to its origin. -/
theorem LanfordCertifiedPhaseGraph.negative_predecessors {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) {x : ℝ}
    (hx : |x| ≤ lanfordPhaseRadius) (hx0 : x < 0) :
    (∀ m : ℕ, |(g.b^[m]) x| ≤ lanfordPhaseRadius ∧ (g.b^[m]) x < 0) ∧
    Tendsto (fun m : ℕ => |(g.b^[m]) x|) atTop (𝓝 0) := by
  let q := (g.lam-1/100)⁻¹
  have hRate := g.lam_lower
  have hbase : 1 < g.lam-1/100 := by linarith only [hRate]
  have hq0 : 0 ≤ q := inv_nonneg.mpr (zero_lt_one.trans hbase).le
  have hq1 : q < 1 := (inv_lt_one₀ (zero_lt_one.trans hbase)).2 hbase
  have hBound (m : ℕ) : |(g.b^[m]) x| ≤ q^m*|x| ∧ (g.b^[m]) x < 0 := by
    induction m with
    | zero => exact ⟨by simp,hx0⟩
    | succ m ih =>
      have hy := ih.1.trans ((mul_le_of_le_one_left (abs_nonneg x)
        (pow_le_one₀ hq0 hq1.le)).trans hx)
      rw [Function.iterate_succ_apply']
      refine ⟨((g.inverse_size _ hy).trans (mul_le_mul_of_nonneg_left ih.1 hq0)).trans_eq
        (by rw [pow_succ]; ring),?_⟩
      rcases mul_pos_iff.mp (g.inverse_sign _ hy ih.2.ne) with ⟨h,_⟩ | ⟨_,h⟩
      · exact (not_lt_of_ge ih.2.le h).elim
      · exact h
  refine ⟨fun m => ⟨(hBound m).1.trans ((mul_le_of_le_one_left (abs_nonneg x)
    (pow_le_one₀ hq0 hq1.le)).trans hx),(hBound m).2⟩,?_⟩
  have hLim : Tendsto (fun m : ℕ => q^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hq0])
  have hUpper : Tendsto (fun m : ℕ => q^m*|x|) atTop (𝓝 0) := by
    simpa only [zero_mul] using hLim.mul_const |x|
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun _ => abs_nonneg _) (fun m => (hBound m).1)

/-- Fixed return suffixes ending at a bracket point may follow
any finite chain of quantitative inverse predecessors. -/
theorem LanfordCertifiedPhaseGraph.transport_depth32_suffix {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) {s : ℝ}
    (hs : s ∈ Icc lanfordDepth32Low lanfordDepth32High) {x : ℝ}
    (hx : x=g.seedCoord s) (hIn : ∀ m : ℕ, |(g.b^[m]) x| ≤ lanfordPhaseRadius)
    (m : ℕ) {Fs : ℕ → ℝ → ℝ}
    (hF : OldMovingLimit Fs (lanfordRealCoeffMap (g.Γ ((g.b^[m]) x)))) :
    OldMovingLimit (fun n => (normalizedRealReturn^[32+m]) (Fs n))
      (lanfordRealCoeffMap (g.orbit 32 s)) := by
  have hStep (k : ℕ) :
      EqOn (normalizedRealReturn (lanfordRealCoeffMap (g.Γ ((g.b^[k+1]) x))))
        (lanfordRealCoeffMap (g.Γ ((g.b^[k]) x))) (Icc (-1:ℝ) 1) := by
    have hInv : lanfordWeightedReturn (g.Γ ((g.b^[k+1]) x))=g.Γ ((g.b^[k]) x) := by
      rw [Function.iterate_succ_apply']
      exact g.inverse_return _ (hIn k)
    intro y hy
    have hR := lanfordWeightedReturn_real_intertwines_forward
      (lanfordUnweight_domain_of_weighted_dist (g.domain _ (hIn (k+1)))).forwardDomain (abs_le.mpr hy)
    rw [hInv] at hR
    exact hR.symm
  have hBack (k : ℕ) :
      ∀ {Hs : ℕ → ℝ → ℝ}, OldMovingLimit Hs (lanfordRealCoeffMap (g.Γ ((g.b^[k]) x))) →
      OldMovingLimit (fun n => (normalizedRealReturn^[k]) (Hs n)) (lanfordRealCoeffMap (g.seed s)) := by
    induction k with
    | zero =>
      intro Hs h
      simpa only [iterate_zero_apply, hx, LanfordCertifiedPhaseGraph.seed] using h
    | succ k ih =>
      intro Hs h
      have hW := lanford_strict_real_window_of_ball (g.domain _ (hIn (k+1)))
      have h' := ih ((h.normalizedRealReturn hW).congr_right (hStep k))
      simpa only [Function.iterate_succ_apply] using h'
  obtain ⟨_,_,_,_,_,_,hBracket⟩ := lanford_phase_certified_depth32_bracket hp hNewton g
  have hFor (k : ℕ) (hk : k≤32) :
      OldMovingLimit (fun n => (normalizedRealReturn^[k]) ((normalizedRealReturn^[m]) (Fs n)))
        (lanfordRealCoeffMap (g.orbit k s)) := by
    induction k with
    | zero => simpa only [iterate_zero_apply, LanfordCertifiedPhaseGraph.orbit] using hBack m hF
    | succ k ih =>
      have hk' := Nat.lt_of_succ_le hk
      have hh := ((ih hk'.le).normalizedRealReturn (hBracket s hs k hk').1).congr_right
        (hBracket s hs k hk').2
      simpa only [Function.iterate_succ_apply'] using hh
  simpa only [Function.iterate_add_apply] using hFor 32 le_rfl

/-- Match the signed family at a sufficiently deep inverse predecessor,
then transport through the inverse chain and the depth-32 suffix. -/
theorem LanfordCertifiedPhaseGraph.realize_depth32_limit {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) {G : ℝ → ℝ → ℝ} {c η : ℝ}
    (hc : c < 0) (hη : 0 < η)
    (hLocal : ∀ x : ℝ, |x| ≤ η → 0 < c*x →
      ∃ τ > 0, g.κ x=c*τ^2 ∧ ∀ σ : ℝ, |σ|=τ → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        ∀ y ∈ Icc (-1:ℝ) 1,
          |finiteNormalizedTimeReturn G n (σ*((Real.sqrt g.lam)⁻¹)^n) y -
            lanfordRealCoeffMap (g.Γ x) y| ≤ ε) :
    ∀ s ∈ Icc lanfordDepth32Low lanfordDepth32High, ∃ A > 0, g.κ (g.seedCoord s)=c*A^2 ∧
      ∀ σ : ℝ, |σ|=A →
        OldMovingLimit (fun n => finiteNormalizedTimeReturn G (n+32) (σ*((Real.sqrt g.lam)⁻¹)^n))
          (lanfordRealCoeffMap (g.orbit 32 s)) := by
  intro s hs
  let x := g.seedCoord s
  have hBracket := (lanford_phase_certified_depth32_bracket hp hNewton g).1 s hs
  obtain ⟨hBack,hBackLim⟩ := g.negative_predecessors hBracket.1 hBracket.2.1
  obtain ⟨m,hm⟩ := (hBackLim.eventually (gt_mem_nhds hη)).exists
  let y := (g.b^[m]) x
  obtain ⟨τ,hτ,hMatch,hUniform⟩ := hLocal y hm.le (mul_pos_of_neg_of_neg hc (hBack m).2)
  have hRate := g.lam_lower
  have hlam : 0 < g.lam := by linarith only [hRate]
  let r := Real.sqrt g.lam
  have hr : 0 < r := Real.sqrt_pos.2 hlam
  have hr2 : r^2=g.lam := Real.sq_sqrt hlam.le
  let A := τ*r^m
  have hA : 0 < A := mul_pos hτ (pow_pos hr _)
  have hPhase (k : ℕ) : g.κ ((g.b^[k]) x)=(g.lam⁻¹)^k*g.κ x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',g.phase_scale _ (hBack k).1,ih,pow_succ]
      ring
  have hEq : g.κ x=c*A^2 := by
    calc
      g.κ x = g.κ y * g.lam^m := by
        change g.κ x=g.κ ((g.b^[m]) x)*g.lam^m
        rw [hPhase,inv_pow]
        field_simp
      _ = c*A^2 := by
        rw [hMatch]
        dsimp only [A]
        rw [mul_pow,←hr2,←pow_mul,←pow_mul,Nat.mul_comm 2 m]
        ring
  refine ⟨A,hA,hEq,fun σ hσ => ?_⟩
  let σ' := σ*(r⁻¹)^m
  have hσ' : |σ'|=τ := by
    dsimp only [σ']
    rw [abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _),hσ,inv_pow]
    dsimp only [A]
    field_simp
  let Fs := fun n => finiteNormalizedTimeReturn G n (σ'*(r⁻¹)^n)
  have hF : OldMovingLimit Fs (lanfordRealCoeffMap (g.Γ y)) :=
    oldMovingLimit_of_uniform (fun _ hz => (lanfordRealCoeffMap_analyticAt _ (abs_le.mpr hz)).continuousAt)
      (hUniform σ' hσ')
  have hF32 := g.transport_depth32_suffix hp hNewton hs rfl (fun k => (hBack k).1) m hF
  intro z hz hz0 zs hzs hzI
  apply (tendsto_add_atTop_iff_nat m).1
  have hzA := (hzs.comp (tendsto_add_atTop_nat m))
  have hzIA := (tendsto_add_atTop_nat m).eventually hzI
  have hT := hF32 z hz hz0 (fun n => zs (n+m)) hzA hzIA
  have hId (n : ℕ) :
      (normalizedRealReturn^[32+m]) (Fs n) =
        finiteNormalizedTimeReturn G (n+m+32) (σ*(r⁻¹)^(n+m)) := by
    have htime : σ'*(r⁻¹)^n=σ*(r⁻¹)^(n+m) := by
      dsimp only [σ']
      rw [pow_add]
      ring
    unfold Fs finiteNormalizedTimeReturn
    rw [htime,←Function.iterate_add_apply,show 32+m+n=n+m+32 by omega]
  simpa only [hId] using hT

#print axioms LanfordCertifiedPhaseGraph.negative_predecessors
#print axioms LanfordCertifiedPhaseGraph.transport_depth32_suffix
#print axioms LanfordCertifiedPhaseGraph.realize_depth32_limit

end
end FeigenbaumTangency
