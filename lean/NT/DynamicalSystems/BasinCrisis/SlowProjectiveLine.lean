import NT.DynamicalSystems.BasinCrisis.AnalyticStripFixedPoint
import NT.DynamicalSystems.BasinCrisis.SlowProjectiveEstimates

namespace BasinCrisis

open Function
open scoped NNReal

noncomputable section

def stripNormalAt {s : ℝ} (N : NormalBlock (StripFunction s)) (z : fourierStrip s) :
    NormalBlock ℂ := ⟨N.lam z, N.b z, N.c z, N.a z⟩

def NearStripNormal (s : ℝ) (N : NormalBlock (StripFunction s)) (L : ℝ) : Prop :=
  ∀ z, NearNormalBlock (stripNormalAt N z) L

structure HolomorphicStripNormal {s : ℝ} (N : NormalBlock (StripFunction s)) : Prop where
  lam : StripHolomorphic N.lam
  b : StripHolomorphic N.b
  c : StripHolomorphic N.c
  a : StripHolomorphic N.a

def SlowGraphEquation {s : ℝ} (α : ℝ) (N : NormalBlock (StripFunction s)) (P : StripFunction s) : Prop :=
  ∀ z, P z = slowProjective (stripNormalAt N z) (P (stripTranslation s α z))

def StripPeriodic {s : ℝ} (f : StripFunction s) : Prop :=
  ∀ z, f (stripTranslation s 1 z) = f z

private abbrev SlopeBall (s : ℝ) := {P : StripFunction s // ‖P‖ ≤ (1/4 : ℝ)}

private theorem slopeBall_pointwise {s : ℝ} (P : SlopeBall s) (z : fourierStrip s) :
    ‖P.val z‖ ≤ 1/4 :=
  (P.val.norm_coe_le_norm z).trans P.property

private def stripSlowUpdate {s L : ℝ} (α : ℝ) (N : NormalBlock (StripFunction s))
    (hL : 3 ≤ L) (hN : NearStripNormal s N L) (P : SlopeBall s) : SlopeBall s := by
  let F : fourierStrip s → ℂ := fun z =>
    slowProjective (stripNormalAt N z) (P.val (stripTranslation s α z))
  have hF : Continuous F := by
    have hP := P.val.continuous.comp (stripTranslation s α).continuous
    apply ((N.a.continuous.mul hP).sub N.b.continuous).div
      (N.lam.continuous.sub (N.c.continuous.mul hP))
    intro z
    exact fast_quotient_ne_zero hL (hN z) (slopeBall_pointwise P _)
  have hb z : ‖F z‖ ≤ 1/4 :=
    (slow_projective_ball hL (hN z) (slopeBall_pointwise P _)).trans (by norm_num)
  let u := BoundedContinuousFunction.ofNormedAddCommGroup F hF (1/4) hb
  exact ⟨u, (BoundedContinuousFunction.norm_le (by norm_num)).2 hb⟩

private theorem stripSlowUpdate_apply {s L α : ℝ} (N : NormalBlock (StripFunction s))
    (hL : 3 ≤ L) (hN : NearStripNormal s N L) (P : SlopeBall s) (z : fourierStrip s) :
    (stripSlowUpdate α N hL hN P).val z =
      slowProjective (stripNormalAt N z) (P.val (stripTranslation s α z)) := rfl

private theorem stripSlowUpdate_contraction {s L α : ℝ} (N : NormalBlock (StripFunction s))
    (hL : 3 ≤ L) (hN : NearStripNormal s N L) :
    ContractingWith (1/2 : ℝ≥0) (stripSlowUpdate α N hL hN) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro P Q
  change dist (stripSlowUpdate α N hL hN P).val (stripSlowUpdate α N hL hN Q).val ≤
    (1/2 : ℝ) * dist P.val Q.val
  apply (BoundedContinuousFunction.dist_le (by positivity)).2
  intro z
  rw [stripSlowUpdate_apply, stripSlowUpdate_apply, dist_eq_norm, dist_eq_norm]
  exact (slow_projective_contract hL (hN z) (slopeBall_pointwise P _) (slopeBall_pointwise Q _)).trans
    (mul_le_mul_of_nonneg_left ((P.val - Q.val).norm_coe_le_norm (stripTranslation s α z))
      (by norm_num))

private theorem stripSlowUpdate_holomorphic {s L α : ℝ} (N : NormalBlock (StripFunction s))
    (hL : 3 ≤ L) (hN : NearStripNormal s N L) (hh : HolomorphicStripNormal N)
    (P : SlopeBall s) (hP : StripHolomorphic P.val) :
    StripHolomorphic (stripSlowUpdate α N hL hN P).val := by
  let Q := P.val.compContinuous (stripTranslation s α)
  have hQ : StripHolomorphic Q := stripHolomorphic_comp_shift hP
  let a := stripExtend N.a
  let b := stripExtend N.b
  let c := stripExtend N.c
  let lam := stripExtend N.lam
  let q := stripExtend Q
  have h₀ (z : ℂ) (hz : z ∈ fourierStrip s) : lam z - c z * q z ≠ 0 := by
    let w : fourierStrip s := ⟨z, hz⟩
    dsimp only [lam, c, q]
    rw [stripExtend_apply _ hz, stripExtend_apply _ hz, stripExtend_apply _ hz]
    exact fast_quotient_ne_zero hL (hN w) (slopeBall_pointwise P _)
  have hdiv : DifferentiableOn ℂ (fun z => (a z * q z - b z) / (lam z - c z * q z)) (fourierStrip s) :=
    ((hh.a.mul hQ).sub hh.b).div (hh.lam.sub (hh.c.mul hQ)) h₀
  apply hdiv.congr
  intro z hz
  dsimp only [a, b, c, lam, q]
  simp only [stripExtend_apply _ hz, stripSlowUpdate_apply, slowProjective, slowNumerator,
    fastQuotient, stripNormalAt, Q, BoundedContinuousFunction.compContinuous_apply]

/-- Existence and uniqueness of the bounded holomorphic slow line on
the original strip, for every real rotation and every near-diagonal
normal block with the allowed two off-diagonal entries. -/
theorem holomorphic_slow_graph {s L : ℝ} (α : ℝ) (N : NormalBlock (StripFunction s))
    (hL : 3 ≤ L) (hN : NearStripNormal s N L) (hh : HolomorphicStripNormal N) :
    ∃! P : StripFunction s, ‖P‖ ≤ 1/4 ∧ StripHolomorphic P ∧ SlowGraphEquation α N P := by
  let F := stripSlowUpdate α N hL hN
  have hf := stripSlowUpdate_contraction (α := α) N hL hN
  obtain ⟨P, hP, huniq⟩ := strip_ball_holomorphic_fixed_point (by norm_num) F hf
    (stripSlowUpdate_holomorphic N hL hN hh)
  have he (z : fourierStrip s) : (F P).val z = P.val z :=
    congrArg (fun u : SlopeBall s => u.val z) hP.1
  refine ⟨P.val, ⟨P.property, hP.2, fun z => (he z).symm⟩, ?_⟩
  intro Q hQ
  let R : SlopeBall s := ⟨Q, hQ.1⟩
  have heR : IsFixedPt F R := by
    apply Subtype.ext
    ext z
    exact (hQ.2.2 z).symm
  exact congrArg Subtype.val (huniq R ⟨heR, hQ.2.1⟩)

/-- The slow line is an exact invariant graph. Its scalar multiplier and
the fast quotient do not mix up the current and shifted slopes. -/
theorem slow_graph_triangularization {s α L : ℝ} {N : NormalBlock (StripFunction s)}
    (hL : 3 ≤ L) (hN : NearStripNormal s N L) {P : StripFunction s} (hP : ‖P‖ ≤ 1/4)
    (he : SlowGraphEquation α N P) (z : fourierStrip s) :
    let z' := stripTranslation s α z
    let n := N.a z + N.c z * P z
    N.lam z * P z + N.b z = P z' * n ∧
      ‖n - 1‖ ≤ 5/32 ∧ (5 / 2 : ℝ) ≤ ‖N.lam z - N.c z * P z'‖ := by
  dsimp only
  have hnow := slopeBall_pointwise ⟨P, hP⟩ z
  have hnext := slopeBall_pointwise ⟨P, hP⟩ (stripTranslation s α z)
  have hb := hN z
  have hn := fast_quotient_ne_zero hL hb hnext
  have hq := (div_eq_iff hn).mp (he z).symm
  change (N.a z * P (stripTranslation s α z) - N.b z) =
    P z * (N.lam z - N.c z * P (stripTranslation s α z)) at hq
  refine ⟨?_, ?_, fast_quotient_bound hL hb hnext⟩
  · linear_combination -hq
  · have hprod := mul_le_mul hb.c hnow (norm_nonneg _) (by norm_num)
    have htri := norm_add_le (N.a z - 1) (N.c z * P z)
    rw [norm_mul] at htri
    have hrew : N.a z + N.c z * P z - 1 = (N.a z - 1) + N.c z * P z := by ring
    rw [hrew]
    exact htri.trans ((add_le_add hb.a hprod).trans_eq (by norm_num))

/-- Changing the normal block while holding the angle fixed changes the
whole bounded slope by at most twice the largest entrywise error. -/
theorem slow_graph_block_stability {s α L D : ℝ} {N M : NormalBlock (StripFunction s)}
    (hL : 3 ≤ L) (hN : NearStripNormal s N L) (hM : NearStripNormal s M L)
    (hD : 0 ≤ D)
    (hLam : ‖N.lam - M.lam‖ ≤ D) (hb : ‖N.b - M.b‖ ≤ D)
    (hc : ‖N.c - M.c‖ ≤ D) (ha : ‖N.a - M.a‖ ≤ D)
    {P Q : StripFunction s} (hP : ‖P‖ ≤ 1/4) (hQ : ‖Q‖ ≤ 1/4)
    (heP : SlowGraphEquation α N P) (heQ : SlowGraphEquation α M Q) :
    ‖P - Q‖ ≤ 2 * D := by
  have hbnd : ‖P - Q‖ ≤ (1/2) * ‖P - Q‖ + D := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro z
    let w := stripTranslation s α z
    have h1 := slow_projective_contract hL (hN z) (slopeBall_pointwise ⟨P, hP⟩ w)
      (slopeBall_pointwise ⟨Q, hQ⟩ w)
    have hpoint (f g : StripFunction s) (h : ‖f - g‖ ≤ D) : ‖f z - g z‖ ≤ D :=
      ((f - g).norm_coe_le_norm z).trans h
    have h2 := slow_projective_block_variation hL (hN z) (hM z) hD
      (hpoint _ _ hLam) (hpoint _ _ hb) (hpoint _ _ hc) (hpoint _ _ ha) (slopeBall_pointwise ⟨Q, hQ⟩ w)
    rw [BoundedContinuousFunction.sub_apply, heP z, heQ z]
    have htri := norm_sub_le
      (slowProjective (stripNormalAt N z) (P w) - slowProjective (stripNormalAt N z) (Q w))
      (slowProjective (stripNormalAt M z) (Q w) - slowProjective (stripNormalAt N z) (Q w))
    rw [sub_sub_sub_cancel_right, norm_sub_rev (slowProjective (stripNormalAt M z) (Q w))] at htri
    exact htri.trans (add_le_add (h1.trans (mul_le_mul_of_nonneg_left
      ((P - Q).norm_coe_le_norm w) (by norm_num))) h2)
  linarith

theorem slow_graph_periodic {s α L : ℝ} {N : NormalBlock (StripFunction s)}
    (hL : 3 ≤ L) (hN : NearStripNormal s N L)
    (hpLam : StripPeriodic N.lam) (hpb : StripPeriodic N.b)
    (hpc : StripPeriodic N.c) (hpa : StripPeriodic N.a)
    {P : StripFunction s} (hP : ‖P‖ ≤ 1/4) (he : SlowGraphEquation α N P) :
    StripPeriodic P := by
  let Q := P.compContinuous (stripTranslation s 1)
  have hQ : ‖Q‖ ≤ 1/4 := by
    apply (BoundedContinuousFunction.norm_le (by norm_num)).2
    intro z
    exact slopeBall_pointwise ⟨P, hP⟩ _
  have heQ : SlowGraphEquation α N Q := by
    intro z
    have h := he (stripTranslation s 1 z)
    rw [stripTranslation_comm s α 1 z] at h
    have hblock : stripNormalAt N (stripTranslation s 1 z) = stripNormalAt N z := by
      unfold stripNormalAt
      rw [hpLam z, hpb z, hpc z, hpa z]
    rw [hblock] at h
    exact h
  have hb := slow_graph_block_stability hL hN hN (D := 0) le_rfl
    (by simp) (by simp) (by simp) (by simp) hP hQ he heQ
  have hEq : P = Q := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using hb) (norm_nonneg _)))
  intro z
  exact (congrArg (fun f : StripFunction s => f z) hEq).symm

#print axioms holomorphic_slow_graph
#print axioms slow_graph_triangularization
#print axioms slow_graph_block_stability
#print axioms slow_graph_periodic

end
end BasinCrisis
