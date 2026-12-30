import Witness.LanfordFiniteReturnTangent
import Witness.LanfordRealDeepNormalization
import Witness.LanfordRealSpectralNormal

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

theorem LanfordBranchSetup.fixed_equation_of_weighted_fixed {p : WienerCoeffs}
    {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q)
    (hp : dist p lanfordWeightedCenter≤(6:ℝ)/10000) (hFix : lanfordWeightedNewton p=p) :
    ∀ x∈Icc (-1:ℝ) 1, F (F (-a*x))= -a*F x := by
  intro x hx
  let H := lanfordUnweight p
  have hDom := lanfordUnweight_domain_of_weighted_dist hp
  have hFixed := lanfordWeightedNewton_fixed_implies_return_fixed hFix
  have hScale : lanfordWienerScale H=a := by
    rw [lanfordWienerScale,show H=lanfordUnweight p from rfl,lanfordUnweight_zero,B.scale_formula]
  have hReal (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : F y=lanfordWienerRealMap H y :=
    (B.agrees_near_old y hy).eq_of_nhds.trans (lanfordUnweight_real_old (abs_le.mpr hy)).symm
  have hS := B.real_tangent_inner_maps.1 hx
  have hF' := B.real_tangent_inner_maps.2 hx
  rw [B.branch.right_endpoint] at hS hF'
  change -a*x ∈ Icc (-1:ℝ) 1 at hS
  change F (-a*x) ∈ Icc (-1:ℝ) 1 at hF'
  have hh := lanfordWienerReturn_fixed_equation hDom hFixed (abs_le.mpr hx)
  dsimp only at hh
  rw [hScale] at hh
  rw [hReal _ hF',hReal _ hS,hReal _ hx]
  exact hh

theorem LanfordBranchSetup.normalized_return_fixed_of_equation {u : ℝ} {ν : ℕ→ℝ}
    {F ψ W U : ℝ→ℝ} {a q : ℝ} (B : LanfordBranchSetup u ν F a ψ W U q)
    (hFixed : ∀ x∈Icc (-1:ℝ) 1, F (F (-a*x))= -a*F x) :
    EqOn (normalizedRealReturn F) F (Icc (-1) 1) := by
  intro x hx
  unfold normalizedRealReturn
  rw [B.branch.right_endpoint,hFixed x hx]
  exact mul_div_cancel_left₀ _ (neg_ne_zero.mpr B.branch.scale_pos.ne')

def LanfordBranchSetup.postcompositionBumpDirection {u : ℝ} {ν : ℕ→ℝ}
    {F ψ W U : ℝ→ℝ} {a q : ℝ} (B : LanfordBranchSetup u ν F a ψ W U q)
    {k : ℝ→ℝ} (hk : ContDiff ℝ shapeSmoothOrder k) (hTip : k 1=0) : oldSmoothEvenDirections :=
  ⟨k ∘ F,hk.comp B.branch.smoothF,fun x => congrArg k (B.chart.evenF x),
    by change k (F 0)=0; rw [B.branch.critical_value,hTip]⟩

theorem LanfordBranchSetup.realJetLinearReturn_iterate_dense_eq {u : ℝ} {ν : ℕ→ℝ}
    {F ψ W U : ℝ→ℝ} {a q : ℝ} (B : LanfordBranchSetup u ν F a ψ W U q) (m n : ℕ)
    (w : oldSmoothEvenDirections) :
    ((B.realJetLinearReturn m)^[n]) (oldRealJetDense m w) =
      oldRealJetDense m (((normalizedRealTangentOnDirections B.branch.smoothF B.chart.evenF
        B.branch.critical_value B.real_scale_ne_zero)^[n]) w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,B.realJetLinearReturn_dense]

theorem LanfordBranchSetup.tangentDirection_iterate_apply {u : ℝ} {ν : ℕ→ℝ}
    {F ψ W U : ℝ→ℝ} {a q : ℝ} (B : LanfordBranchSetup u ν F a ψ W U q)
    (n : ℕ) (w : oldSmoothEvenDirections) :
    (((normalizedRealTangentOnDirections B.branch.smoothF B.chart.evenF
        B.branch.critical_value B.real_scale_ne_zero)^[n]) w).val =
      ((normalizedRealReturnTangent F)^[n]) w.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change normalizedRealReturnTangent F
      ((((normalizedRealTangentOnDirections B.branch.smoothF B.chart.evenF
        B.branch.critical_value B.real_scale_ne_zero)^[n]) w).val) = _
    rw [ih]

/-- A postcomposition bump vanishing near the Cantor set has
zero projection on the expanding left functional. This uses an
exact finite return, so no smooth nonlinear level is a premise. -/
theorem LanfordBranchSetup.left_normal_vanishes_on_cantor_bumps {u : ℝ} {ν : ℕ→ℝ}
    {F ψ W U : ℝ→ℝ} {a q : ℝ} (B : LanfordBranchSetup u ν F a ψ W U q)
    (hFixed : ∀ x∈Icc (-1:ℝ) 1, F (F (-a*x))= -a*F x)
    (hOne : (1:ℝ)∈realFeigenbaumCantor F a)
    (L : CompletedOldRealJets 4→L[ℝ] ℝ) {lam : ℝ} (hLam : lam≠0)
    (hLeft : ∀ z, L (B.realJetLinearReturn 4 z)=lam*L z)
    {k : ℝ→ℝ} {O : Set ℝ} (hk : ContDiff ℝ shapeSmoothOrder k) (hO : IsOpen O)
    (hK : realFeigenbaumCantor F a ⊆ O) (hkO : EqOn k 0 O) :
    L (oldRealJetDense 4 (B.postcompositionBumpDirection hk (hkO (hK hOne))))=0 := by
  have hFa : a<F a := by linarith only [B.scale_interval.2,B.anchor]
  have hFixOld (x : ℝ) (hx : x∈Icc (-a) 1) : F (F (-a*x))= -a*F x :=
    hFixed x ⟨by linarith only [hx.1,B.branch.scale_lt_one],hx.2⟩
  have hDeep := B.branch.bump_normalized_returns_eq B.chart hFa hFixOld hO hK hOne hkO
  obtain ⟨N,hN⟩ := eventually_atTop.mp hDeep
  let w := B.postcompositionBumpDirection hk (hkO (hK hOne))
  let G : ℝ×ℝ → ℝ := fun z => F z.2+z.1*k (F z.2)
  have hGD : Differentiable ℝ G :=
    (B.branch.smoothF.differentiable (by simp [shapeSmoothOrder])).comp differentiable_snd |>.add
      (differentiable_fst.mul ((hk.comp B.branch.smoothF).differentiable
        (by simp [shapeSmoothOrder]) |>.comp differentiable_snd))
  have hG₀ : EqOn (fun y => G (0,y)) F (Icc (-1:ℝ) 1) := fun x _ => by simp [G]
  have hG' (x : ℝ) : HasDerivAt (fun t => G (t,x)) (w.val x) 0 := by
    simpa only [G,w,postcompositionBumpDirection,id_eq,one_mul,Function.comp_apply] using
      ((hasDerivAt_id (0:ℝ)).mul_const (k (F x))).const_add (F x)
  have hZero : EqOn (((normalizedRealReturnTangent F)^[N]) w.val) 0 (Icc (-1:ℝ) 1) := by
    intro x hx
    have hD := normalizedRealReturn_iterate_hasDerivAt B.branch.smoothF B.real_scale_ne_zero
      (B.normalized_return_fixed_of_equation hFixed) B.real_tangent_inner_maps.1
      B.real_tangent_inner_maps.2 hG₀ (fun y _ => hGD.differentiableAt) (fun y _ => hG' y) N hx
    have hC : HasDerivAt (fun t => ((normalizedRealReturn^[N]) (fun y => G (t,y))) x) 0 0 := by
      have he : (fun t => ((normalizedRealReturn^[N]) (fun y => G (t,y))) x) = fun _ => F x :=
        funext fun t => hN N le_rfl t hx
      rw [he]
      exact hasDerivAt_const 0 (F x)
    exact hD.unique hC
  let z := oldRealJetDense 4 w
  have hz : ((B.realJetLinearReturn 4)^[N]) z=0 := by
    rw [B.realJetLinearReturn_iterate_dense_eq]
    apply (oldRealJetDense_eq_of_eqOn 4 _ 0 ?_).trans (map_zero (oldRealJetDense 4))
    rw [B.tangentDirection_iterate_apply]
    exact hZero
  have heig (n : ℕ) : L (((B.realJetLinearReturn 4)^[n]) z)=lam^n*L z := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',hLeft,ih,pow_succ',mul_assoc]
  have h := heig N
  rw [hz,map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hLam)

/-- The certified Lanford fixed point has a bounded, nonzero
spectral normal agreeing with the analytic one on its coefficient directions,
and satisfying the Cantor-neighborhood bump test. -/
theorem exists_lanford_spectral_normal_with_cantor_bump_test :
    ∃ p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, ∃ B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q,
        ∃ (lam : ℝ) (L : CompletedOldRealJets 4→L[ℝ] ℝ) (ell : WienerCoeffs→L[ℝ] ℝ)
          (e : WienerCoeffs) (hOne : (1:ℝ)∈realFeigenbaumCantor F a),
          (7:ℝ)/2≤lam ∧ L (oldCoeffJetLinear e)=1 ∧
          (∀ v, L (oldCoeffJetLinear v)=ell v) ∧
          (∀ z, L (B.realJetLinearReturn 4 z)=lam*L z) ∧
          ∀ (k : ℝ→ℝ) (O : Set ℝ) (hk : ContDiff ℝ shapeSmoothOrder k)
            (_ : IsOpen O) (hK : realFeigenbaumCantor F a ⊆ O) (hkO : EqOn k 0 O),
            L (oldRealJetDense 4 (B.postcompositionBumpDirection hk (hkO (hK hOne))))=0 := by
  obtain ⟨p,hp,hFix,F,a,ψ,W,U,q,B,lam,ell,e,L,hLam,_,_,_,hLv,hAgree,hLeft,_,_,_⟩ :=
    exists_lanford_real_simple_expanding_normal
  have hFixed := B.fixed_equation_of_weighted_fixed (Metric.mem_ball.mp hp).le hFix
  have hFa : a<F a := by linarith only [B.scale_interval.2,B.anchor]
  have hOld (x : ℝ) (hx : x∈Icc (-a) 1) : F (F (-a*x)) = -a*F x :=
    hFixed x ⟨by linarith only [hx.1,B.branch.scale_lt_one],hx.2⟩
  obtain ⟨κ,hκ,hκ₁,hV⟩ := B.branch.exists_coding_contraction_of_slope B.chart hFa hOld B.coding_slope
  obtain ⟨D⟩ := B.branch.cantorOrbitData_of_fixed_equation B.chart hFa hOld hκ hκ₁ hV
  exact ⟨p,hp,hFix,F,a,ψ,W,U,q,B,lam,L,ell,e,D.one_mem,hLam,hLv,hAgree,hLeft,
    fun _ _ hk hO hK hkO => B.left_normal_vanishes_on_cantor_bumps hFixed D.one_mem L
      (by linarith only [hLam]) hLeft hk hO hK hkO⟩

#print axioms LanfordBranchSetup.fixed_equation_of_weighted_fixed
#print axioms LanfordBranchSetup.realJetLinearReturn_iterate_dense_eq
#print axioms LanfordBranchSetup.left_normal_vanishes_on_cantor_bumps
#print axioms exists_lanford_spectral_normal_with_cantor_bump_test
end
end FeigenbaumTangency
