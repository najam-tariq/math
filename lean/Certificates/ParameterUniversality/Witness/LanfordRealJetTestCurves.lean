import Witness.LanfordSmoothConjugateJets
import Witness.LanfordQuadraticGlobal

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- Convergence of the old-interval jets of actual normalized
returns. A smooth representative lets a return be stated
only on the physical interval without an arbitrary extension. -/
def RealOldJetStable (m : ℕ) (F G : ℝ→ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop,
    ∃ H : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder H ∧
      EqOn ((normalizedRealReturn^[n]) G) H (Icc (-1:ℝ) 1) ∧
      FiniteJetBound m (fun x => H x-F x) (Icc (-1:ℝ) 1) ε

private theorem smooth_real_return_iterates {G : ℝ→ℝ}
    (hG : ContDiff ℝ shapeSmoothOrder G) (n : ℕ) :
    ContDiff ℝ shapeSmoothOrder ((normalizedRealReturn^[n]) G) := by
  induction n with
  | zero => exact hG
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.comp (ih.comp (contDiff_const.mul contDiff_id))).div_const _

private theorem real_old_scaling_maps {G : ℝ→ℝ}
    (hG : MapsTo G (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1)) :
    MapsTo (fun x => G 1*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) := by
  intro x hx
  apply abs_le.mp
  rw [abs_mul]
  have h1 : (1:ℝ)∈Icc (-1:ℝ) 1 := by norm_num
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans (abs_le.mpr (hG h1))

theorem realOldJetStable_of_eventually_eq {F G : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F)
    (hEq : ∀ᶠ n in atTop, EqOn ((normalizedRealReturn^[n]) G) F (Icc (-1) 1)) (m : ℕ) :
    RealOldJetStable m F G := by
  intro ε hε
  filter_upwards [hEq] with n hn
  refine ⟨F,hF,hn,?_⟩
  intro j hj x hx
  simpa only [sub_self,iteratedDeriv_const,ite_self,abs_zero] using hε.le

theorem realOldJetStable_of_finite_exact_return {F G : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F)
    (hMap : MapsTo F (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1) 1))
    {N : ℕ} (hN : EqOn ((normalizedRealReturn^[N]) G) F (Icc (-1) 1)) (m : ℕ) :
    RealOldJetStable m F G := by
  apply realOldJetStable_of_eventually_eq hF _ m
  rw [eventually_atTop]
  refine ⟨N,fun n hn => ?_⟩
  have hTail (k : ℕ) : EqOn ((normalizedRealReturn^[N+k]) G) F (Icc (-1) 1) := by
    induction k with
    | zero => simpa only [Nat.add_zero] using hN
    | succ k ih =>
      rw [←Nat.add_assoc,Function.iterate_succ_apply']
      exact (normalizedRealReturn_eqOn_preserved (by norm_num) (real_old_scaling_maps hMap) hMap ih).trans hFix
  simpa only [Nat.add_sub_of_le hn] using hTail (n-N)

/-- The numerical Lanford branch and the exact local
quadratic test have the required old-interval stable jets.
This is a convergence result for the actual normalized
returns, including the chosen inverse on the old collar. -/
theorem LanfordBranchSetup.quadratic_test_realOldJetStable
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q)
    (hFixed : ∀ x∈Icc (-1) 1, F (F (-a*x))= -a*F x)
    {v : ℝ→ℝ} (hv : ContDiff ℝ shapeSmoothOrder v) (hOdd : IsOddField v) (m : ℕ) :
    ∀ᶠ t in 𝓝 (0:ℝ), RealOldJetStable m F (normalizedQuadraticConjugacy F v t) := by
  let I := Icc (-1:ℝ) 1
  have hMap : MapsTo F I I := by
    intro x hx
    have hh := B.chart.old_mapsTo hx
    exact ⟨by linarith only [hh.1,B.branch.scale_lt_one],hh.2⟩
  filter_upwards [eventually_normalizedQuadraticConjugacy_global hv hOdd hMap] with t ht
  obtain ⟨J,hm,h0,h1,hOddJ,hJ,hJi,hd,hEq⟩ := ht
  let G := realOddConjugate J F
  let H := normalizedQuadraticConjugacy F v t
  have hG : ContDiff ℝ shapeSmoothOrder G := hJ.comp (B.branch.smoothF.comp hJi)
  have hMaps (n : ℕ) : MapsTo ((normalizedRealReturn^[n]) G) I I := by
    obtain ⟨K,_,hK,hE⟩ := B.normalized_conjugate_returns hFixed J hm h0 h1 hOddJ n
    intro x hx
    have hKi : K.symm x∈I := by
      apply abs_le.mp
      apply (hK (K.symm x)).mp
      rw [K.apply_symm_apply]
      exact abs_le.mpr hx
    have hy := hMap hKi
    rw [hE hx]
    exact abs_le.mp ((hK _).mpr (abs_le.mpr hy))
  have hReturns (n : ℕ) : EqOn ((normalizedRealReturn^[n]) H) ((normalizedRealReturn^[n]) G) I := by
    induction n with
    | zero => exact hEq
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact normalizedRealReturn_eqOn_preserved (by norm_num [I]) (real_old_scaling_maps (hMaps n)) (hMaps n) ih
  intro ε hε
  filter_upwards [B.normalized_conjugate_returns_finiteJet hFixed J hm h0 h1 hOddJ hJ hJi hd m hε] with n hn
  exact ⟨(normalizedRealReturn^[n]) G,smooth_real_return_iterates hG n,hReturns n,hn⟩

theorem TangencyRightBranch.bump_realOldJetStable
    {F ψ W U : ℝ→ℝ} {a : ℝ} (R : TangencyRightBranch F ψ a)
    (C : SquarePushforwardChart F ψ W U (-a) 1)
    (hFa : a<F a) (hFixed : ∀ x∈Icc (-a) 1, F (F (-a*x))= -a*F x)
    {k : ℝ→ℝ} {O : Set ℝ} (hO : IsOpen O)
    (hK : realFeigenbaumCantor F a ⊆ O) (hOne : (1:ℝ)∈realFeigenbaumCantor F a) (hk : EqOn k 0 O)
    (m : ℕ) (t : ℝ) :
    RealOldJetStable m F (fun x => F x+t*k (F x)) := by
  apply realOldJetStable_of_eventually_eq R.smoothF _ m
  filter_upwards [R.bump_normalized_returns_eq C hFa hFixed hO hK hOne hk] with n hn
  exact hn t

/-- A smooth real stable-level theorem now only needs
the common dynamical membership criterion. The two
different test-curve level identities follow from that
criterion and are not separate assumptions. -/
theorem LanfordBranchSetup.mapNormal_of_realJetStable_level
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (E : LanfordBranchSetup u ν F a ψ W U q)
    (hFixed : ∀ x∈Icc (-1) 1, F (F (-a*x))= -a*F x)
    (hOne : (1:ℝ)∈realFeigenbaumCantor F a)
    (θ : (ℝ→ℝ)→ℝ) (L₀ : (ℝ→ℝ)→ₗ[ℝ] ℝ)
    {r : ℕ} {B : ℝ} (hB : 0≤B) (hJ : JetBoundedNormal L₀ r (Icc (-1) 1) B)
    (hLoc : ∀ f g, EqOn f g (Icc (-1) 1) → L₀ f=L₀ g)
    {h : ℝ→ℝ} (hh : ContDiff ℝ shapeSmoothOrder h) (he : Function.Even h)
    (h0 : h 0=0) (hDet : L₀ h≠0)
    (admissible : (ℝ→ℝ)→Prop)
    (hLevel : ∀ G, admissible G → RealOldJetStable r F G → θ G=θ F)
    (hAdAffine : ∀ h : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder h → Function.Even h → h 0=0 →
      ∀ᶠ t in 𝓝 (0:ℝ), admissible (fun x => F x+t*h x))
    (hAdConj : ∀ v : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder v → IsOddField v →
      ∀ᶠ t in 𝓝 (0:ℝ), admissible (normalizedQuadraticConjugacy F v t))
    (hDiff : ∀ h : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder h → Function.Even h → h 0=0 →
      HasDerivAt (fun t => θ (fun x => F x+t*h x)) (L₀ h) 0)
    (hDiffConj : ∀ v : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder v → IsOddField v →
      HasDerivAt (fun t => θ (normalizedQuadraticConjugacy F v t))
        (L₀ (normalizedMapTangent F (fun x => v (F x)-deriv F x*v x))) 0) :
    FeigenbaumMapNormalData F (realFeigenbaumCantor F a)
      (L₀.comp (normalizedMapTangent F)) r := by
  have hFa : a<F a := by linarith only [E.scale_interval.2,E.anchor]
  have hFixOld (x : ℝ) (hx : x∈Icc (-a) 1) : F (F (-a*x))= -a*F x :=
    hFixed x ⟨by linarith only [hx.1,E.branch.scale_lt_one],hx.2⟩
  have hMap : MapsTo F (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) := by
    intro x hx
    have h := E.chart.old_mapsTo hx
    exact ⟨by linarith only [h.1,E.branch.scale_lt_one],h.2⟩
  have hFixR : EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1) := by
    intro x hx
    unfold normalizedRealReturn
    rw [E.branch.right_endpoint,hFixed x hx]
    exact mul_div_cancel_left₀ _ (neg_ne_zero.mpr E.branch.scale_pos.ne')
  have hAffineLevel : ∀ k : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder k → Function.Even k → k 0=0 →
      let S := fun x : ℝ => -a*x
      ∀ᶠ t in 𝓝 (0:ℝ),
        (∃ n : ℕ, EqOn (((fun x => F x+t*k x)^[2^n]) ∘ (S^[n]))
          ((S^[n]) ∘ F) (Icc (-a) 1)) → θ (fun x => F x+t*k x)=θ F := by
    intro k hk hKe hk0
    dsimp only
    filter_upwards [hAdAffine k hk hKe hk0] with t ht hn
    obtain ⟨n,hn⟩ := hn
    have h0G : (fun x => F x+t*k x) 0=1 := by simp [E.branch.critical_value,hk0]
    have hGe : Function.Even (fun x => F x+t*k x) := by
      intro x
      change F (-x)+t*k (-x)=F x+t*k x
      rw [E.chart.evenF,hKe]
    exact hLevel _ ht (realOldJetStable_of_finite_exact_return E.branch.smoothF hMap hFixR
      (normalizedRealReturn_of_deep_eqOn E.branch.scale_pos E.branch.critical_value h0G E.chart.evenF hGe hn) r)
  have hConjLevel : ∀ v : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder v → IsOddField v →
      ∀ᶠ t in 𝓝 (0:ℝ), θ (normalizedQuadraticConjugacy F v t)=θ F := by
    intro v hv ho
    filter_upwards [hAdConj v hv ho,E.quadratic_test_realOldJetStable hFixed hv ho r] with t ht hs
    exact hLevel _ ht hs
  exact mapNormal_of_normalized_stable_level E.branch E.chart hFa hFixOld hOne
    θ L₀ hB hJ hLoc hh he h0 hDet hDiff hAffineLevel hDiffConj hConjLevel

#print axioms LanfordBranchSetup.mapNormal_of_realJetStable_level

#print axioms LanfordBranchSetup.quadratic_test_realOldJetStable
#print axioms TangencyRightBranch.bump_realOldJetStable

end
end FeigenbaumTangency
