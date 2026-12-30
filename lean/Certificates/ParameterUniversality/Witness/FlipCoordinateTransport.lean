import Witness.MultiplicativeReturnRealization

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

/-- Conjugacy on an invariant set transports a noncritical orbit,
including its least period and the multiplier of the actual iterate.
Only a germ at the starting point and injectivity on the set are needed. -/
theorem neutral_transport {g q E : ℝ→ℝ} {K : Set ℝ} {x d μ : ℝ} {n : ℕ}
    (hk : K∈𝓝 x) (hmap : MapsTo g K K) (hi : InjOn E K)
    (he : ∀ z∈K, E (g z)=q (E z)) (hd : HasDerivAt E d x) (hd0 : d≠0)
    (hq : Differentiable ℝ q)
    (hp : minimalPeriod g x=n) (hm : HasDerivAt (g^[n]) μ x) :
    minimalPeriod q (E x)=n ∧ HasDerivAt (q^[n]) μ (E x) := by
  have hIter (k : ℕ) (y : ℝ) (hy : y∈K) : E ((g^[k]) y)=(q^[k]) (E y) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply',iterate_succ_apply',he _ (hmap.iterate k hy),ih]
  have hx := mem_of_mem_nhds hk
  have hEq : minimalPeriod g x=minimalPeriod q (E x) := by
    apply minimalPeriod_eq_minimalPeriod_iff.mpr
    intro k
    change (g^[k]) x=x ↔ (q^[k]) (E x)=E x
    rw [←hIter k x hx]
    exact ⟨fun h => congrArg E h,fun h => hi (hmap.iterate k hx) hx h⟩
  have hfix : (g^[n]) x=x := hp ▸ iterate_minimalPeriod
  have hD : HasDerivAt E d ((g^[n]) x) := by rwa [hfix]
  have hL := hD.comp x hm
  have hR := ((hq.iterate n) (E x)).hasDerivAt
  have heq : (q^[n]) ∘ E =ᶠ[𝓝 x] E ∘ (g^[n]) := by
    filter_upwards [hk] with y hy
    exact (hIter n y hy).symm
  have H := (hR.comp x hd).unique (hL.congr_of_eventuallyEq heq)
  have heD : deriv (q^[n]) (E x)=μ := mul_right_cancel₀ hd0 (H.trans (mul_comm _ _))
  exact ⟨hEq.symm.trans hp,heD ▸ hR⟩

/-- Uniform nonvanishing of the odd coordinate derivative on the old
collar, needed for multiplier transport rather than just period transport. -/
theorem odd_chart_eventually_regular {v : ℝ→ℝ} (hv : ContDiff ℝ shapeSmoothOrder v) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ y∈Icc (-2:ℝ) 2,
      ∃ d : ℝ, 0<d ∧ HasDerivAt (oddQuadraticCoordinate v t) d y := by
  let c := fun y => (1/2)*(deriv v y*v y)
  have hV' : ContDiff ℝ shapeSmoothOrder (deriv v) := (contDiff_infty_iff_deriv.mp hv).2
  have hc : ContDiff ℝ shapeSmoothOrder c := contDiff_const.mul (hV'.mul hv)
  have hdc : Continuous (deriv c) := (contDiff_infty_iff_deriv.mp hc).2.continuous
  let D := fun z : ℝ×ℝ => 1+z.1*deriv v z.2+(z.1*z.1)*deriv c z.2
  have hD : Continuous D :=
    (continuous_const.add (continuous_fst.mul (hV'.continuous.comp continuous_snd))).add
      ((continuous_fst.mul continuous_fst).mul (hdc.comp continuous_snd))
  have hS : ({0}:Set ℝ) ×ˢ Icc (-2:ℝ) 2 ⊆ D ⁻¹' Ioi 0 := by
    rintro ⟨t,y⟩ ⟨ht,_⟩
    change t=0 at ht
    simp [D,ht]
  obtain ⟨A,B,hA,_,h0,hB,hAB⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (isOpen_Ioi.preimage hD) hS
  filter_upwards [hA.mem_nhds (h0 (mem_singleton _))] with t ht y hy
  have hdc₀ : Differentiable ℝ c := hc.differentiable (by simp [shapeSmoothOrder])
  refine ⟨D (t,y),hAB (show (t,y) ∈ A ×ˢ B from ⟨ht,hB hy⟩),?_⟩
  exact ((hasDerivAt_id y).add ((hv.differentiable (by simp [shapeSmoothOrder]) y).hasDerivAt.const_mul t)).add
    ((hdc₀ y).hasDerivAt.const_mul (t*t))

#print axioms neutral_transport
#print axioms odd_chart_eventually_regular
end
end FeigenbaumTangency.LanfordFlipBox
