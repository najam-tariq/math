import NT.QuantumInformation.BellInjection.PhysicalUniformComparator

open Finset MeasureTheory ProbabilityTheory Matrix Filter Set
open scoped Classical NNReal Topology
namespace FastScramblers
noncomputable section

/-- The physical largest-cut conclusion for one pure reservoir:
tests before injection and all normalized referenced inputs after
injection, with the final trace test against the reference marginal
tensored with the uniform physical cut. -/
def JointLargestCutBounds (d : ℕ) [NeZero d] (n m : ℕ) [NeZero m]
    {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
    (hdm : d=2*m) (γ T : ℝ) (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) : Prop :=
  let g := collectiveScale γ n
  let δ := (1+|g| *(n:ℝ))*(scramblingMesh n:ℝ)
  (∀ S : ScramblingInitialLargestCut n,
      commonInitialTrace d S m hdm ξ≤Real.sqrt (1/(d:ℝ))+((n:ℝ)^2)⁻¹ ∧
      commonInitialEntropyDeficit d S m hdm ξ≤Real.log (1+1/(d:ℝ))+((n:ℝ)^2)⁻¹) ∧
    (∀ (S : ScramblingLargestCut n) (ψ : ComplexUnitSphere (R×Site d)) (t : ℝ),
      t∈Icc T (2*T) →
      dualTraceNorm
        (haarOutputCut (commonReservoirCutOutput d S m g t (sphereCoordinates _ ψ)) ξ -
          physicalCutUniform d (O := ScramblingVisibleBath S)
            (U := ScramblingVisibleHubs S d) m (sphereCoordinates _ ψ)) ≤
        scramblingTraceBudget d γ T+((n:ℝ)^2)⁻¹+4*δ+uniformCutError d γ T ∧
      commonFinalEntropyDeficit d S m g t ψ ξ≤scramblingEntropyBudget d γ T+((n:ℝ)^2)⁻¹+
        20*(1+(n/2:ℕ)*Real.log (d:ℝ))*δ)

theorem exists_joint_scrambling_reservoir_uniform (d : ℕ) [NeZero d] {n : ℕ} (m : ℕ) [NeZero m]
    {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
    (hdm : d=2*m) (hn : 8≤n) (heven : Even n) (hR : Fintype.card R=d)
    {γ T : ℝ} (hγ : 0≤γ) (hT : 0≤T) (hsize : (4*γ*T)^2≤(n:ℝ))
    (hbudget : reservoirGridVarianceBudget n d T<1) :
    ∃ ξ, JointLargestCutBounds d n m (R := R) hdm γ T ξ := by
  obtain ⟨ξ,hi,hf⟩ := exists_joint_scrambling_reservoir d m hdm hn heven hR hγ hT hsize hbudget
  refine ⟨ξ,hi,?_⟩
  intro S ψ t ht
  have h := hf S ψ t ht
  have hh := commonFinalTrace_to_uniform d S m hdm hn hγ hT ht.1 ht.2 hsize ψ ξ
  exact ⟨hh.trans (add_le_add_left h.1 _),h.2⟩

/-- The fixed dimension window eventually meets the finite-grid and
phase-size premises. This yields a pure reservoir on every sufficiently
large even system in that window, with the explicit error bounds. -/
theorem eventually_fixed_joint_largestCut (d m : ℕ) [NeZero d] [NeZero m]
    {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
    (hdm : d=2*m) (hd : 4≤d) (hR : Fintype.card R=d) {γ T : ℝ} (hγ : 0≤γ) (hT : 0≤T) :
    ∀ᶠ n in atTop, Even n → ∃ ξ, JointLargestCutBounds d n m (R := R) hdm γ T ξ := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := hcast.eventually_ge_atTop ((4*γ*T)^2)
  filter_upwards [eventually_ge_atTop (8:ℕ),hs,gridVarianceBudget_fixed d hd T hT] with n hn hs hb he
  exact exists_joint_scrambling_reservoir_uniform d m hdm hn he hR hγ hT hs hb

def growingScramblingHalfDimension (n : ℕ) : ℕ := ⌈Real.log (n:ℝ) ^ (1/32:ℝ)⌉₊
def growingScramblingCoupling (n : ℕ) : ℝ := Real.log (n:ℝ) ^ (-(1/8:ℝ))

lemma growingScramblingDimension_eq (n : ℕ) :
    growingScramblingDimension n=2*growingScramblingHalfDimension n := rfl

theorem growing_window_premises :
    ∀ᶠ n : ℕ in atTop, 8≤n ∧ 2≤growingScramblingHalfDimension n ∧
      0≤growingScramblingCoupling n ∧ 0≤growingScramblingTime n ∧
      (4*growingScramblingCoupling n*growingScramblingTime n)^2≤(n:ℝ) ∧
      reservoirGridVarianceBudget n (growingScramblingDimension n) (growingScramblingTime n)<1 := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  have hd := ((tendsto_rpow_atTop (by norm_num : 0<(1/32:ℝ))).comp hlog).eventually_ge_atTop 2
  have hs := hcast.eventually (Real.isLittleO_log_id_atTop.def (by norm_num : 0<(1/16:ℝ)))
  filter_upwards [eventually_ge_atTop (8:ℕ),hlog.eventually_ge_atTop 1,hd,hs,
    gridVarianceBudget_growing] with n hn hlog₁ hd hs hb
  change (1:ℝ)≤Real.log (n:ℝ) at hlog₁
  let x := Real.log (n:ℝ)
  have hx : 1≤x := hlog₁
  change (2:ℝ)≤x^(1/32:ℝ) at hd
  have hdim : 2≤growingScramblingHalfDimension n := by
    exact_mod_cast hd.trans (Nat.le_ceil _)
  have hg : 0≤growingScramblingCoupling n := Real.rpow_nonneg (by linarith) _
  have hg₁ : growingScramblingCoupling n≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have htime : 0≤growingScramblingTime n := Real.sqrt_nonneg _
  refine ⟨hn,hdim,hg,htime,?_,hb⟩
  rw [mul_pow,mul_pow,show (growingScramblingTime n)^2=x from
    Real.sq_sqrt (by linarith)]
  have hg₂ : (growingScramblingCoupling n)^2≤1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hg hg₁ 2
  change ‖x‖≤(1/16:ℝ)*‖(n:ℝ)‖ at hs
  rw [Real.norm_of_nonneg (by linarith : 0≤x),Real.norm_of_nonneg (Nat.cast_nonneg n)] at hs
  calc
    _ ≤ (4:ℝ)^2*1*x := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg₂ (by positivity)) (by linarith)
    _ ≤ _ := by linarith

/-- The specified growing local dimension and window also allow one
joint reservoir on every sufficiently large even system. -/
theorem eventually_growing_joint_largestCut :
    ∀ᶠ n : ℕ in atTop,
      ∃ (_hm : NeZero (growingScramblingHalfDimension n))
        (_hd : NeZero (growingScramblingDimension n)),
        Even n →
        ∃ ξ, @JointLargestCutBounds (growingScramblingDimension n) _hd n
          (growingScramblingHalfDimension n) _hm
          (Site (growingScramblingDimension n)) _ _ _
          (growingScramblingDimension_eq n) (growingScramblingCoupling n) (growingScramblingTime n) ξ := by
  filter_upwards [growing_window_premises] with n ⟨hn,hm,hγ,hT,hsize,hbudget⟩
  have hm' : NeZero (growingScramblingHalfDimension n) := ⟨by omega⟩
  have hd' : NeZero (growingScramblingDimension n) := ⟨by rw [growingScramblingDimension_eq]; omega⟩
  refine ⟨hm',hd',fun he => ?_⟩
  letI := hm'
  letI := hd'
  exact exists_joint_scrambling_reservoir_uniform (growingScramblingDimension n)
    (growingScramblingHalfDimension n) (growingScramblingDimension_eq n) hn he (ZMod.card _)
    hγ hT hsize hbudget

/-- The actual growing time window is sublogarithmic in the physical
system size, even after division by any fixed positive β. -/
theorem growing_time_sublog (β : ℝ) (hβ : 0<β) :
    Tendsto (fun n : ℕ => growingScramblingTime n/(β*Real.log ((n+2:ℕ):ℝ))) atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  have hT : Tendsto growingScramblingTime atTop atTop := by
    have h := (tendsto_rpow_atTop (by norm_num : 0<(1/2:ℝ))).comp hlog
    unfold growingScramblingTime
    simpa only [Real.sqrt_eq_rpow,Function.comp_def] using h
  have hzero : Tendsto (fun n : ℕ => β⁻¹*(growingScramblingTime n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := β⁻¹)).mul (tendsto_inv_atTop_zero.comp hT)
  apply squeeze_zero' _ _ hzero
  · exact Filter.Eventually.of_forall fun n => by
      have h : (1:ℝ)≤((n+2:ℕ):ℝ) := by exact_mod_cast (show 1≤n+2 by omega)
      exact div_nonneg (Real.sqrt_nonneg _) (mul_nonneg hβ.le (Real.log_nonneg h))
  · filter_upwards [hlog.eventually_ge_atTop 1] with n hn
    change 1≤Real.log (n:ℝ) at hn
    have hp : 0<Real.log (n:ℝ) := by linarith
    have hn' : 0<(n:ℝ) := by
      by_contra! h
      have he : (n:ℝ)=0 := le_antisymm h (Nat.cast_nonneg _)
      simp [he] at hp
    have hS : 0<Real.sqrt (Real.log (n:ℝ)) := Real.sqrt_pos.mpr hp
    have hl : Real.log (n:ℝ)≤Real.log ((n+2:ℕ):ℝ) :=
      Real.log_le_log hn' (by exact_mod_cast Nat.le_add_right n 2)
    change Real.sqrt (Real.log (n:ℝ))/(β*Real.log ((n+2:ℕ):ℝ))≤
      β⁻¹*(Real.sqrt (Real.log (n:ℝ)))⁻¹
    calc
      _ ≤ Real.sqrt (Real.log (n:ℝ))/(β*Real.log (n:ℝ)) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (mul_pos hβ hp)
          (mul_le_mul_of_nonneg_left hl hβ.le)
      _ = Real.sqrt (Real.log (n:ℝ))/(β*(Real.sqrt (Real.log (n:ℝ)))^2) := by
        rw [Real.sq_sqrt hp.le]
      _ = _ := by field_simp [hβ.ne',hS.ne']

#print axioms exists_joint_scrambling_reservoir_uniform
#print axioms eventually_fixed_joint_largestCut
#print axioms eventually_growing_joint_largestCut
#print axioms growing_time_sublog

end
end FastScramblers
