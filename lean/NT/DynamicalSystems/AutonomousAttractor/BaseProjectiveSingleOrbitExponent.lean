import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveBranchGrowth
import Mathlib.Dynamics.BirkhoffSum.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos

namespace AutonomousStrange.BaseProjective

open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

/-- For an isometric ergodic base map, continuous observations
have the same Birkhoff limit at every point. This uses the closed
convergence set of Mathlib's equicontinuity theorem. -/
theorem birkhoffAverage_all_of_ergodic_isometry
    {F : UnitAddCircle→UnitAddCircle} (hF : Ergodic F (volume : Measure UnitAddCircle))
    (hi : Isometry F) {g : UnitAddCircle→ℝ} (hg : Continuous g) {A : ℝ} (hA : ∀ x, |g x|≤A)
    (x : UnitAddCircle) :
    Tendsto (fun n : ℕ => birkhoffAverage ℝ F g n x) atTop
      (𝓝 (∫ y : UnitAddCircle, g y)) := by
  let J : Set UnitAddCircle := {x | Tendsto (fun n : ℕ => birkhoffAverage ℝ F g n x)
    atTop (𝓝 (∫ y : UnitAddCircle, g y))}
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hc : IsClosed J :=
    isClosed_setOf_tendsto_birkhoffAverage ℝ hi.lipschitz
      (CompactSpace.uniformContinuous_of_continuous hg) continuous_const
  have hd : Dense J := (volume : Measure UnitAddCircle).dense_of_ae
    (birkhoffAverage_ae_tendsto_integral_of_ergodic hF hg.measurable hA)
  have he : J=univ := hc.closure_eq ▸ hd.closure_eq
  exact show x∈J by rw [he]; exact mem_univ x

/-- A lower bound on every even backward product at one phase
forces the same lower bound on the integrated top exponent.
For each fixed block length, continuous Birkhoff averages of the
block cost converge at that phase. No typicality of the phase
found by the overlap construction is required. -/
theorem averagedPlaneExponent_ge_of_single_backward_orbit (p : Parameter)
    (hα : Irrational p.1) (θ : UnitAddCircle) (ℓ : ℝ)
    (hLower : ∀ n : ℕ, ((2*n:ℕ):ℝ)*ℓ≤backwardLogCost p (2*n) θ) :
    ℓ≤averagedPlaneExponent p := by
  unfold averagedPlaneExponent
  apply le_csInf
  · exact ⟨_,mem_image_of_mem _ (show 1∈Ici (1:ℕ) by simp)⟩
  rintro _ ⟨m,hm,rfl⟩
  have hm₁ : 1 ≤ m := hm
  have hm₀ : 0 < m := by omega
  let F (x : UnitAddCircle) := backPhaseOrbit p x m
  let G := backwardLogCost p m
  let p' : Parameter := ((m:ℝ)*p.1,p.2)
  have hα' : Irrational p'.1 := irrational_natCast_mul_iff.mpr ⟨hm₀.ne',hα⟩
  have he : F=backPhaseShift p' := by
    funext x
    change x-m • (p.1:UnitAddCircle)=x-(((m:ℝ)*p.1:ℝ):UnitAddCircle)
    rw [← nsmul_eq_mul,AddCircle.coe_nsmul]
  have hF : Ergodic F (volume : Measure UnitAddCircle) := he.symm ▸ backPhaseShift_ergodic p' hα'
  have hIso : Isometry F := by
    refine Isometry.of_dist_eq fun x y => ?_
    simp only [F,backPhaseOrbit,sub_eq_add_neg,dist_add_right]
  have hG (x : UnitAddCircle) : |G x|≤planeLogBound p*(m:ℝ) := by
    rw [abs_of_nonneg (backwardLogCost_nonneg p m x)]
    exact backwardLogCost_le p m x
  have hLim := birkhoffAverage_all_of_ergodic_isometry hF hIso (backwardLogCost_continuous p m) hG θ
  have hIter (n : ℕ) : (F^[n]) θ=backPhaseOrbit p θ (n*m) := by
    induction n with
    | zero => simp [backPhaseOrbit]
    | succ n ih =>
      rw [iterate_succ_apply',ih,Nat.succ_mul,backPhaseOrbit_add]
  have hUpper (n : ℕ) : backwardLogCost p (n*m) θ≤birkhoffSum F G n θ := by
    induction n with
    | zero =>
      simp only [zero_mul,birkhoffSum_zero]
      simpa only [Nat.cast_zero,mul_zero] using backwardLogCost_le p 0 θ
    | succ n ih =>
      rw [Nat.succ_mul,birkhoffSum_succ,hIter]
      exact (backwardLogCost_subadditive p (n*m) m θ).trans (add_le_add ih (le_refl _))
  have hCofinal : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by change n ≤ 2*n; omega) tendsto_id
  have hLowerInt : (m:ℝ)*ℓ≤∫ y : UnitAddCircle, G y := by
    apply ge_of_tendsto (hLim.comp hCofinal)
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    change (m:ℝ)*ℓ≤birkhoffAverage ℝ F G (2*n) θ
    rw [real_birkhoffAverage_eq_div]
    have hn₀ : 0<((2*n:ℕ):ℝ) := by exact_mod_cast (show 0 < 2*n by omega)
    apply (le_div_iff₀ hn₀).mpr
    have hL := hLower (n*m)
    calc
      _ = ((2*(n*m):ℕ):ℝ)*ℓ := by push_cast; ring
      _ ≤ _ := hL.trans (by simpa only [mul_assoc] using hUpper (2*n))
  change ℓ≤(∫ θ : UnitAddCircle, forwardLogCost p m θ)/(m:ℝ)
  rw [integral_forwardLogCost_eq_backward]
  apply (le_div_iff₀ (by exact_mod_cast hm₀)).mpr
  simpa only [mul_comm ℓ] using hLowerInt

set_option maxHeartbeats 600000 in
/-- Every member of a compatible retained path has a positive
integrated exponent, with a bound from the terminal good steps. -/
theorem ScheduledLayer.path_positive_exponent {b α σ : ℝ} {hb : 0 < b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count)
    (hPath : ∀ j, τ∈((X.run P j).interval (path j)).carrier)
    (hNext : ∀ j, ((X.run P j).interval (path j)).state.IsChild
      ((X.run P (j+1)).interval (path (j+1))).state) :
    Real.log b/4≤averagedPlaneExponent (α,scaleAnisotropy b hb,τ) := by
  obtain ⟨θ,hθ⟩ := X.path_backward_growth P path hPath hNext
  let p : Parameter := (α,scaleAnisotropy b hb,τ)
  change _≤averagedPlaneExponent p
  have hα : Irrational α := BaseDiophantine.irrational_of_mem_good P.diophantine P.frequency
  apply averagedPlaneExponent_ge_of_single_backward_orbit p hα θ
  intro n
  have hh := hθ (2*n)
  rw [show (2*n)/2=n by omega] at hh
  convert hh using 1
  push_cast
  ring

set_option maxHeartbeats 600000 in
/-- The set of twists with a positive matrix exponent has positive
Lebesgue measure for the actual sine-forced family. -/
theorem concrete_positive_exponent_twists (σ : ℝ) (hσ : 0<σ)
    (M L : ℕ) (hM : 0<M) (hL : 512*(M+2)≤L+1) :
    ∃ B : ℝ, 256≤B ∧ ∀ b≥B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ hb₀ : 0<b, ∃ T : Set ℝ, MeasurableSet T ∧ 0<volume T ∧ T⊆initialTwistWindow ∧
        ∀ τ∈T, 0<Real.log b/4 ∧ Real.log b/4≤averagedPlaneExponent (α,scaleAnisotropy b hb₀,τ) := by
  obtain ⟨B,hB,h⟩ := concrete_allScale_parameter_branches σ hσ M L hM hL
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb₀,m,n,q,r,P,I,hMeas,hPos,hWin,_,_,_,_,hPath⟩ := h b hb α hα
  let X := ScheduledLayer.single I
  refine ⟨hb₀,⋂ j,(X.run P j).carrier,hMeas,hPos,hWin,?_⟩
  intro τ hτ
  obtain ⟨path,hCells,hNext⟩ := hPath τ hτ
  have hb₁ : 1<b := by have := P.base; linarith
  exact ⟨div_pos (Real.log_pos hb₁) (by norm_num),X.path_positive_exponent P path hCells hNext⟩

#print axioms birkhoffAverage_all_of_ergodic_isometry
#print axioms averagedPlaneExponent_ge_of_single_backward_orbit
#print axioms ScheduledLayer.path_positive_exponent
#print axioms concrete_positive_exponent_twists

end
end AutonomousStrange.BaseProjective
