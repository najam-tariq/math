/- Frozen reference for family 049. Keep separate from the candidate import graph. -/
import NT.QuantumInformation.BellInjection.MixedPhysicalPrecision
import NT.QuantumInformation.BellInjection.PhysicalGibbsDistance

open Finset Matrix Filter
open scoped Classical BigOperators Matrix ComplexOrder Topology
namespace FastScramblers
noncomputable section

universe u

/-- One reservoir satisfies the all-cut pure entropy and trace bounds
and the mixed-input trace bound for every finite reference in the
given universe. The reservoir is chosen outside all input quantifiers. -/
def AppendedInputScrambling (d : ℕ) [NeZero d] (n m : ℕ) [NeZero m]
    (hdm : d=2*m) (γ T ε : ℝ) (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) : Prop :=
  (∀ (R : Type u) [Fintype R] [DecidableEq R] [Nonempty R],
    AllPhysicalCutPrecision d n m (R:=R) hdm γ T ε ξ) ∧
  (∀ (R : Type u) [Fintype R] [DecidableEq R] [Nonempty R]
    (S : Finset (ScramblingSites n)) (ρ : Matrix (R×Site d) (R×Site d) ℂ) (t : ℝ),
    ρ.PosSemidef → ρ.trace=1 → S.card≤n/2 → t∈Set.Icc T (2*T) →
    dualTraceNorm (mixedPhysicalCutDeviation d m hdm S (collectiveScale γ n) t ξ ρ)≤ε)

theorem AllPhysicalCutPrecision.appendedInput {d n m : ℕ} [NeZero d] [NeZero m]
    {hdm : d=2*m} {γ T ε : ℝ} {ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)}
    (h : AllPhysicalCutPrecision d n m (R:=Site d) hdm γ T ε ξ) :
    AppendedInputScrambling.{u} d n m hdm γ T ε ξ := by
  constructor
  · intro R _ _ _
    exact h.changeReference d m hdm γ T ε ξ
  · intro R _ _ _ S ρ t hp ht hS htime
    have hR : AllPhysicalCutPrecision d n m (R:=R) hdm γ T ε ξ :=
      h.changeReference d m hdm γ T ε ξ
    exact mixedPhysicalCutPrecision d m hdm S (collectiveScale γ n) t ε ξ
      (fun ψ => (hR.2 S ψ t hS htime).1) ρ hp ht

/-- With fixed inverse temperature and tolerances, choose one even
site dimension, one positive coupling parameter and one constant
scrambling window for the entire family. -/
theorem fixed_appendedInput_scrambling (β : ℝ) {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ) :
    ∃ (γ : ℝ),0<γ ∧ γ≤1 ∧
      ∃ (m : ℕ) (hm : NeZero m) (hd : NeZero (2*m)),2≤m ∧
      ∃ T>0,∀ᶠ n : ℕ in atTop,Even n →
        letI := hm
        letI := hd
        dualTraceNorm (physicalGibbsDensity (2*m) (J:=Fin n) m (collectiveScale γ n) β -
          (Fintype.card (PhysicalBasis (2*m) (Fin n) m):ℂ)⁻¹ • 1)≤δ ∧
        ∃ ξ,@AppendedInputScrambling.{u} (2*m) hd n m hm rfl γ T ε ξ := by
  obtain ⟨γ,hγ,hγ₁,hG⟩ := exists_fixed_thermal_coupling β hδ
  obtain ⟨m,hm,hd,hm₂,T,hT,h⟩ := fixed_dimension_allPhysical_precision hε hγ hγ₁
  refine ⟨γ,hγ,hγ₁,m,hm,hd,hm₂,T,hT,?_⟩
  letI := hm
  letI := hd
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hn₀ he
  obtain ⟨ξ,hξ⟩ := hn he
  refine ⟨?_,ξ,hξ.appendedInput⟩
  rw [physicalGibbsDistance_eq]
  exact hG (2*m) m n hn₀

/-- An explicit uniform error envelope, independent of the requested
tolerance. For each sufficiently large even size, one can choose a
reservoir at this precision, yielding a single sequence of choices. -/
def growingAppendedError (n : ℕ) : ℝ :=
  max (max (growingInitialTraceError n) (growingInitialEntropyError n))
    (max (growingEvolvedTraceError n) (growingEvolvedEntropyError n))

theorem growingAppendedError_tendsto_zero :
    Tendsto growingAppendedError atTop (𝓝 0) := by
  obtain ⟨hit,hie,het,hee⟩ := growingPhysicalErrorLimits
  simpa only [growingAppendedError,max_self] using (hit.max hie).max (het.max hee)

theorem eventually_growing_appendedInput_envelope :
    ∀ᶠ n : ℕ in atTop,
      ∃ (hm : NeZero (growingScramblingHalfDimension n))
        (hd : NeZero (growingScramblingDimension n)), Even n →
        ∃ ξ,@AppendedInputScrambling.{u} (growingScramblingDimension n) hd n
          (growingScramblingHalfDimension n) hm (growingScramblingDimension_eq n)
          (growingScramblingCoupling n) (growingScramblingTime n) (growingAppendedError n) ξ := by
  filter_upwards [eventually_growing_joint_largestCut] with n hn
  obtain ⟨hm,hd,h⟩ := hn
  refine ⟨hm,hd,fun he => ?_⟩
  letI := hm
  letI := hd
  obtain ⟨ξ,hξ⟩ := h he
  have hCut := joint_largestCut_to_allPhysical (growingScramblingDimension n)
    (growingScramblingHalfDimension n) (growingScramblingDimension_eq n)
    (growingScramblingCoupling n) (growingScramblingTime n) ξ hξ
  have hP : AllPhysicalCutPrecision (growingScramblingDimension n) n
      (growingScramblingHalfDimension n) (R:=Site (growingScramblingDimension n))
      (growingScramblingDimension_eq n) (growingScramblingCoupling n) (growingScramblingTime n)
      (growingAppendedError n) ξ := by
    refine ⟨?_,?_⟩
    · intro S hS
      exact ⟨(hCut.1 S hS).1.trans (le_max_of_le_left (le_max_left _ _)),
        (hCut.1 S hS).2.trans (le_max_of_le_left (le_max_right _ _))⟩
    · intro S ψ t hS ht
      exact ⟨(hCut.2 S ψ t hS ht).1.trans (le_max_of_le_right (le_max_left _ _)),
        (hCut.2 S ψ t hS ht).2.trans (le_max_of_le_right (le_max_right _ _))⟩
  exact ⟨ξ,hP.appendedInput⟩

/-- A single growing family reaches every positive absolute cut
tolerance, with the full sustained window sublogarithmic at each
fixed positive inverse temperature. -/
theorem growing_appendedInput_scrambling (β : ℝ) (hβ : 0<β) :
    Tendsto (fun n : ℕ => growingScramblingTime n/(β*Real.log ((n+2:ℕ):ℝ))) atTop (𝓝 0) ∧
    ∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,
      ∃ (hm : NeZero (growingScramblingHalfDimension n))
        (hd : NeZero (growingScramblingDimension n)), Even n →
        ∃ ξ,@AppendedInputScrambling.{u} (growingScramblingDimension n) hd n
          (growingScramblingHalfDimension n) hm (growingScramblingDimension_eq n)
          (growingScramblingCoupling n) (growingScramblingTime n) ε ξ := by
  refine ⟨growing_time_sublog β hβ,fun ε hε => ?_⟩
  filter_upwards [eventually_growing_allPhysical_precision ε hε] with n hn
  obtain ⟨hm,hd,h⟩ := hn
  refine ⟨hm,hd,fun he => ?_⟩
  letI := hm
  letI := hd
  obtain ⟨ξ,hξ⟩ := h he
  exact ⟨ξ,hξ.appendedInput⟩

/-- For every candidate positive coefficient in the source lower
bound, the entire certified window is eventually earlier, while all
cut errors are bounded by the same vanishing envelope. -/
theorem appendedInput_below_log_bound (β C : ℝ) (hβ : 0<β) (hC : 0<C) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (hm : NeZero (growingScramblingHalfDimension n))
        (hd : NeZero (growingScramblingDimension n)), Even n →
        2*growingScramblingTime n/β < C*Real.log ((n+2:ℕ):ℝ) ∧
        ∃ ξ,@AppendedInputScrambling.{u} (growingScramblingDimension n) hd n
          (growingScramblingHalfDimension n) hm (growingScramblingDimension_eq n)
          (growingScramblingCoupling n) (growingScramblingTime n) (growingAppendedError n) ξ := by
  have hC₂ : 0<C/2 := by positivity
  have hwin := (growing_time_sublog β hβ).eventually (eventually_lt_nhds hC₂)
  filter_upwards [eventually_growing_appendedInput_envelope.{u},hwin] with n hn ht
  obtain ⟨hm,hd,h⟩ := hn
  refine ⟨hm,hd,fun he => ⟨?_,h he⟩⟩
  have hL : 0<Real.log ((n+2:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1<n+2 by omega))
  have hh := (div_lt_iff₀ (mul_pos hβ hL)).mp ht
  apply (div_lt_iff₀ hβ).mpr
  linarith only [hh]

#print axioms AllPhysicalCutPrecision.appendedInput
#print axioms fixed_appendedInput_scrambling
#print axioms growing_appendedInput_scrambling
#print axioms appendedInput_below_log_bound
#print axioms eventually_growing_appendedInput_envelope
#print axioms growingAppendedError_tendsto_zero

end
end FastScramblers
