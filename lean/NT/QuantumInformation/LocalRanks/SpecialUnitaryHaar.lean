import NT.QuantumInformation.LocalRanks.HaarUnitary
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Instances.Matrix

open Finset Set Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal NNReal Matrix BigOperators ComplexConjugate

namespace SeparableVolume

noncomputable section

variable (I : Type*) [Fintype I] [DecidableEq I]

/-- The special unitary group as the determinant-one subgroup of the
actual compact matrix unitary group used in the spectral experiment. -/
def specialUSubgroup : Subgroup (MatU I) where
  carrier := {U | (U:Matrix I I ℂ).det=1}
  one_mem' := Matrix.det_one
  mul_mem' {a b} ha hb := by
    change ((a:Matrix I I ℂ)*(b:Matrix I I ℂ)).det=1
    rw [Matrix.det_mul,show (a:Matrix I I ℂ).det=1 from ha,
      show (b:Matrix I I ℂ).det=1 from hb,mul_one]
  inv_mem' {a} ha := by
    have he := congrArg (fun U : MatU I => (U:Matrix I I ℂ).det) (mul_inv_cancel a)
    change ((a:Matrix I I ℂ)*((a⁻¹:MatU I):Matrix I I ℂ)).det=(1:Matrix I I ℂ).det at he
    rwa [Matrix.det_mul,show (a:Matrix I I ℂ).det=1 from ha,one_mul,Matrix.det_one] at he

abbrev MatSU := ↥(specialUSubgroup I)

def specialUInto : MatSU I →* MatU I := (specialUSubgroup I).subtype

theorem continuous_specialUInto : Continuous (specialUInto I) := continuous_subtype_val

instance matSUCompact : CompactSpace (MatSU I) := by
  apply isCompact_iff_compactSpace.mp
  have hh : Continuous (fun U : MatU I => (U:Matrix I I ℂ).det) :=
    continuous_subtype_val.matrix_det
  exact (isClosed_eq hh continuous_const).isCompact

def specialUnitaryHaar : Measure (MatSU I) :=
  Measure.haarMeasure (⊤ : PositiveCompacts (MatSU I))

instance specialUnitaryHaar_probability : IsProbabilityMeasure (specialUnitaryHaar I) := by
  constructor
  unfold specialUnitaryHaar
  simpa only [PositiveCompacts.coe_top] using
    (Measure.haarMeasure_self (K₀:=(⊤ : PositiveCompacts (MatSU I))))

instance specialUnitaryHaar_left : IsMulLeftInvariant (specialUnitaryHaar I) := by
  unfold specialUnitaryHaar
  infer_instance

/-- A unit complex phase, represented by a scalar unitary matrix. -/
def scalarUnitary (c : ℂ) (hc : Complex.normSq c=1) : MatU I :=
  ⟨c • (1 : Matrix I I ℂ),Matrix.mem_unitaryGroup_iff'.mpr (by
    change (c • (1 : Matrix I I ℂ))ᴴ*(c • (1 : Matrix I I ℂ))=1
    rw [conjTranspose_smul,conjTranspose_one,smul_mul_smul,Matrix.one_mul]
    have hh : star c*c=1 := by
      rw [Complex.star_def,mul_comm,Complex.mul_conj,hc,Complex.ofReal_one]
    rw [hh,one_smul])⟩

theorem scalarUnitary_mul_coe (c : ℂ) (hc : Complex.normSq c=1) (U : MatU I) :
    ((scalarUnitary I c hc * U : MatU I) : Matrix I I ℂ) = c • (U:Matrix I I ℂ) := by
  change (c • (1 : Matrix I I ℂ))* (U:Matrix I I ℂ) = _
  rw [Matrix.smul_mul,Matrix.one_mul]

@[simp] theorem scalarUnitary_det (c : ℂ) (hc : Complex.normSq c=1) :
    ((scalarUnitary I c hc : MatU I):Matrix I I ℂ).det=c^Fintype.card I := by
  change (c • (1 : Matrix I I ℂ)).det=_
  rw [Matrix.det_smul,Matrix.det_one,mul_one]

theorem det_unitary_normSq (U : MatU I) : Complex.normSq (U:Matrix I I ℂ).det=1 := by
  have he := congrArg Matrix.det (matU_gram U)
  rw [Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_one,Complex.star_def,mul_comm,
    Complex.mul_conj] at he
  exact_mod_cast he

private theorem phase_root_exists [Nonempty I] (U : MatU I) :
    ∃ c : ℂ, Complex.normSq c=1 ∧ c^Fintype.card I=(U:Matrix I I ℂ).det := by
  let a := (U:Matrix I I ℂ).det
  let n := Fintype.card I
  have hn : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ha : Complex.normSq a=1 := det_unitary_normSq I U
  have ha₀ : a≠0 := by
    intro he
    simp [he] at ha
  let c := Complex.exp (Complex.log a / (n:ℂ))
  have hc : c^n=a := by
    unfold c
    rw [←Complex.exp_nat_mul,←mul_div_assoc,mul_comm (n:ℂ),mul_div_cancel_right₀ _ hn,Complex.exp_log ha₀]
  have hq : (Complex.normSq c)^n=1 := by rw [←map_pow,hc,ha]
  have hpos : n≠0 := Fintype.card_ne_zero
  have hq' : Complex.normSq c=1 := by
    exact (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg c) hpos).mp hq
  exact ⟨c,hq',hc⟩

/-- Every unitary has the form scalar phase times a special unitary.
Only existence is used: no measurable selection of an nth root is required. -/
theorem unitary_phase_special [Nonempty I] (U : MatU I) :
    ∃ (c : ℂ) (hc : Complex.normSq c=1) (V : MatSU I),
      U = scalarUnitary I c hc * specialUInto I V := by
  obtain ⟨c,hc,hd⟩ := phase_root_exists I U
  let P := scalarUnitary I c hc
  let V := P⁻¹*U
  have he : P*V=U := by simp [V]
  have hV : (V:Matrix I I ℂ).det=1 := by
    have h := congrArg (fun W : MatU I => (W:Matrix I I ℂ).det) he
    change ((P:Matrix I I ℂ)*(V:Matrix I I ℂ)).det=(U:Matrix I I ℂ).det at h
    rw [Matrix.det_mul,show (P:Matrix I I ℂ).det=(U:Matrix I I ℂ).det from
      (scalarUnitary_det I c hc).trans hd] at h
    have hu : (U:Matrix I I ℂ).det≠0 := by
      intro he
      have h := det_unitary_normSq I U
      simp [he] at h
    exact mul_left_cancel₀ hu (h.trans (mul_one _).symm)
  exact ⟨c,hc,⟨V,hV⟩,he.symm⟩

/-- A function on U(I) that only depends on the projective unitary. -/
def PhaseInvariant {R : Type*} (f : MatU I → R) : Prop :=
  ∀ c : ℂ, ∀ hc : Complex.normSq c=1, ∀ U, f (scalarUnitary I c hc * U)=f U

set_option maxHeartbeats 600000 in
/-- The entire distribution of a phase-invariant measurable test is
unchanged on replacing full unitary Haar by special-unitary Haar.
The proof integrates over U×SU in both orders. -/
theorem phaseInvariant_haar_law [Nonempty I] {R : Type*} [MeasurableSpace R]
    (f : MatU I → R) (hf : Measurable f) (hinv : PhaseInvariant I f) :
    (unitaryHaar I).map f = (specialUnitaryHaar I).map (f ∘ specialUInto I) := by
  let μ := unitaryHaar I
  let ν := specialUnitaryHaar I
  let k (p : MatU I × MatSU I) := f (p.1*specialUInto I p.2)
  have hk : Measurable k := hf.comp (measurable_fst.mul ((continuous_specialUInto I).measurable.comp measurable_snd))
  ext s hs
  rw [Measure.map_apply hf hs,Measure.map_apply (hf.comp (continuous_specialUInto I).measurable) hs]
  let E := k ⁻¹' s
  have hmeas : MeasurableSet E := hk hs
  have hleft : (μ.prod ν) E = ν ((f ∘ specialUInto I) ⁻¹' s) := by
    rw [Measure.prod_apply hmeas]
    have heach (U : MatU I) : ν (Prod.mk U ⁻¹' E)=ν ((f ∘ specialUInto I) ⁻¹' s) := by
      obtain ⟨c,hc,V,rfl⟩ := unitary_phase_special I U
      have he : (Prod.mk (scalarUnitary I c hc * specialUInto I V)) ⁻¹' E =
          (fun W : MatSU I => V*W) ⁻¹' ((f ∘ specialUInto I) ⁻¹' s) := by
        ext W
        change f ((scalarUnitary I c hc * specialUInto I V)*specialUInto I W) ∈ s ↔
          f (specialUInto I (V*W)) ∈ s
        rw [mul_assoc,←map_mul,hinv c hc]
      rw [he]
      exact (measurePreserving_mul_left ν V).measure_preimage
        ((hf.comp (continuous_specialUInto I).measurable) hs).nullMeasurableSet
    simp only [heach,lintegral_const,measure_univ,mul_one]
  have hright : (μ.prod ν) E = μ (f ⁻¹' s) := by
    rw [Measure.prod_apply_symm hmeas]
    have heach (V : MatSU I) : μ ((fun U => (U,V)) ⁻¹' E)=μ (f ⁻¹' s) := by
      let Q := specialUInto I V
      have ht : (fun U : MatU I => (U,V)) ⁻¹' E =
          (fun U : MatU I => U*Q) ⁻¹' (f ⁻¹' s) := rfl
      rw [ht]
      have hp : MeasurePreserving (fun U : MatU I => U*Q) μ μ :=
        measurePreserving_mul_right μ Q
      exact hp.measure_preimage (hf hs).nullMeasurableSet
    simp only [heach,lintegral_const,measure_univ,mul_one]
  exact hright.symm.trans hleft

#print axioms unitary_phase_special
#print axioms phaseInvariant_haar_law

end
end SeparableVolume
