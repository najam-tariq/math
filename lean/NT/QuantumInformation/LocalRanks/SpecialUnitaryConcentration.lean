import NT.QuantumInformation.LocalRanks.SpecialUnitaryHaar
import NT.QuantumInformation.LocalRanks.HerbstConcentration

open Finset Set Matrix MeasureTheory
open scoped ENNReal NNReal Matrix BigOperators ComplexConjugate

namespace SeparableVolume
noncomputable section

/-- The concentration assertion only for phase-invariant tests.
Every test used for the separability and partial-transpose estimates
has this invariance. -/
def HaarOrbitConcentration (J : Type*) [Fintype J] [DecidableEq J] : Prop :=
  ∀ (f : MatU J→ℝ), Continuous f → PhaseInvariant J f →
    ∀ L : ℝ, 0<L →
      (∀ U V, |f U-f V|≤L*hs ((U:Matrix J J ℂ)-(V:Matrix J J ℂ))) →
      ∀ t : ℝ, 0<t →
        unitaryHaar J {U | (∫ V,f V ∂unitaryHaar J)+t≤f U}≤
          ENNReal.ofReal (Real.exp (-(Fintype.card J:ℝ)*t^2/(12*L^2)))

/-- The remaining geometric input, in exponential-entropy form, on
the genuine determinant-one group. Its normalization is sufficient
for the archived bound. This proposition is an explicit premise of
the transfer theorem. -/
def SpecialUnitaryExpEntropy (J : Type*) [Fintype J] [DecidableEq J] : Prop :=
  ∀ (f : MatSU J→ℝ), Continuous f →
    ∀ L : ℝ, 0<L →
      (∀ U V, |f U-f V|≤
        L*hs ((specialUInto J U:Matrix J J ℂ)-(specialUInto J V:Matrix J J ℂ))) →
      ∀ t : ℝ, 0<t →
        exponentialEntropy (specialUnitaryHaar J) f t≤
          (3*L^2/(Fintype.card J:ℝ))*t^2*
            ProbabilityTheory.mgf f (specialUnitaryHaar J) t

/-- Transfer the required estimates from SU to U for phase-invariant
tests, with no extra phase-coordinate term in the entropy constant. -/
theorem haarOrbitConcentration_of_special_entropy (J : Type*) [Fintype J] [DecidableEq J] [Nonempty J]
    (hSU : SpecialUnitaryExpEntropy J) : HaarOrbitConcentration J := by
  intro f hf hphase L hL hlip t ht
  let g := f ∘ specialUInto J
  let ν := specialUnitaryHaar J
  let μ := unitaryHaar J
  let r : ℝ := Fintype.card J
  let K := 3*L^2/r
  have hg : Continuous g := hf.comp (continuous_specialUInto J)
  have hr : 0<r := by
    change (0:ℝ)<(Fintype.card J:ℝ)
    exact_mod_cast Fintype.card_pos
  have hK : 0<K := div_pos (mul_pos (by norm_num) (sq_pos_of_pos hL)) hr
  have hlaw : μ.map f=ν.map g := phaseInvariant_haar_law J f hf.measurable hphase
  have hmean : (∫ U,f U ∂μ) = ∫ U,g U ∂ν := by
    calc
      _ = ∫ y : ℝ, y ∂μ.map f :=
        (integral_map hf.measurable.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = ∫ y : ℝ, y ∂ν.map g := by rw [hlaw]
      _ = _ := integral_map hg.measurable.aemeasurable measurable_id.aestronglyMeasurable
  have hent (s : ℝ) (hs : 0<s) : exponentialEntropy ν g s≤K*s^2*ProbabilityTheory.mgf g ν s :=
    hSU g hg L hL (fun U V => hlip (specialUInto J U) (specialUInto J V)) s hs
  have hTail := measure_upper_tail_of_exponentialEntropy ν g hg K hK hent t ht
  let A : Set ℝ := Ici ((∫ U,f U ∂μ)+t)
  have he : μ {U | (∫ V,f V ∂μ)+t≤f U} =
      ν {U | (∫ V,g V ∂ν)+t≤g U} := by
    calc
      _ = μ.map f A := (Measure.map_apply hf.measurable measurableSet_Ici).symm
      _ = ν.map g A := by rw [hlaw]
      _ = _ := by
        rw [Measure.map_apply hg.measurable measurableSet_Ici,hmean]
        rfl
  change μ {U | (∫ V,f V ∂μ)+t≤f U}≤_
  rw [he]
  have hconst : -t^2/(4*K)= -r*t^2/(12*L^2) := by
    dsimp only [K]
    field_simp
    ring
  simpa only [hconst,r] using hTail

/-- In dimension one the determinant-one group is trivial, so
the entropy premise requires no geometric input. -/
theorem specialUnitaryExpEntropy_card_one (J : Type*) [Fintype J] [DecidableEq J]
    (hJ : Fintype.card J=1) : SpecialUnitaryExpEntropy J := by
  letI : Unique J := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp hJ)
  have hone (U : MatSU J) : U=1 := by
    have hd : ((U.val : MatU J):Matrix J J ℂ).det=1 := U.property
    rw [Matrix.det_unique] at hd
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    rw [Unique.eq_default i,Unique.eq_default j]
    simpa using hd
  intro f hf L hL hlip t ht
  let x := f 1
  have he (U : MatSU J) : f U=x := congrArg f (hone U)
  let ν := specialUnitaryHaar J
  have h1 : (∫ U, Real.exp (t*f U) ∂ν)=Real.exp (t*x) := by
    calc
      _ = ∫ _U : MatSU J, Real.exp (t*x) ∂ν :=
        integral_congr_ae (ae_of_all _ (fun U => by rw [he U]))
      _ = _ := by simp
  have h2 : (∫ U, Real.exp (t*f U)*Real.log (Real.exp (t*f U)) ∂ν)=
      Real.exp (t*x)*Real.log (Real.exp (t*x)) := by
    calc
      _ = ∫ _U : MatSU J, Real.exp (t*x)*Real.log (Real.exp (t*x)) ∂ν :=
        integral_congr_ae (ae_of_all _ (fun U => by rw [he U]))
      _ = _ := by simp
  have hzero : exponentialEntropy ν f t=0 := by
    rw [exponentialEntropy_eq,h1,h2]
    ring
  rw [hzero]
  exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) ProbabilityTheory.mgf_nonneg

#print axioms specialUnitaryExpEntropy_card_one
#print axioms haarOrbitConcentration_of_special_entropy

end
end SeparableVolume
