import NT.QuantumInformation.BellInjection.SphereSymmetries

open MeasureTheory Finset Matrix WithLp
open scoped Classical BigOperators Matrix
namespace FastScramblers
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

def fourthMonomial (i j k l : X) (ξ : ComplexUnitSphere X) : ℂ :=
  sphereCoordinates X ξ i*star (sphereCoordinates X ξ j)*
    (sphereCoordinates X ξ k*star (sphereCoordinates X ξ l))

def haarFourth (i j k l : X) : ℂ :=
  ∫ ξ, fourthMonomial i j k l ξ ∂complexHaarInput X

lemma fourthMonomial_integrable (i j k l : X) :
    Integrable (fourthMonomial i j k l) (complexHaarInput X) :=
  complexHaarInput_twoCopy_integrable X (i,k) (j,l)

def coordinateHit (s a : X) : ℕ := if a=s then 1 else 0

lemma coordinateHit_le_one (s a : X) : coordinateHit s a≤1 := by
  unfold coordinateHit
  split_ifs <;> omega

lemma phasePower (s a : X) :
    (if a=s then Complex.I else 1)=Complex.I^coordinateHit s a := by
  by_cases h : a=s <;> simp [coordinateHit,h]

lemma star_I_eq : star Complex.I=-Complex.I := by simp

lemma fourthMonomial_phase (s i j k l : X) (ξ : ComplexUnitSphere X) :
    fourthMonomial i j k l (sphereEquiv (asRealIsometry X (onePhase s)) ξ) =
      (Complex.I^(coordinateHit s i+coordinateHit s k) *
        (-Complex.I)^(coordinateHit s j+coordinateHit s l))*fourthMonomial i j k l ξ := by
  have hc (a : X) : sphereCoordinates X (sphereEquiv (asRealIsometry X (onePhase s)) ξ) a =
      Complex.I^(coordinateHit s a)*sphereCoordinates X ξ a := by
    change onePhase s ξ.1 a=_
    rw [onePhase_coord,phasePower]
    rfl
  simp only [fourthMonomial,hc,StarMul.star_mul,star_pow,star_I_eq,pow_add]
  ring

lemma imaginary_phase_unequal (p q : ℕ) (hp : p≤2) (hq : q≤2) (h : p≠q) :
    Complex.I^p*(-Complex.I)^q≠1 := by
  intro he
  have hre := congrArg Complex.re he
  interval_cases p <;> interval_cases q <;>
    norm_num [Complex.I_sq,Complex.mul_re,Complex.mul_im] at *

/-- Phase symmetry kills every quartic term with an unmatched
coordinate, including repeated indices. -/
theorem haarFourth_zero_of_imbalance (s i j k l : X)
    (h : coordinateHit s i+coordinateHit s k≠coordinateHit s j+coordinateHit s l) :
    haarFourth i j k l=0 := by
  have he := haar_integral_invariant (onePhase s) (fourthMonomial i j k l)
  simp_rw [fourthMonomial_phase] at he
  let c := Complex.I^(coordinateHit s i+coordinateHit s k)*(-Complex.I)^(coordinateHit s j+coordinateHit s l)
  have hc : c*haarFourth i j k l=haarFourth i j k l :=
    (integral_const_mul c (fourthMonomial i j k l)).symm.trans he
  have h₀ := Nat.add_le_add (coordinateHit_le_one s i) (coordinateHit_le_one s k)
  have h₁ := Nat.add_le_add (coordinateHit_le_one s j) (coordinateHit_le_one s l)
  by_contra hd
  exact imaginary_phase_unequal _ _ h₀ h₁ h
    ((mul_left_inj' hd).mp (hc.trans (one_mul _).symm))

lemma imbalance_of_no_pairing (i j k l : X)
    (h₁ : ¬(i=j ∧ k=l)) (h₂ : ¬(i=l ∧ k=j)) :
    ∃ s,coordinateHit s i+coordinateHit s k≠coordinateHit s j+coordinateHit s l := by
  by_contra! hh
  have hi := hh i
  have hk := hh k
  by_cases hik : i=k
  · subst k
    by_cases hji : j=i <;> by_cases hli : l=i <;>
      simp [coordinateHit,hji,hli] at hi
    exact h₁ ⟨hji.symm,hli.symm⟩
  · by_cases hji : j=i
    · have hli : l≠i := by
        intro hl
        simp [coordinateHit,Ne.symm hik,hji,hl] at hi
      have hlk : l=k := by
        by_contra hn
        simp [coordinateHit,hik,hji,hn] at hk
      exact h₁ ⟨hji.symm,hlk.symm⟩
    · have hli : l=i := by
        by_contra hn
        simp [coordinateHit,Ne.symm hik,hji,hn] at hi
      have hjk : j=k := by
        by_contra hn
        simp [coordinateHit,hik,hli,hn] at hk
      exact h₂ ⟨hli.symm,hjk.symm⟩

theorem haarFourth_zero_of_no_pairing (i j k l : X)
    (h₁ : ¬(i=j ∧ k=l)) (h₂ : ¬(i=l ∧ k=j)) :
    haarFourth i j k l=0 := by
  obtain ⟨s,hs⟩ := imbalance_of_no_pairing i j k l h₁ h₂
  exact haarFourth_zero_of_imbalance s i j k l hs

def haarPair (i k : X) : ℂ := haarFourth i i k k

lemma haarPair_comm (i j : X) : haarPair i j=haarPair j i := by
  unfold haarPair haarFourth
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ξ => by unfold fourthMonomial; ring)

lemma haarFourth_cross (i k : X) : haarFourth i k k i=haarPair i k := by
  unfold haarPair haarFourth
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ξ => by unfold fourthMonomial; ring)

lemma haarFourth_classify (i j k l : X) :
    haarFourth i j k l =
      if i=j ∧ k=l then haarPair i k else if i=l ∧ k=j then haarPair i k else 0 := by
  by_cases h : i=j ∧ k=l
  · obtain ⟨rfl,rfl⟩ := h
    simp [haarPair]
  · rw [if_neg h]
    by_cases h' : i=l ∧ k=j
    · obtain ⟨rfl,rfl⟩ := h'
      simpa only [and_self,if_true] using (haarFourth_cross (X := X) _ _)
    · rw [if_neg h']
      exact haarFourth_zero_of_no_pairing i j k l h h'

lemma haarPair_diagonal_eq (i j : X) : haarPair i i=haarPair j j := by
  let e : X≃X := Equiv.swap i j
  have he := haar_integral_invariant (coordinatePermutation e) (fourthMonomial i i i i)
  have hc (ξ : ComplexUnitSphere X) :
      fourthMonomial i i i i (sphereEquiv (asRealIsometry X (coordinatePermutation e)) ξ)=
        fourthMonomial j j j j ξ := by
    have h : sphereCoordinates X (sphereEquiv (asRealIsometry X (coordinatePermutation e)) ξ) i=
        sphereCoordinates X ξ j := by
      change coordinatePermutation e ξ.1 i=ξ.1 j
      rw [coordinatePermutation_coord]
      dsimp only [e]
      rw [Equiv.swap_apply_left]
    simp only [fourthMonomial,h]
  simp_rw [hc] at he
  exact he.symm

#print axioms haarFourth_zero_of_no_pairing
#print axioms haarPair_diagonal_eq

end
end FastScramblers
