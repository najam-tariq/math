/- Frozen reference for family 002. Keep separate from the candidate import graph. -/
import NT.RepresentationTheory.SymplecticSaturation.Characters
import NT.RepresentationTheory.SymplecticSaturation.Centralizer

namespace KTSymplectic

/-- Type C₄ witness. The finite-center hypothesis includes every torus
element with semisimple centralizer. For the two tensor products the
published Weyl and Kostant identities are the fields of CharacterData;
all weight, centralizer, coefficient and cardinality arguments are checked. -/
theorem symplectic_saturation_counterexample :
    (dominant lambda ∧ dominant mu ∧ dominant nu) ∧
    (dominant (lambda.times 2) ∧ dominant (mu.times 2) ∧ dominant (nu.times 2)) ∧
    (∀ t, (centralizerCenter t).Finite → witnessCharacter t=1) ∧
    (∀ S : CharacterData mu nu, S.mult lambda=0) ∧
    (∀ S : CharacterData (mu.times 2) (nu.times 2), S.mult (lambda.times 2)=1) := by
  have h₁ : dominant lambda ∧ dominant mu ∧ dominant nu := by unfold dominant; decide
  have h₂ : dominant (lambda.times 2) ∧ dominant (mu.times 2) ∧ dominant (nu.times 2) := by unfold dominant; decide
  refine ⟨h₁,h₂,witness_annihilates,?_,?_⟩
  · intro S
    exact (CharacterData.highest mu nu lambda S h₁.2.2 h₁.1).trans direct_one
  · intro S
    exact (CharacterData.highest _ _ _ S h₂.2.2 h₂.1).trans direct_two

/-- The character-formulation of the printed implication, specialized to
type C₄. Requiring triviality on all finite-center centralizers is at
least as strong as the source's semisimple-centralizer hypothesis. -/
def CharacterSaturation : Prop :=
  ∀ a b c : Weight, dominant a → dominant b → dominant c →
  (∀ t, (centralizerCenter t).Finite → torusCharacter (a+b+c) t=1) →
  (∃ n : ℕ, 0<n ∧ direct (b.times (n:ℤ)) (c.times (n:ℤ)) (a.times (n:ℤ)) ≠ 0) →
  direct b c a ≠ 0

theorem not_character_saturation : ¬CharacterSaturation := by
  intro h
  have hdom := symplectic_saturation_counterexample.1
  apply h lambda mu nu hdom.1 hdom.2.1 hdom.2.2 _ _ direct_one
  · intro t ht
    exact (sum_character_eq t).trans (witness_annihilates t ht)
  · exact ⟨2,by decide,by
      change direct (mu.times 2) (nu.times 2) (lambda.times 2) ≠ 0
      rw [direct_two]
      decide⟩

/-- A positive real scale is allowed in the source provided the scaled
coordinates themselves are weights. -/
def ScaledBy (n : ℝ) (w w' : Weight) : Prop :=
  ∀ i : Idx, (w'.get i : ℝ)=n*(w.get i : ℝ)

theorem scaled_two (w : Weight) : ScaledBy 2 w (w.times 2) := by
  intro i
  fin_cases i <;> simp [V4.get]

/-- The printed implication specialized to the fixed group, written
with the actual centralizer predicate and invariant dimensions as inputs
from the classical theory. -/
def SourceSaturation (semisimpleCentralizer : (Idx → ℂˣ) → Prop)
    (multiplicity : Weight → Weight → Weight → ℤ) : Prop :=
  ∀ a b c : Weight, dominant a → dominant b → dominant c →
  (∀ t, semisimpleCentralizer t → torusCharacter (a+b+c) t=1) →
  (∃ n : ℝ, 0<n ∧ ∃ a' b' c' : Weight, ScaledBy n a a' ∧
    ScaledBy n b b' ∧ ScaledBy n c c' ∧ multiplicity b' c' a' ≠ 0) →
  multiplicity b c a ≠ 0

theorem not_source_saturation
    (sc : (Idx → ℂˣ) → Prop) (multiplicity : Weight → Weight → Weight → ℤ)
    (hCenter : ∀ t, sc t → (centralizerCenter t).Finite)
    (model : ∀ b c, dominant b → dominant c →
      ∃ S : CharacterData b c, ∀ a, multiplicity b c a = S.mult a) :
    ¬SourceSaturation sc multiplicity := by
  intro h
  obtain ⟨hDom,hDom₂,hCenterWitness,hZero,hOne⟩ := symplectic_saturation_counterexample
  obtain ⟨S₁,e₁⟩ := model mu nu hDom.2.1 hDom.2.2
  obtain ⟨S₂,e₂⟩ := model _ _ hDom₂.2.1 hDom₂.2.2
  apply h lambda mu nu hDom.1 hDom.2.1 hDom.2.2 _ _ ((e₁ lambda).trans (hZero S₁))
  · intro t ht
    exact (sum_character_eq t).trans (hCenterWitness t (hCenter t ht))
  · refine ⟨2,by norm_num,_,_,_,scaled_two lambda,scaled_two mu,scaled_two nu,?_⟩
    rw [e₂,hOne S₂]
    decide

#print axioms not_source_saturation

#print axioms not_character_saturation

#print axioms symplectic_saturation_counterexample

end KTSymplectic
