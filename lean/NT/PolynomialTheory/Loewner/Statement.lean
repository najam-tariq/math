import Mathlib

open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder

namespace BBLLoewner

/-- Normalized nonnegative masses on subsets, as in the strongly Rayleigh
order. Keeping the masses gives the finite-dimensional topology for limits. -/
structure SubsetLaw (n : ℕ) where
  mass : Finset (Fin n) → ℝ
  nonnegative : ∀ S, 0 ≤ mass S
  normalized : (∑ S, mass S) = 1

noncomputable def SubsetLaw.genPoly {n : ℕ} (P : SubsetLaw n) : MvPolynomial (Fin n) ℝ :=
  ∑ S, MvPolynomial.C (P.mass S) * ∏ i ∈ S, MvPolynomial.X i

noncomputable def SubsetLaw.generating {n : ℕ} (P : SubsetLaw n) (z : Fin n → ℂ) : ℂ :=
  ∑ S, (P.mass S : ℂ) * ∏ i ∈ S, z i

theorem SubsetLaw.generating_is_evaluation {n : ℕ} (P : SubsetLaw n) (z : Fin n → ℂ) :
    MvPolynomial.eval₂ Complex.ofRealHom z P.genPoly = P.generating z := by
  simp [SubsetLaw.genPoly,SubsetLaw.generating]

def Upper {n : ℕ} (z : Fin n → ℂ) : Prop := ∀ i, 0 < (z i).im

def StronglyRayleigh {n : ℕ} (P : SubsetLaw n) : Prop :=
  ∀ z, Upper z → P.generating z ≠ 0

abbrev SR (n : ℕ) := {P : SubsetLaw n // StronglyRayleigh P}

/-- Proper position via the equivalent real stability condition (2) in
Borcea–Brändén–Liggett Theorem 4.11. -/
def ProperPosition {n : ℕ} (P Q : SR n) : Prop :=
  ∀ z, Upper z → ∀ w : ℂ, 0 < w.im → Q.val.generating z + w * P.val.generating z ≠ 0

/-- Definition 4.1: first allow finite chains, then take limits of the
endpoints of such chains within the strongly Rayleigh laws. -/
def DeterminantalOrder {n : ℕ} (P Q : SR n) : Prop :=
  ∃ a b : ℕ → SR n,
    Tendsto (fun k => (a k).val.mass) atTop (𝓝 P.val.mass) ∧
    Tendsto (fun k => (b k).val.mass) atTop (𝓝 Q.val.mass) ∧
    ∀ k, Relation.ReflTransGen ProperPosition (a k) (b k)

theorem order_of_proper {n : ℕ} {P Q : SR n} (h : ProperPosition P Q) :
    DeterminantalOrder P Q := by
  exact ⟨fun _ => P,fun _ => Q,tendsto_const_nhds,tendsto_const_nhds,
    fun _ => Relation.ReflTransGen.single h⟩

noncomputable def determinantGenerating {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) : ℂ :=
  (1+M*Matrix.diagonal z).det / (1+M).det

def Represents {n : ℕ} (P : SR n) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ z, P.val.generating z = determinantGenerating M z

/-- Question 4.1: the order on the normalized determinants should imply
Loewner order on the given positive semidefinite representatives. -/
def Question41 : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (P Q : SR n),
    A.PosSemidef → B.PosSemidef → Represents P A → Represents Q B →
    DeterminantalOrder P Q → A ≤ B

end BBLLoewner
