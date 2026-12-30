import NT.MathematicalPhysics.Aklt.OccupationLocality
import NT.MathematicalPhysics.Aklt.CubeAlgebraicRestriction

open Complex Finset Matrix
open scoped BigOperators Matrix ComplexOrder

namespace AKLT.LocalAlgebra

open FiniteTensor SpinCasimir ManySite

variable {X : Type*} [DecidableEq X]

abbrev pairSupport (x y : X) : Finset X := {x,y}

/-- The raw maximal-spin projector on exactly its two indicated
physical sites; the displayed orientation chooses the two blocks
in the computational basis. -/
noncomputable def rawPairOn (x y : X) (z : ℕ) : LocalMatrix (Word (Fin z)) (pairSupport x y) :=
  fun a b => maxSpinProjector
    (Sum.elim (a ⟨x,by simp [pairSupport]⟩) (a ⟨y,by simp [pairSupport]⟩))
    (Sum.elim (b ⟨x,by simp [pairSupport]⟩) (b ⟨y,by simp [pairSupport]⟩))

noncomputable def physicalPairOn (x y : X) (z : ℕ) :
    LocalMatrix (Fin (z+1)) (pairSupport x y) :=
  compressOccupation (V:=↥(pairSupport x y)) (z:=z) (rawPairOn x y z)

theorem pairSupport_subset (T : Finset X) (a b : T) : pairSupport a.val b.val ⊆ T := by
  intro k hk
  simp only [pairSupport,mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact a.property
  · exact b.property

/-- The raw full-tensor projector is the identity lift of the actual
two-site projector, with no hidden change of spectator convention. -/
theorem fullBondMatrix_eq_lift_pair (T : Finset X) (e : Bond (↥T)) (z : ℕ) :
    fullBondMatrix e z =
      lift (pairSupport_subset T e.lo e.hi) (rawPairOn e.lo.val e.hi.val z) := by
  classical
  ext a b
  rw [lift_apply]
  have he : FiniteTensor.outside e a=FiniteTensor.outside e b ↔
      ∀ k : T, k.val∉pairSupport e.lo.val e.hi.val → a k=b k := by
    constructor
    · intro hh k hk
      have hl : k≠e.lo := fun h => hk (by simp [h,pairSupport])
      have hh' : k≠e.hi := fun h => hk (by simp [h,pairSupport])
      exact congrFun hh ⟨k,hl,hh'⟩
    · intro hh
      funext k
      apply hh k.val
      simp only [pairSupport,mem_insert,mem_singleton,not_or]
      exact ⟨fun he => k.property.1 (Subtype.ext he),fun he => k.property.2 (Subtype.ext he)⟩
  by_cases ho : FiniteTensor.outside e a=FiniteTensor.outside e b
  · rw [if_pos (he.mp ho)]
    simp only [fullBondMatrix,ho,if_true]
    rfl
  · rw [if_neg (fun hx => ho (he.mpr hx))]
    simp only [fullBondMatrix,ho,if_false]

@[implicit_reducible] private noncomputable def outsideOrder (S T : Finset X) : LinearOrder (Outside S T) :=
  LinearOrder.lift' (Fintype.equivFin (Outside S T)) (Fintype.equivFin (Outside S T)).injective

/-- The local physical spin projector and the actual compressed
full-region projector are the same observable in the local algebra. -/
theorem compressBond_eq_lift_pair (T : Finset X) (e : Bond (↥T)) (z : ℕ) :
    compressOccupation (fullBondMatrix e z) =
      lift (pairSupport_subset T e.lo e.hi) (physicalPairOn e.lo.val e.hi.val z) := by
  letI := outsideOrder (pairSupport e.lo.val e.hi.val) T
  rw [fullBondMatrix_eq_lift_pair]
  exact compressOccupation_lift (pairSupport_subset T e.lo e.hi) z (rawPairOn e.lo.val e.hi.val z)

theorem compressOccupation_sum {V J : Type*} [Fintype V] [LinearOrder V] {z : ℕ}
    (s : Finset J) (A : J → Matrix (RawWord V z) (RawWord V z) ℂ) :
    compressOccupation (∑ j∈s, A j) = ∑ j∈s, compressOccupation (A j) := by
  unfold compressOccupation
  rw [Matrix.mul_sum,Matrix.sum_mul]

theorem physicalHamiltonian_eq_sum_local (T : Finset X) (E : Finset (Bond (↥T))) (z : ℕ) :
    compressOccupation (finiteHamiltonian E z) =
      ∑ e∈E, lift (pairSupport_subset T e.lo e.hi) (physicalPairOn e.lo.val e.hi.val z) := by
  rw [finiteHamiltonian,compressOccupation_sum]
  exact sum_congr rfl (fun e _ => compressBond_eq_lift_pair T e z)

theorem AlgebraicState.evalLocal_lift {K : Type*} [DecidableEq K] [Fintype K]
    (ω : AlgebraicState X K) {S T : Finset X} (h : S⊆T) (A : LocalMatrix K S) :
    ω.evalLocal T (lift h A)=ω.evalLocal S A := ω.compatible h A

theorem AlgebraicState.evalLocal_sum {K J : Type*} [DecidableEq K] [Fintype K]
    (ω : AlgebraicState X K) (T : Finset X) (s : Finset J) (A : J → LocalMatrix K T) :
    ω.evalLocal T (∑ j∈s, A j)=∑ j∈s, ω.evalLocal T (A j) := by
  unfold AlgebraicState.evalLocal
  exact map_sum _ _ _

theorem state_physicalHamiltonian_eq_sum_local (T : Finset X) (E : Finset (Bond (↥T))) (z : ℕ)
    (ω : AlgebraicState X (Fin (z+1))) :
    ω.evalLocal T (compressOccupation (finiteHamiltonian E z)) =
      ∑ e∈E, ω.evalLocal (pairSupport e.lo.val e.hi.val) (physicalPairOn e.lo.val e.hi.val z) := by
  rw [physicalHamiltonian_eq_sum_local,ω.evalLocal_sum]
  exact sum_congr rfl (fun e _ => ω.evalLocal_lift _ _)

#print axioms fullBondMatrix_eq_lift_pair
#print axioms compressBond_eq_lift_pair
#print axioms state_physicalHamiltonian_eq_sum_local

end AKLT.LocalAlgebra
