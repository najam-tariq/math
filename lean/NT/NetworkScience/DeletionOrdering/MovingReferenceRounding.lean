import NT.NetworkScience.DeletionOrdering.IncidenceCardinality
import NT.NetworkScience.DeletionOrdering.Tables

open Finset
open scoped BigOperators Classical
namespace Newman
noncomputable section
namespace Match

variable {A I : Type*} [Fintype A] [Fintype I] [LinearOrder I]

/-- The row sums, symmetry, and even diagonal conditions are sufficient
to realize a table with the prescribed labeled color populations. -/
def fullOfTableConstraints (color : A→I) (M : I→I→ℕ)
    (hr : ∀ i,Fintype.card (Row color i)=∑ j,M i j)
    (hs : ∀ i j,M i j=M j i) (he : ∀ i,M i i%2=0) : Full color M := by
  let r : Route color M := fun i => Buckets.assignmentOfLabeling (fun j => Fin (M i j))
    (Fintype.equivOfCardEq (by rw [Fintype.card_sigma]; simpa only [Fintype.card_fin] using hr i))
  let c : Connections r :=
    ⟨fun i => bareOfEven (m := M i i/2) (by
      rw [cell_card]; have h := he i; omega),
      fun z => Fintype.equivOfCardEq (by simp only [cell_card]; exact hs _ _)⟩
  exact c.toFull

end Match

namespace Pairing

open Match

variable {A : Type*} [Fintype A]

/-- One unit of parity correction may be routed from each of the first
two rows to the third. The total parity then also fixes the third row. -/
def roundTable (m : Type3→ℕ) (b01 b02 b12 : ℕ) : Type3→Type3→ℕ :=
  let z02 := b02+(m 0-b01-b02)%2
  let z12 := b12+(m 1-b01-b12)%2
  ![![m 0-b01-z02,b01,z02],
    ![b01,m 1-b01-z12,z12],
    ![z02,z12,m 2-z02-z12]]

lemma roundTable_symm (m : Type3→ℕ) (b01 b02 b12 : ℕ) (i j : Type3) :
    roundTable m b01 b02 b12 i j=roundTable m b01 b02 b12 j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma roundTable_rows (m : Type3→ℕ) (b01 b02 b12 : ℕ)
    (h0 : b01+b02≤ m 0) (h1 : b01+b12≤ m 1) (h2 : b02+b12+2≤ m 2) (i : Type3) :
    ∑ j,roundTable m b01 b02 b12 i j=m i := by
  let z02 := b02+(m 0-b01-b02)%2
  let z12 := b12+(m 1-b01-b12)%2
  rw [Fin.sum_univ_three]
  fin_cases i
  · change m 0-b01-z02+b01+z02=m 0
    dsimp [z02]
    omega
  · change b01+(m 1-b01-z12)+z12=m 1
    dsimp [z12]
    omega
  · change z02+z12+(m 2-z02-z12)=m 2
    dsimp [z02,z12]
    omega

lemma roundTable_diagonal (m : Type3→ℕ) (b01 b02 b12 : ℕ)
    (h0 : b01+b02≤ m 0) (h1 : b01+b12≤ m 1) (h2 : b02+b12+2≤ m 2)
    (hEven : (m 0+m 1+m 2)%2=0) (i : Type3) :
    roundTable m b01 b02 b12 i i%2=0 := by
  let z02 := b02+(m 0-b01-b02)%2
  let z12 := b12+(m 1-b01-b12)%2
  fin_cases i
  · change (m 0-b01-z02)%2=0
    dsimp [z02]
    omega
  · change (m 1-b01-z12)%2=0
    dsimp [z12]
    omega
  · change (m 2-z02-z12)%2=0
    dsimp [z02,z12]
    omega

/-- The corrected finite table is realized by a full involution on the
actual stubs, including all prescribed margins and pairing parity. -/
def realizeRoundTable (color : A→Type3) (b01 b02 b12 : ℕ)
    (h0 : b01+b02≤Fintype.card (Row color 0))
    (h1 : b01+b12≤Fintype.card (Row color 1))
    (h2 : b02+b12+2≤Fintype.card (Row color 2))
    (hEven : Fintype.card A%2=0) :
    Full color (roundTable (fun i => Fintype.card (Row color i)) b01 b02 b12) := by
  let m (i : Type3) := Fintype.card (Row color i)
  have h : m 0+m 1+m 2=Fintype.card A := by
    rw [← Fin.sum_univ_three]
    exact Fintype.card_sigma.symm.trans (Fintype.card_congr (Equiv.sigmaFiberEquiv color))
  refine fullOfTableConstraints color _ (fun i => (roundTable_rows m b01 b02 b12 h0 h1 h2 i).symm)
    (roundTable_symm m b01 b02 b12) (roundTable_diagonal m b01 b02 b12 h0 h1 h2 ?_)
  rwa [h]

#print axioms realizeRoundTable

end Pairing
end
end Newman
