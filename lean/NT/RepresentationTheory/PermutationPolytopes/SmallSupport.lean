import NT.RepresentationTheory.PermutationPolytopes.OrbitCost
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Tactic.FinCases

namespace PermutationPolytope

open scoped BigOperators Matrix

abbrev Binary := Fin 4 → ZMod 2
abbrev Ternary := Fin 2 → ZMod 3
abbrev SmallDual := Binary × Ternary
abbrev SmallIndex := Fin 5 × Fin 2

/-- The exact five odd-parity vectors in the archived degree-60 example. -/
def binaryMark (i : Fin 5) : Binary :=
  (![![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1], ![1,1,1,0]] : Fin 5 → Binary) i

def ternaryMark (i : Fin 2) : Ternary :=
  (![![1,0], ![0,1]] : Fin 2 → Ternary) i

def smallMark (i : SmallIndex) : SmallDual := (binaryMark i.1,ternaryMark i.2)

def binaryAllowed (u : Binary) : Prop := u=0 ∨ ∃ i : Fin 5, u=binaryMark i
def ternaryAllowed (u : Ternary) : Prop := u 0=0 ∨ u 1=0
def smallAllowed (u : SmallDual) : Prop := binaryAllowed u.1 ∧ ternaryAllowed u.2

instance (u : Binary) : Decidable (binaryAllowed u) := by unfold binaryAllowed; infer_instance
instance (u : Ternary) : Decidable (ternaryAllowed u) := by unfold ternaryAllowed; infer_instance
instance (u : SmallDual) : Decidable (smallAllowed u) := by unfold smallAllowed; infer_instance

def smallBlockHom (i : SmallIndex) : ZMod 6 →+ SmallDual where
  toFun r :=
    (fun k => (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) r)*binaryMark i.1 k,
     fun k => (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) r)*ternaryMark i.2 k)
  map_zero' := by ext k <;> simp
  map_add' := by intro x y; ext k <;> simp [add_mul]

theorem smallBlockHom_injective (i : SmallIndex) : Function.Injective (smallBlockHom i) := by
  obtain ⟨a,b⟩ := i
  fin_cases a <;> fin_cases b <;> decide +kernel

@[simp] theorem smallBlockHom_one (i : SmallIndex) : smallBlockHom i 1=smallMark i := by
  rcases i with ⟨i,j⟩
  apply Prod.ext
  · funext k
    change ZMod.castHom _ (ZMod 2) (1:ZMod 6)*binaryMark i k=binaryMark i k
    simp
  · funext k
    change ZMod.castHom _ (ZMod 3) (1:ZMod 6)*ternaryMark j k=ternaryMark j k
    simp

def smallBlock (i : SmallIndex) : AddSubgroup SmallDual := (smallBlockHom i).range

theorem smallBlock_card (i : SmallIndex) : Nat.card (smallBlock i)=6 := by
  rw [show Nat.card (smallBlock i)=Nat.card (ZMod 6) from
    Nat.card_congr (Equiv.ofInjective (smallBlockHom i) (smallBlockHom_injective i)).symm]
  rw [Nat.card_eq_fintype_card,ZMod.card]

/-- The selected set is exactly the union of the ten order-six
subgroups, including the trivial character. -/
theorem smallAllowed_iff_block (v : SmallDual) :
    smallAllowed v ↔ ∃ i : SmallIndex, v∈smallBlock i := by
  have h (w : SmallDual) :
      smallAllowed w ↔ ∃ i : SmallIndex, ∃ r : ZMod 6, smallBlockHom i r=w := by
    revert w
    decide +kernel
  exact h v

private theorem binary_marks_add_obstruction {i j : Fin 5} (h : i≠j) :
    ¬ binaryAllowed (binaryMark i + binaryMark j) := by
  have h' : ∀ i j : Fin 5, i≠j → ¬ binaryAllowed (binaryMark i + binaryMark j) := by
    decide +kernel
  exact h' i j h

private theorem ternary_marks_add_obstruction {i j : Fin 2} (h : i≠j) :
    ¬ ternaryAllowed (ternaryMark i + ternaryMark j) := by
  have h' : ∀ i j : Fin 2, i≠j → ¬ ternaryAllowed (ternaryMark i + ternaryMark j) := by
    decide +kernel
  exact h' i j h

theorem smallMarks_separated (T : AddSubgroup SmallDual) (hT : ∀ v ∈ T, smallAllowed v)
    (i j : SmallIndex) (hi : smallMark i∈T) (hj : smallMark j∈T) : i=j := by
  have hh := hT _ (T.add_mem hi hj)
  apply Prod.ext
  · by_contra he
    exact binary_marks_add_obstruction he hh.1
  · by_contra he
    exact ternary_marks_add_obstruction he hh.2

theorem smallBlock_le_of_mark (T : AddSubgroup SmallDual) (i : SmallIndex)
    (h : smallMark i∈T) : smallBlock i≤T := by
  rintro _ ⟨r,rfl⟩
  have hr : r.val • (1:ZMod 6)=r := by
    rw [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  rw [← hr,map_nsmul,smallBlockHom_one]
  exact T.nsmul_mem h _

theorem smallMarked_orbit_degree {J : Type*} [Fintype J]
    (T : J → AddSubgroup SmallDual)
    (hT : ∀ v, smallAllowed v ↔ ∃ j, v∈T j) :
    60≤∑ j, Nat.card (T j) := by
  have hc (i : SmallIndex) : ∃ j, smallMark i∈T j :=
    (hT _).mp ((smallAllowed_iff_block _).mpr ⟨i,⟨1,smallBlockHom_one i⟩⟩)
  have hs (j : J) (i l : SmallIndex) (hi : smallMark i∈T j) (hl : smallMark l∈T j) :
      i=l :=
    smallMarks_separated (T j) (fun v hv => (hT v).mpr ⟨j,hv⟩) i l hi hl
  have hcost (j : J) (i : SmallIndex) (hi : smallMark i∈T j) : 6≤Nat.card (T j) := by
    rw [← smallBlock_card i]
    exact Nat.card_le_card_of_injective (AddSubgroup.inclusion (smallBlock_le_of_mark _ _ hi))
      (AddSubgroup.inclusion_injective _)
  have hb := marked_support_cost smallMark (fun j => (T j : Set SmallDual))
      (fun j => Nat.card (T j)) 6 hc hs hcost
  simpa only [Fintype.card_prod,Fintype.card_fin] using hb

theorem smallMarked_degree_attained :
    (∑ i : SmallIndex, Nat.card (smallBlock i))=60 := by
  simp [smallBlock_card,Fintype.card_prod]

theorem smallAllowed_card : Fintype.card {v : SmallDual // smallAllowed v}=30 := by
  decide +kernel

#print axioms smallAllowed_iff_block
#print axioms smallMarked_orbit_degree
#print axioms smallMarked_degree_attained
#print axioms smallAllowed_card

end PermutationPolytope
