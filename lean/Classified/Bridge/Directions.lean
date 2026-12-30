module

public import Bridge.OrbitDifference

/-! Independent root directions paired to the same central root.
A conjugation partner of one direction fixes all other directions. -/
public section
namespace HS.Classified.OrbitDifference
open Finset Function Equiv
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

structure Directions (ι A Z S : Type) [Group A] [Group Z] [Group S] where
  u : ι → A →* S
  v : Z →* S
  commute : Pairwise (fun i j => ∀ x y, Commute (u i x) (u j y))
  mix : ∀ i a z, Commute (u i a) (v z)
  shear : ∀ i a, a ≠ 1 → ∀ z : Z, ∃ g : S,
    g * u i a * g⁻¹ = u i a * v z ∧ ∀ j, j ≠ i → ∀ b, Commute g (u j b)

variable {ι A Z S : Type} [Group A] [Group Z] [Group S] [Fintype ι]

noncomputable def Directions.slice (d : Directions ι A Z S) : Slice (ι → A) Z S where
  u := MonoidHom.noncommPiCoprod d.u d.commute
  v := d.v
  mix x z := by
    rw [MonoidHom.noncommPiCoprod_apply]
    exact (Finset.noncommProd_commute _ _ _ _ (fun i _ => (d.mix i _ _).symm)).symm
  shift x hx z := by
    classical
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 1 := by by_contra! h; exact hx (funext h)
    obtain ⟨g,hg,hg'⟩ := d.shear i (x i) hi z
    let f : ι → S := fun j => d.u j (x j)
    have comm : Pairwise (fun j k => Commute (f j) (f k)) := fun _ _ e => d.commute e _ _
    let R := (univ.erase i).noncommProd f (comm.set_pairwise _)
    have hm : MonoidHom.noncommPiCoprod d.u d.commute x = R * d.u i (x i) := by
      rw [MonoidHom.noncommPiCoprod_apply]
      exact (Finset.noncommProd_erase_mul univ (mem_univ i) f (comm.set_pairwise _)).symm
    have hr : Commute g R := Finset.noncommProd_commute _ _ _ _
      (fun j hj => hg' j (ne_of_mem_erase hj) _)
    refine isConj_iff.mpr ⟨g,?_⟩
    rw [hm,←mul_assoc g,hr.eq,mul_assoc,mul_assoc,←mul_assoc g,hg,mul_assoc]

#print axioms Directions.slice
end HS.Classified.OrbitDifference
