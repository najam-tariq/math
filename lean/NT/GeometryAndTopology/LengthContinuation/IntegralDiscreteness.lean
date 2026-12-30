import NT.GeometryAndTopology.LengthContinuation.CoverBridge

namespace FGLength

open Matrix Set
open scoped MatrixGroups

noncomputable section

abbrev RealM2 := Matrix (Fin 2) (Fin 2) ℝ

def identityBox : Set RealM2 :=
  {A | ∀ i j, |A i j - (1:RealM2) i j| < (1/2:ℝ)}

theorem open_identityBox : IsOpen identityBox := by
  have he : identityBox =
      ⋂ i : Fin 2, ⋂ j : Fin 2, {A : RealM2 | |A i j - (1:RealM2) i j| < (1/2:ℝ)} := by
    ext A
    simp [identityBox]
  rw [he]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  apply isOpen_lt
  · fun_prop
  · exact continuous_const

theorem identityBox_one : (1:RealM2) ∈ identityBox := by
  intro i j
  norm_num

theorem integral_in_identityBox (g : SLZ) (hg : (realify g).val ∈ identityBox) :
    g=1 := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  have hh := (hg i j).trans (by norm_num : (1/2:ℝ)<1)
  have h1 : ((realify (1:SLZ)).val i j)=(1:RealM2) i j := by rw [map_one]; rfl
  rw [←h1] at hh
  have hval : (realify g).val i j = ((g.val i j:ℤ):ℝ) := rfl
  have honeval : (realify (1:SLZ)).val i j = (((1:SLZ).val i j:ℤ):ℝ) := rfl
  rw [hval,honeval] at hh
  have hcast := hh
  have hz : |g.val i j-(1:SLZ).val i j|<1 := by exact_mod_cast hcast
  have hb := abs_lt.mp hz
  omega

/-- An explicit open matrix neighborhood isolates the identity in the real
integral matrix group supplying the starting representation. -/
theorem integral_real_identity_isolated :
    IsOpen identityBox ∧ (1:RealM2) ∈ identityBox ∧
      ∀ g : SLZ, (realify g).val ∈ identityBox → g=1 :=
  ⟨open_identityBox,identityBox_one,integral_in_identityBox⟩

#print axioms integral_real_identity_isolated

end
end FGLength
