import NT.DiscreteGeometry.MixedPackings.PeriodicProjection
import NT.DiscreteGeometry.MixedPackings.FiniteRigidity

namespace TSStack
noncomputable section

/-- The three axial projections on a generated periodic horizontal
quotient are all constant under the axial and mixed root equations. -/
theorem periodic_projections_constant {G : Type*} [AddCommGroup G]
    (p : Fin 3 → G) (a : Fin 3 → G → ℝ)
    (period : ∀ i, ∃ n : ℕ, 0<n ∧ n • p i = 0)
    (generation : ∀ x : G, ∃ k : Fin 3 → ℤ, x=k 0 • p 0+k 1 • p 1+k 2 • p 2)
    (axial : ∀ i x, a i (x+p i)=a i x)
    (mixed : ∀ i j, i≠j → ∀ x,
      a i (x+(p i-p j))-a j (x+(p i-p j))=a i x-a j x) :
    ∀ i x, a i x=a i 0 := by
  intro i
  have hi (j : Fin 3) : ∀ x, a i (x+p j)=a i x := by
    by_cases h : i=j
    · subst j
      exact axial i
    · obtain ⟨n,hn,hp⟩ := period i
      exact (mixed_bar_projection (a i) (a j) (p i) (p j) hn hp (axial i) (axial j)
        (mixed i j h)).2
  let H : AddSubgroup G := {
    carrier := {g | ∀ x, a i (x+g)=a i x}
    zero_mem' := by intro x; rw [add_zero]
    add_mem' := by
      intro u v hu hv x
      rw [← add_assoc,show a i ((x+u)+v)=a i (x+u) from hv _, hu x]
    neg_mem' := by
      intro u hu x
      have hx := hu (x+ -u)
      rw [add_assoc,neg_add_cancel,add_zero] at hx
      exact hx.symm }
  have hp (j : Fin 3) : p j ∈ H := hi j
  intro x
  obtain ⟨k,rfl⟩ := generation x
  have h : k 0 • p 0+k 1 • p 1+k 2 • p 2∈H :=
    H.add_mem (H.add_mem (H.zsmul_mem (hp 0) _) (H.zsmul_mem (hp 1) _)) (H.zsmul_mem (hp 2) _)
  have hh := h 0
  rwa [zero_add] at hh

def rootBasis (j : Fin 3) : Z3 := basisVector (e j)

theorem rootBasis_zero : rootBasis 0 = ![1,1,0] := by
  funext i
  fin_cases i <;> decide

theorem rootBasis_one : rootBasis 1 = ![1,0,1] := by
  funext i
  fin_cases i <;> decide

theorem rootBasis_two : rootBasis 2 = ![0,1,1] := by
  funext i
  fin_cases i <;> decide

/-- Kernel-checked horizontal rigidity of a generated finite-period
quotient, once the horizontal bar constraints have become equalities.
Every basis direction may have its own period. -/
theorem periodic_horizontal_constant {G : Type*} [AddCommGroup G]
    (p : Fin 3 → G) (u : G → R3)
    (period : ∀ i, ∃ n : ℕ, 0<n ∧ n • p i=0)
    (generation : ∀ x : G, ∃ k : Fin 3 → ℤ, x=k 0 • p 0+k 1 • p 1+k 2 • p 2)
    (axial : ∀ i x, dot3 (asReal (rootBasis i)) (u (x+p i)-u x)=0)
    (mixed : ∀ i j, i≠j → ∀ x,
      dot3 (asReal (rootBasis i-rootBasis j)) (u (x+(p i-p j))-u x)=0) :
    ∀ x, u x=u 0 := by
  let a (i : Fin 3) (x : G) := dot3 (asReal (rootBasis i)) (u x)
  have hAx (i : Fin 3) (x : G) : a i (x+p i)=a i x := by
    have h := axial i x
    rw [dot3_sub_right] at h
    exact sub_eq_zero.mp h
  have hLin (v w : Z3) (y : R3) :
      dot3 (asReal (v-w)) y=dot3 (asReal v) y-dot3 (asReal w) y := by
    simp [dot3,asReal,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  have hMx (i j : Fin 3) (hne : i≠j) (x : G) :
      a i (x+(p i-p j))-a j (x+(p i-p j))=a i x-a j x := by
    have h := mixed i j hne x
    rw [hLin,dot3_sub_right,dot3_sub_right] at h
    change a i (x+(p i-p j))-a i x-(a j (x+(p i-p j))-a j x)=0 at h
    linarith only [h]
  have h := periodic_projections_constant p a period generation hAx hMx
  intro x
  have h₀ := h 0 x
  have h₁ := h 1 x
  have h₂ := h 2 x
  dsimp only [a] at h₀ h₁ h₂
  rw [rootBasis_zero] at h₀
  rw [rootBasis_one] at h₁
  rw [rootBasis_two] at h₂
  simp only [dot3_vec,Int.cast_one,Int.cast_zero,one_mul,zero_mul,add_zero,zero_add] at h₀ h₁ h₂
  funext i
  fin_cases i
  · change u x 0=u 0 0; linarith only [h₀,h₁,h₂]
  · change u x 1=u 0 1; linarith only [h₀,h₁,h₂]
  · change u x 2=u 0 2; linarith only [h₀,h₁,h₂]

#print axioms periodic_horizontal_constant

end
end TSStack
