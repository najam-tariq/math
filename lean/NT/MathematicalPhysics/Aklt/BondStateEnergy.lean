import NT.MathematicalPhysics.Aklt.CubeResetEnergy

open Complex Finset Matrix
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

namespace AKLT.LocalAlgebra

open FiniteTensor SpinCasimir

variable {X : Type*} [DecidableEq X]

private theorem maxSpinProjector_swap_blocks {z : ℕ}
    (a b c d : Word (Fin z)) :
    maxSpinProjector (Sum.elim a b) (Sum.elim c d)=
      maxSpinProjector (Sum.elim b a) (Sum.elim d c) := by
  let e : Equiv.Perm (PairSlots z) := Equiv.sumComm _ _
  have ha : (Sum.elim a b) ∘ e = Sum.elim b a := by
    funext i
    cases i <;> rfl
  have hc : (Sum.elim c d) ∘ e = Sum.elim d c := by
    funext i
    cases i <;> rfl
  rw [←ha,←hc]
  simp only [maxSpinProjector,downCount_perm]

/-- The local bond observable is independent of which endpoint is
listed first. This uses permutation invariance of the literal
maximal-spin projector before compression. -/
theorem lift_physicalPair_swap (z : ℕ) (T : Finset X) (u v : T) :
    lift (pairSupport_subset T u v) (physicalPairOn u.val v.val z) =
      lift (pairSupport_subset T v u) (physicalPairOn v.val u.val z) := by
  let x := u.val
  let y := v.val
  let h : pairSupport x y⊆T := pairSupport_subset T u v
  let g : pairSupport y x⊆T := pairSupport_subset T v u
  have he : pairSupport x y=pairSupport y x := by ext t; simp [pairSupport,or_comm]
  have hr : lift h (rawPairOn x y z)=lift g (rawPairOn y x z) := by
    ext a b
    simp only [lift_apply]
    by_cases hh : ∀ t : T, t.val∉pairSupport x y → a t=b t
    · rw [if_pos hh,if_pos (by simpa only [he] using hh)]
      change maxSpinProjector (Sum.elim (a u) (a v)) (Sum.elim (b u) (b v)) =
        maxSpinProjector (Sum.elim (a v) (a u)) (Sum.elim (b v) (b u))
      exact maxSpinProjector_swap_blocks _ _ _ _
    · rw [if_neg hh,if_neg (by simpa only [he] using hh)]
  letI : LinearOrder (Outside (pairSupport x y) T) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  letI : LinearOrder (Outside (pairSupport y x) T) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hp : lift h (physicalPairOn x y z)=lift g (physicalPairOn y x z) := by
    unfold physicalPairOn
    rw [←compressOccupation_lift h,←compressOccupation_lift g,hr]
  exact hp


theorem evalLocal_physicalPair_swap (z : ℕ) (ω : AlgebraicState X (Fin (z+1))) (x y : X) :
    ω.evalLocal (pairSupport x y) (physicalPairOn x y z) =
      ω.evalLocal (pairSupport y x) (physicalPairOn y x z) := by
  let T := pairSupport x y
  let u : T := ⟨x,by simp [T,pairSupport]⟩
  let v : T := ⟨y,by simp [T,pairSupport]⟩
  exact ω.eval_agrees_on_common_region (pairSupport_subset T u v) (pairSupport_subset T v u)
    _ _ (lift_physicalPair_swap z T u v)

theorem evalLocal_physicalPair_nonneg (z : ℕ) (ω : AlgebraicState X (Fin (z+1)))
    (x y : X) (hne : x≠y) :
    0 ≤ ω.evalLocal (pairSupport x y) (physicalPairOn x y z) := by
  let S := pairSupport x y
  let P := physicalPairOn x y z
  let φ := ω.localState S
  letI : Nonempty (Config (Fin (z+1)) S) := ⟨fun _ => 0⟩
  have h := (physicalPairOn_effect x y hne z).1
  have hr := φ.eval_psd_nonneg P h
  have he := φ.expect_adjoint P
  rw [h.isHermitian.eq] at he
  exact Complex.nonneg_iff.mpr ⟨hr,(Complex.conj_eq_iff_im.mp he).symm⟩

#print axioms lift_physicalPair_swap
#print axioms evalLocal_physicalPair_swap
#print axioms evalLocal_physicalPair_nonneg

end AKLT.LocalAlgebra
