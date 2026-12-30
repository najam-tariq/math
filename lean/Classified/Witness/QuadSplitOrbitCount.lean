module

public import Witness.QuadWittTrans
public import Witness.QuadOrbitSix

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
open QuadraticMap

namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {K : Type} [Field K]

/-- Transport of an orbit membership along a form-preserving linear equivalence. -/
theorem orbit_transfer {A B : Type} [AddCommGroup A] [Module K A] [Finite A]
    [AddCommGroup B] [Module K B] [Finite B] [Finite K]
    (e : A ≃ₗ[K] B) (qA : QuadraticForm K A) (qB : QuadraticForm K B)
    (he : ∀ x : A, qB (e x) = qA x)
    {WA WA' : Submodule K A}
    (hWB : WA'.map e.toLinearMap ∈ orbitSet qB (WA.map e.toLinearMap)) :
    WA' ∈ orbitSet qA WA := by
  obtain ⟨gB, hgB⟩ := hWB
  let eo : orth qA ≃* orth qB := orthCongr e qA qB he
  let gA : Omega qA := commutatorCongr eo.symm gB
  have hgA_apply : ∀ x : A, (gA.val.val : A →ₗ[K] A) x =
      e.symm ((gB.val.val : B →ₗ[K] B) (e x)) := by
    intro x
    rfl
  refine ⟨gA, ?_⟩
  apply Submodule.ext
  intro y
  constructor
  · intro hy
    have hmem : e y ∈ WA'.map e.toLinearMap := Submodule.mem_map_of_mem hy
    rw [hgB] at hmem
    obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.mp hmem
    obtain ⟨x, hx, hxz⟩ := Submodule.mem_map.mp hz
    refine Submodule.mem_map.mpr ⟨x, hx, ?_⟩
    apply e.injective
    rw [hgA_apply x, e.apply_symm_apply]
    exact hxz.symm ▸ hzy
  · rintro ⟨x, hx, rfl⟩
    have hmem : e ((gA.val.val : A →ₗ[K] A) x) ∈ WA'.map e.toLinearMap := by
      rw [hgB]
      refine Submodule.mem_map.mpr ⟨e x, Submodule.mem_map_of_mem hx, ?_⟩
      rw [hgA_apply x, e.apply_symm_apply]
    obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.mp hmem
    have hzeq : z = (gA.val.val : A →ₗ[K] A) x := e.injective hzy
    exact hzeq ▸ hz

/-- The canonical lift of an orthogonal map of the orthogonal complement of a
hyperbolic pair, as a group homomorphism. -/
noncomputable def liftOrthHom {V : Type} [AddCommGroup V] [Module K V] [Finite K] [Finite V]
    (q : QuadraticForm K V) (hnd : Nondeg q) (H : Submodule K V)
    (hcomp : IsCompl H (perpSub q H)) :
    orth (q.restrict (perpSub q H)) →* orth q where
  toFun k := Classical.choose (lift_restrict_orth q hnd H hcomp k)
  map_one' := by
    let U := perpSub q H
    let e := Submodule.prodEquivOfIsCompl H U hcomp
    obtain ⟨hGH, hGU, _⟩ := Classical.choose_spec (lift_restrict_orth q hnd H hcomp 1)
    apply ortho_ext q
    intro x
    have hx : x = ((e.symm x).1 : V) + ((e.symm x).2 : V) := by
      have hc := Submodule.coe_prodEquivOfIsCompl' H U hcomp (e.symm x)
      rw [show e (e.symm x) = x from e.apply_symm_apply x] at hc
      exact hc
    change ((Classical.choose (lift_restrict_orth q hnd H hcomp 1) : orth q) :
      V →ₗ[K] V) x = x
    rw [hx]
    simp only [map_add]
    have hone : ((1 : orth (q.restrict U)) : U →ₗ[K] U) (e.symm x).2 = (e.symm x).2 := rfl
    rw [hGH (e.symm x).1, hGU (e.symm x).2, hone]
  map_mul' := by
    intro a b
    let U := perpSub q H
    let e := Submodule.prodEquivOfIsCompl H U hcomp
    let Ga := Classical.choose (lift_restrict_orth q hnd H hcomp a)
    let Gb := Classical.choose (lift_restrict_orth q hnd H hcomp b)
    let Gab := Classical.choose (lift_restrict_orth q hnd H hcomp (a * b))
    obtain ⟨hHa, hUa, _⟩ := Classical.choose_spec (lift_restrict_orth q hnd H hcomp a)
    obtain ⟨hHb, hUb, _⟩ := Classical.choose_spec (lift_restrict_orth q hnd H hcomp b)
    obtain ⟨hHab, hUab, _⟩ := Classical.choose_spec (lift_restrict_orth q hnd H hcomp (a * b))
    apply ortho_ext q
    intro x
    have hx : x = ((e.symm x).1 : V) + ((e.symm x).2 : V) := by
      have hc := Submodule.coe_prodEquivOfIsCompl' H U hcomp (e.symm x)
      rw [show e (e.symm x) = x from e.apply_symm_apply x] at hc
      exact hc
    change (Gab : V →ₗ[K] V) x = (Ga : V →ₗ[K] V) ((Gb : V →ₗ[K] V) x)
    rw [hx]
    simp only [map_add]
    rw [hHab (e.symm x).1, hHb (e.symm x).1, hHa (e.symm x).1]
    rw [hUb (e.symm x).2, hUa ((b : U →ₗ[K] U) (e.symm x).2)]
    exact congrArg (fun w : V => ((e.symm x).1 : V) + w) (hUab (e.symm x).2)

#print axioms orbit_transfer
#print axioms liftOrthHom

end
end HS.AlmostSimple.Quadratic
