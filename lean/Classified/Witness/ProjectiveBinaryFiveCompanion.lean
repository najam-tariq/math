module

public import Witness.ProjectiveBinaryFiveSeed
public import Witness.ProjectiveCyclicOrbitBasis
public import Mathlib.LinearAlgebra.Determinant

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple

private abbrev K := ZMod 2
private abbrev V := Fin 5 → K
private abbrev Mat := Matrix (Fin 5) (Fin 5) K
private def e (i : Fin 5) : V := Pi.single i 1

def binaryFiveCompanionMat (a : V) : Mat :=
  fun i j => Fin.snoc (α := fun _ => K) (fun k : Fin 4 => e k.succ i) (a i) j

set_option maxRecDepth 20000 in
theorem binaryFive_companion_det : ∀ a : V, (binaryFiveCompanionMat a).det = a 0 := by
  decide +kernel

def binaryFiveCompanion (tail : Fin 4 → K) : BinarySL 5 :=
  ⟨binaryFiveCompanionMat (Fin.cons 1 tail), binaryFive_companion_det _⟩

/-- Every order-31 matrix admits an actual determinant-one companion basis. -/
theorem binaryFive_companion_of_order (g : BinarySL 5) (hg : orderOf g = 31) :
    ∃ (a : Fin 4 → ZMod 2) (t : BinarySL 5), t⁻¹*g*t = binaryFiveCompanion a := by
  have h0 : e 0 ≠ 0 := by decide
  have hdim : Module.finrank K V = 5 := by
    simpa using (Module.finrank_pi (R:=K) (ι:=Fin 5))
  obtain ⟨b,hb⟩ := basis_of_cyclic_orbit (binaryFiveEnd g) (e 0)
    (fun v hv => binaryFive_power_orbit_of_order g hg (e 0) v h0 hv) 5 hdim
  let b₀ := Pi.basisFun K (Fin 5)
  let M : Mat := b₀.toMatrix b
  have hdU : IsUnit M.det := by
    change IsUnit (b₀.toMatrix b).det
    rw [← Module.Basis.det_apply]
    exact b₀.isUnit_det b
  let t : BinarySL 5 := ⟨M,(by decide : ∀ u : K, u≠0 → u=1) _ hdU.ne_zero⟩
  have ht (i : Fin 5) : binaryFiveEnd t (e i) = b i := by
    change M.mulVec (Pi.single i (1:K)) = b i
    rw [Matrix.mulVec_single_one]
    ext j
    simp [M,b₀,Module.Basis.toMatrix_apply,Matrix.col]
  have hstep (i : Fin 4) : binaryFiveEnd g (b i.castSucc) = b i.succ := by
    rw [hb,hb,← Module.End.mul_apply,← pow_succ']
    rfl
  let C := t⁻¹*g*t
  have hshift (i : Fin 4) : binaryFiveEnd C (e i.castSucc) = e i.succ := by
    dsimp only [C]
    rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,ht,hstep,← ht,
      ← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  let a : V := fun j => C.val j 4
  have hC : C.val = binaryFiveCompanionMat a := by
    ext r j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change a r = Fin.snoc (α := fun _ => K)
          (fun k : Fin 4 => e k.succ r) (a r) (Fin.last 4)
      simp only [Fin.snoc_last]
    · have he := congrFun (hshift i) r
      change (C.val.mulVec (Pi.single i.castSucc 1)) r = e i.succ r at he
      rw [Matrix.mulVec_single_one] at he
      simpa [binaryFiveCompanionMat,Matrix.col] using he
  have ha : a 0=1 := (binaryFive_companion_det a).symm.trans
    ((congrArg Matrix.det hC).symm.trans C.prop)
  refine ⟨Fin.tail a,t,Subtype.ext ?_⟩
  change C.val = binaryFiveCompanionMat (Fin.cons 1 (Fin.tail a))
  have htail : Fin.cons (1 : K) (Fin.tail a) = a :=
    (congrArg (fun x : K => Fin.cons x (Fin.tail a)) ha.symm).trans (Fin.cons_self_tail a)
  rw [htail,hC]

#print axioms binaryFive_companion_of_order
end HS.AlmostSimple
