module

public import Witness.ProjectiveAction
public import Witness.ProjectiveOrders
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.GroupAction.Quotient

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped LinearAlgebra.Projectivization MatrixGroups BigOperators

namespace HS.AlmostSimple

abbrev SLThreeThree := SL(3,ZMod 3)
private abbrev K := ZMod 3
private abbrev V := Fin 3 → K

private def detMap : GL (Fin 3) K →* Kˣ := GeneralLinearGroup.det

private theorem detMap_onto : Function.Surjective detMap := by
  intro u
  let m : Matrix (Fin 3) (Fin 3) K := !![(u:K),0,0;0,1,0;0,0,1]
  have hd : m.det = (u:K) := by simp [m, Matrix.det_fin_three]
  refine ⟨GeneralLinearGroup.mkOfDetNeZero m (hd.symm ▸ u.ne_zero),?_⟩
  exact Units.ext hd

private def equivDetKer : SLThreeThree ≃ detMap.ker where
  toFun g := ⟨SpecialLinearGroup.toGL g, Units.ext g.prop⟩
  invFun g := ⟨g.1.val, congrArg Units.val g.property⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Units.ext rfl)

theorem slThreeThree_card : Nat.card SLThreeThree = 5616 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup detMap.ker
  have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective detMap detMap_onto).toEquiv
  have hK : Nat.card K = 3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hGL : Nat.card (GL (Fin 3) K) = 11232 := by
    rw [Matrix.card_GL_field]
    decide +kernel
  rw [hq,Nat.card_units,hK,← Nat.card_congr equivDetKer,hGL] at h
  omega

theorem slThreeThree_center : Subgroup.center SLThreeThree = ⊥ := by
  apply bot_unique
  intro g hg
  obtain ⟨a,ha,he⟩ := SpecialLinearGroup.mem_center_iff.mp hg
  have ha' := (by decide +kernel : ∀ a : K, a^3=1 → a=1) a ha
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  rw [← he,ha']
  exact map_one (Matrix.scalar (Fin 3))

def pslThreeThreeEquivSL : PSL(3,K) ≃* SLThreeThree := by
  unfold Matrix.ProjectiveSpecialLinearGroup
  exact (QuotientGroup.quotientMulEquivOfEq slThreeThree_center).trans QuotientGroup.quotientBot

theorem pslThreeThree_card : Nat.card (PSL(3,K)) = 5616 :=
  (Nat.card_congr pslThreeThreeEquivSL.toEquiv).trans slThreeThree_card

abbrev ThreeThreePoint := ℙ K V

theorem threeThreePoint_card : Nat.card ThreeThreePoint = 13 := by
  rw [Projectivization.card'' K V, Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card (α := K), ZMod.card]
  decide

local instance : MulAction SLThreeThree ThreeThreePoint :=
  MulAction.compHom _ specialLinearProjective

private def basisVector (i : Fin 3) : V := Pi.single i 1

private theorem basisVector_ne_zero (i : Fin 3) : basisVector i ≠ 0 := by
  intro h
  have he : (1 : K) = 0 := by simpa [basisVector] using congrFun h i
  exact one_ne_zero he

private def firstPoint : ThreeThreePoint :=
  Projectivization.mk K (basisVector 0) (basisVector_ne_zero 0)

private def extendColumn (v : V) (i j : Fin 3) (a : K) : Matrix (Fin 3) (Fin 3) K :=
  fun x y => ![v x, basisVector i x, a * basisVector j x] y

/-- Complete any nonzero first column by two scaled coordinate columns. -/
private theorem extendColumn_exists :
    ∀ v : V, v ≠ 0 → ∃ (i j : Fin 3) (a : K), (extendColumn v i j a).det = 1 := by
  decide +kernel

private theorem firstPoint_moves (p : ThreeThreePoint) : ∃ g : SLThreeThree, g • firstPoint = p := by
  induction p using Projectivization.ind with
  | h v hv =>
    obtain ⟨i,j,a,hd⟩ := extendColumn_exists v hv
    let g : SLThreeThree := ⟨extendColumn v i j a,hd⟩
    refine ⟨g,?_⟩
    change projectivePerm (SpecialLinearGroup.toLin' g) (Projectivization.mk K _ _) = _
    rw [projectivePerm_mk]
    have he : SpecialLinearGroup.toLin' g (basisVector 0) = v := by
      change (extendColumn v i j a).mulVec (Pi.single 0 1) = v
      rw [Matrix.mulVec_single_one]
      rfl
    congr 1

private theorem slThreeThree_pretransitive : MulAction.IsPretransitive SLThreeThree ThreeThreePoint where
  exists_smul_eq p q := by
    obtain ⟨g,hg⟩ := firstPoint_moves p
    obtain ⟨h,hh⟩ := firstPoint_moves q
    exact ⟨h*g⁻¹, by rw [SemigroupAction.mul_smul,← hg,inv_smul_smul,hh]⟩

/-- The prime-degree faithful action forces every nontrivial normal subgroup
to have order divisible by thirteen. -/
theorem slThreeThree_thirteen_dvd_card_normal (N : Subgroup SLThreeThree) [N.Normal] (hN : N ≠ ⊥) :
    13 ∣ Nat.card N := by
  classical
  letI := slThreeThree_pretransitive
  letI : MulAction.IsPreprimitive SLThreeThree ThreeThreePoint :=
    MulAction.IsPreprimitive.of_prime_card (threeThreePoint_card ▸ (by decide : Nat.Prime 13))
  have hfix : MulAction.fixedPoints N ThreeThreePoint ≠ Set.univ := by
    intro h
    apply hN
    apply bot_unique
    intro g hg
    have he : specialLinearProjective g = 1 := Equiv.ext fun p => by
      have hp : p ∈ MulAction.fixedPoints N ThreeThreePoint := h ▸ Set.mem_univ _
      exact hp ⟨g,hg⟩
    have hz : g ∈ (specialLinearProjective (K:=K) (n:=Fin 3)).ker := he
    rwa [specialLinearProjective_ker,slThreeThree_center] at hz
  letI : MulAction.IsPretransitive N ThreeThreePoint :=
    MulAction.IsQuasiPreprimitive.isPretransitive_of_normal hfix
  let e : MulAction.orbit N firstPoint ≃ ThreeThreePoint :=
    ⟨Subtype.val, fun p => ⟨p,MulAction.exists_smul_eq N firstPoint p⟩, fun _ => rfl, fun _ => rfl⟩
  letI := Fintype.ofFinite N
  letI := Fintype.ofFinite (MulAction.orbit N firstPoint)
  letI := Fintype.ofFinite (MulAction.stabilizer N firstPoint)
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group N firstPoint
  simp only [← Nat.card_eq_fintype_card] at h
  rw [Nat.card_congr e,threeThreePoint_card] at h
  exact ⟨_,h.symm⟩

#print axioms pslThreeThree_card
#print axioms slThreeThree_thirteen_dvd_card_normal

end HS.AlmostSimple
