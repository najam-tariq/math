module

public import Witness.QuadParabolicIndex
public import Witness.QuadOuterAniso

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Finite K] [Finite W]
variable (q : QuadraticForm K W)

/-- Adding one hyperbolic plane does not increase the index of the derived
orthogonal group, once the residual form splits off two hyperbolic planes. -/
theorem omega_index_plane_le (hr : Regular q) (ht : Nonempty (Singular q))
    (hTwo : TwoPairs q) :
    (Omega (plane q)).index ≤ (Omega q).index := by
  letI : MulAction (Omega (plane q)) (PlaneSpace K W) :=
    { smul := fun g x => g.val.val x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  let x0 : PlaneSpace K W := left K W
  have hx0 : plane q x0 = 0 := left_zero q
  have hx0nz : x0 ≠ 0 := fun e => one_ne_zero (α := K) (congrArg Prod.fst e)
  have horbit : ∀ x : PlaneSpace K W,
      x ∈ MulAction.orbit (Omega (plane q)) x0 ↔ plane q x = 0 ∧ x ≠ 0 := by
    intro x
    constructor
    · rintro ⟨g, hg⟩
      rw [← hg]
      constructor
      · exact (g.val.property x0).trans hx0
      · intro e
        exact hx0nz (g.val.val.map_eq_zero_iff.mp e)
    · rintro ⟨hx, hxnz⟩
      exact derived_transitive q hr ht hx0 hx0nz hx hxnz
  let Stab : Subgroup (Omega (plane q)) := MulAction.stabilizer (Omega (plane q)) x0
  have horbit_card : Nat.card (MulAction.orbit (Omega (plane q)) x0) =
      Nat.card (Singular (plane q)) := by
    refine Nat.card_congr ?_
    exact Equiv.subtypeEquiv (Equiv.refl (PlaneSpace K W)) (fun x => horbit x)
  have hΩcard : Nat.card (Omega (plane q)) =
      Nat.card (Singular (plane q)) * Nat.card Stab := by
    have h2 : Stab.index = Nat.card (Singular (plane q)) := by
      rw [show Stab.index = Nat.card (Omega (plane q) ⧸ Stab) from rfl]
      rw [← Nat.card_congr
        (MulAction.orbitEquivQuotientStabilizer (Omega (plane q)) x0)]
      exact horbit_card
    calc Nat.card (Omega (plane q)) = Stab.index * Nat.card Stab :=
          Stab.index_mul_card.symm
      _ = Nat.card (Singular (plane q)) * Nat.card Stab := by rw [h2]
  let U := transG q hTwo
  let L := liftG q
  have hU : U ≤ Stab := by
    rintro g ⟨x, rfl⟩
    show (translation q hTwo x) • x0 = x0
    exact push_left q x.toAdd
  have hL : L ≤ Stab := by
    rintro g ⟨k, rfl⟩
    show (liftOmega q k) • x0 = x0
    exact liftOmega_left q k
  have hprod : Nat.card W * Nat.card (Omega q) ≤ Nat.card Stab := by
    let f : U × L → Stab := fun p =>
      ⟨(p.1 : Omega (plane q)) * (p.2 : Omega (plane q)),
        Stab.mul_mem (hU p.1.property) (hL p.2.property)⟩
    have hf : Function.Injective f := by
      rintro ⟨u1, l1⟩ ⟨u2, l2⟩ he
      have heq : (u1 : Omega (plane q)) * l1 = (u2 : Omega (plane q)) * l2 :=
        congrArg Subtype.val he
      have hul : (u1 : Omega (plane q))⁻¹ * (u2 : Omega (plane q)) =
          (l1 : Omega (plane q)) * (l2 : Omega (plane q))⁻¹ := by
        have hh := congrArg (fun z : Omega (plane q) =>
          (u1 : Omega (plane q))⁻¹ * z * (l2 : Omega (plane q))⁻¹) heq
        simpa [mul_assoc] using hh.symm
      have hmemU : (u1 : Omega (plane q))⁻¹ * (u2 : Omega (plane q)) ∈ U :=
        U.mul_mem (U.inv_mem u1.property) u2.property
      have hmemL : (u1 : Omega (plane q))⁻¹ * (u2 : Omega (plane q)) ∈ L := by
        rw [hul]
        exact L.mul_mem l1.property (L.inv_mem l2.property)
      have hbot := transG_inf_liftG q hTwo
      have h1 : (u1 : Omega (plane q))⁻¹ * (u2 : Omega (plane q)) ∈ U ⊓ L :=
        ⟨hmemU, hmemL⟩
      rw [hbot] at h1
      have h1' : (u1 : Omega (plane q))⁻¹ * (u2 : Omega (plane q)) = 1 :=
        Subgroup.mem_bot.mp h1
      have hu : u2 = u1 := by
        have hh := congrArg (fun z : Omega (plane q) =>
          (u1 : Omega (plane q)) * z) h1'
        simpa [mul_assoc] using hh
      have hl : l1 = l2 := by
        have h2 : (l1 : Omega (plane q)) * (l2 : Omega (plane q))⁻¹ = 1 := by
          rw [← hul, h1']
        have hh := congrArg (fun z : Omega (plane q) => z * (l2 : Omega (plane q))) h2
        simpa [mul_assoc] using hh
      exact Prod.ext hu.symm hl
    have hle := Nat.card_le_card_of_injective f hf
    have hUc : Nat.card U = Nat.card W := by
      rw [← Nat.card_congr (transEquiv q hTwo).toEquiv]
      exact Nat.card_congr
        { toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd,
          left_inv := fun x => by cases x; rfl, right_inv := fun x => rfl }
    have hLc : Nat.card L = Nat.card (Omega q) := by
      rw [← Nat.card_congr (liftEquiv q).toEquiv]
    rw [Nat.card_prod, hUc, hLc] at hle
    exact hle
  have hs : 0 < Nat.card (Singular (plane q)) := by
    haveI : Nonempty (Singular (plane q)) :=
      ⟨⟨left K W, left_zero q, hx0nz⟩⟩
    exact Nat.card_pos
  have hw : 0 < Nat.card W := by
    haveI : Nonempty W := ⟨0⟩
    exact Nat.card_pos
  have hm : 0 < Nat.card (Omega q) := by
    haveI : Nonempty (Omega q) := ⟨1⟩
    exact Nat.card_pos
  have ho := plane_size q hr
  have hp : (Omega (plane q)).index * Nat.card (Omega (plane q)) =
      Nat.card (orth (plane q)) := (Omega (plane q)).index_mul_card
  have hq : (Omega q).index * Nat.card (Omega q) = Nat.card (orth q) :=
    (Omega q).index_mul_card
  have hle1 : (Omega (plane q)).index *
        (Nat.card (Singular (plane q)) * (Nat.card W * Nat.card (Omega q))) ≤
      (Omega q).index *
        (Nat.card (Singular (plane q)) * (Nat.card W * Nat.card (Omega q))) := by
    calc (Omega (plane q)).index *
          (Nat.card (Singular (plane q)) * (Nat.card W * Nat.card (Omega q)))
        ≤ (Omega (plane q)).index *
          (Nat.card (Singular (plane q)) * Nat.card Stab) := by
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul_left
          exact hprod
      _ = (Omega (plane q)).index * Nat.card (Omega (plane q)) := by rw [hΩcard]
      _ = Nat.card (orth (plane q)) := hp
      _ = Nat.card (Singular (plane q)) * (Nat.card W * Nat.card (orth q)) := ho
      _ = Nat.card (Singular (plane q)) *
          (Nat.card W * ((Omega q).index * Nat.card (Omega q))) := by rw [hq]
      _ = (Omega q).index *
          (Nat.card (Singular (plane q)) * (Nat.card W * Nat.card (Omega q))) := by
          ring
  have hpos : 0 < Nat.card (Singular (plane q)) *
      (Nat.card W * Nat.card (Omega q)) := Nat.mul_pos hs (Nat.mul_pos hw hm)
  exact Nat.le_of_mul_le_mul_right hle1 hpos



variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]

/-- One hyperbolic plane step for the derived orthogonal index: adding a
paired plane does not increase the index when the residual form splits off
two hyperbolic planes. -/
theorem omega_index_step {Q : QuadraticForm K E} (h : Q.Anisotropic) {d : ℕ}
    (hd : 2 ≤ d) :
    (Omega (form Q (d+1))).index ≤ (Omega (form Q d)).index := by
  have hr : Regular (form Q d) := form_regular Q (fun x hx _ => h x hx) d
  have ht : Nonempty (Singular (form Q d)) := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    exact exists_singular_form Q m
  have hTwo : TwoPairs (form Q d) := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
    exact twoPairs_form Q k
  have hle := omega_index_plane_le (form Q d) hr ht hTwo
  let e := planeEquiv (K := K) (E := E) d
  have hform : ∀ x : Space K E (d+1),
      plane (form Q d) (e x) = form Q (d+1) x := fun x => planeEquiv_form Q d x
  let oe : orth (form Q (d+1)) ≃* orth (plane (form Q d)) :=
    changeOrth (form Q (d+1)) (plane (form Q d)) e hform
  have hmap : commutator (orth (plane (form Q d))) =
      (commutator (orth (form Q (d+1)))).map oe.toMonoidHom := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr oe.surjective]
    rfl
  have hidx : (Omega (plane (form Q d))).index =
      (Omega (form Q (d+1))).index := by
    rw [show Omega (plane (form Q d)) =
        (commutator (orth (form Q (d+1)))).map oe.toMonoidHom from hmap]
    exact Subgroup.index_map_equiv (H := Omega (form Q (d+1))) oe
  rw [← hidx]
  exact hle

/-- Every paired model with at least two planes has derived-orthogonal index
at most that of the two-plane model. -/
theorem omega_index_form_le {Q : QuadraticForm K E} (h : Q.Anisotropic) (k : ℕ) :
    (Omega (form Q (k+2))).index ≤ (Omega (form Q 2)).index := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact (omega_index_step h (d := k+2) (by omega)).trans ih

#print axioms omega_index_plane_le
#print axioms omega_index_step
#print axioms omega_index_form_le

end
end HS.AlmostSimple.Quadratic
