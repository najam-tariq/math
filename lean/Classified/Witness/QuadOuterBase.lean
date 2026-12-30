module

public import Witness.QuadOuterAniso
public import Witness.QuadExact
public import Witness.QuadFrame

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

open QuadraticMap

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]

/-- A conjugate class in the quotient by a subgroup containing all
commutators is the original class. -/
theorem mk_conj_commutator {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (hcomm : ∀ a b : G, ⁅a, b⁆ ∈ N) (g a : G) :
    QuotientGroup.mk' N (g * a * g⁻¹) = QuotientGroup.mk' N a := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_iff_div_mem]
  have h : (g * a * g⁻¹) / a = ⁅g, a⁆ := by
    rw [div_eq_mul_inv, commutatorElement_def]
  rw [h]
  exact hcomm g a

omit [Finite K] [Finite E] in
/-- A `push` translation along the hyperbolic plane lies in the derived
orthogonal group as soon as the moved residual vector is nonsingular and the
polar form on the residual space is nondegenerate. -/
theorem push_mem_of_nonsingular (Q : QuadraticForm K E)
    (hpol : ∀ v : E, v ≠ 0 → ∃ z : E, polar Q v z ≠ 0)
    {y : E} (hQy : Q y ≠ 0) : push Q y ∈ commutator (orth (plane Q)) := by
  let N : Subgroup (orth (plane Q)) := commutator (orth (plane Q))
  have hcomm : ∀ a b : orth (plane Q), ⁅a, b⁆ ∈ N := fun a b =>
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  let φ : E → orth (plane Q) ⧸ N := fun z => QuotientGroup.mk' N (push Q z)
  have hφ0 : φ 0 = 1 := by
    have hmem : push Q (0:E) ∈ N := by
      rw [push, show mid K (0:E) = 0 by rfl, shear_zero _ (left_zero Q)]
      exact N.one_mem
    exact (QuotientGroup.eq_one_iff (push Q (0:E))).mpr hmem
  have hφadd : ∀ u v : E, φ (u + v) = φ u * φ v := by
    intro u v
    change QuotientGroup.mk' N (push Q (u + v)) =
      QuotientGroup.mk' N (push Q u) * QuotientGroup.mk' N (push Q v)
    rw [← map_mul, ← push_add]
  have hφinv : ∀ u : E, φ (-u) = (φ u)⁻¹ := by
    intro u
    have h0 := hφadd u (-u)
    have hsum : u + (-u) = 0 := add_neg_cancel u
    rw [hsum, hφ0] at h0
    exact eq_inv_of_mul_eq_one_right h0.symm
  have hφconj : ∀ (g : orth Q) (u : E), φ (g.val u) = φ u := by
    intro g u
    change QuotientGroup.mk' N (push Q (g.val u)) = QuotientGroup.mk' N (push Q u)
    rw [← lift_push_conj Q g u]
    exact mk_conj_commutator N hcomm (liftHom Q g) (push Q u)
  have hy0 : y ≠ 0 := fun e => hQy (by rw [e]; simp)
  obtain ⟨z0, hz0⟩ := hpol y hy0
  let z : E := ((Q y) / polar Q y z0) • z0
  have hz : polar Q y z = Q y := by
    change polar Q y (((Q y) / polar Q y z0) • z0) = Q y
    rw [polar_smul_right, smul_eq_mul]
    field_simp
  have hrefl : (reflect Q hQy).val z = z - y := by
    rw [reflect_apply, hz, inv_mul_cancel₀ hQy, one_smul]
  have hinv := hφconj (reflect Q hQy) z
  rw [hrefl] at hinv
  have h1 : φ (z + (-y)) = φ z := by
    rw [sub_eq_add_neg] at hinv
    exact hinv
  have h2 : φ z * φ (-y) = φ z := by
    rwa [hφadd z (-y)] at h1
  have hneg : φ (-y) = 1 := by
    have h3 := congrArg (fun t => (φ z)⁻¹ * t) h2
    simpa [mul_assoc] using h3
  have h4 : (φ y)⁻¹ = 1 := by
    rwa [hφinv y] at hneg
  have hφy : φ y = 1 := inv_eq_one.mp h4
  exact (QuotientGroup.eq_one_iff (push Q y)).mp hφy

omit [Finite K] [Finite E] in
/-- The `push` translations along the hyperbolic plane of an anisotropic
residual form lie in the derived orthogonal group, when the polar form on
the residual space is nondegenerate. -/
theorem push_mem_of_anisotropic_exact (Q : QuadraticForm K E)
    (h : Q.Anisotropic)
    (hpol : ∀ v : E, v ≠ 0 → ∃ z : E, polar Q v z ≠ 0)
    (x : E) : push Q x ∈ commutator (orth (plane Q)) := by
  by_cases hx : x = 0
  · subst hx
    rw [push, show mid K (0:E) = 0 by rfl, shear_zero _ (left_zero Q)]
    exact Subgroup.one_mem _
  · exact push_mem_of_nonsingular Q hpol (fun e => hx (h x e))

omit [Finite K] [Finite E] in
theorem push_zero (Q : QuadraticForm K E) : push Q (0:E) = 1 := by
  have h := push_add (Q := Q) 0 0
  rw [add_zero] at h
  have h2 := congrArg (fun t => (push Q (0:E))⁻¹ * t) h
  simpa [mul_assoc] using h2.symm

omit [Finite K] [Finite E] in
/-- The additive group of the residual space acts on `plane Q` by `push`. -/
def pushHom (Q : QuadraticForm K E) : Multiplicative E →* orth (plane Q) where
  toFun x := push Q (Multiplicative.toAdd x)
  map_one' := push_zero Q
  map_mul' x y := by
    change push Q (Multiplicative.toAdd (x * y)) =
      push Q (Multiplicative.toAdd x) * push Q (Multiplicative.toAdd y)
    rw [show Multiplicative.toAdd (x * y) =
      Multiplicative.toAdd x + Multiplicative.toAdd y from rfl, push_add]

omit [Finite K] [Finite E] in
theorem pushHom_apply (Q : QuadraticForm K E) (x : E) :
    pushHom Q (Multiplicative.ofAdd x) = push Q x := rfl

omit [Finite K] [Finite E] in
theorem pushHom_injective (Q : QuadraticForm K E) :
    Function.Injective (pushHom Q) := by
  intro x y h
  have h' := congrArg
    (fun g : orth (plane Q) => g.val (right K E)) h
  change (push Q (Multiplicative.toAdd x)).val (right K E) =
    (push Q (Multiplicative.toAdd y)).val (right K E) at h'
  rw [push_right, push_right] at h'
  have hx : Multiplicative.toAdd x = Multiplicative.toAdd y := by
    have := congrArg (fun p : PlaneSpace K E => p.2.2) h'
    simpa [partnerVec] using this
  exact Multiplicative.toAdd.injective hx

omit [Finite K] [Finite E] in
theorem lift_fixes_right (Q : QuadraticForm K E) (k : orth Q) :
    (liftHom Q k).val (right K E) = right K E :=
  (lift Q k).property.2

omit [Finite K] [Finite E] in
/-- A `push` translation can only be a lift when its vector is zero. -/
theorem pushHom_eq_one_of_mem_lift (Q : QuadraticForm K E) {x : Multiplicative E}
    (hx : pushHom Q x ∈ (liftHom Q).range) : x = 1 := by
  obtain ⟨k, hk⟩ := hx
  have hright := congrArg (fun g : orth (plane Q) => g.val (right K E)) hk
  change (liftHom Q k).val (right K E) = (pushHom Q x).val (right K E) at hright
  rw [lift_fixes_right] at hright
  change right K E = (push Q x.toAdd).val (right K E) at hright
  rw [push_right] at hright
  have ht : x.toAdd = 0 := by
    have h := congrArg (fun p : PlaneSpace K E => p.2.2) hright
    simpa [partnerVec, right] using h.symm
  exact Multiplicative.toAdd.injective (by simpa using ht)


/-- If a subgroup of the residual space consists of `push` elements lying
in the derived orthogonal group, then the derived index does not increase
beyond the index of that subgroup. -/
theorem omega_index_plane_le_of_push (q : QuadraticForm K E) (hr : Regular q)
    (ht : Nonempty (Singular q)) (H : Subgroup (Multiplicative E))
    (hH : ∀ x : Multiplicative E, x ∈ H → pushHom q x ∈ Omega (plane q)) :
    (Omega (plane q)).index ≤ H.index * (Omega q).index := by
  classical
  letI : MulAction (Omega (plane q)) (PlaneSpace K E) :=
    { smul := fun g x => g.val.val x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  let x0 : PlaneSpace K E := left K E
  have hx0 : plane q x0 = 0 := left_zero q
  have hx0nz : x0 ≠ 0 := fun e => one_ne_zero (α := K) (congrArg Prod.fst e)
  have horbit : ∀ x : PlaneSpace K E,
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
    exact Equiv.subtypeEquiv (Equiv.refl (PlaneSpace K E)) (fun x => horbit x)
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
  let L : Subgroup (Omega (plane q)) := (liftOmega q).range
  let ψH : H →* Omega (plane q) :=
    { toFun := fun x => (⟨pushHom q x.val, hH x.val x.property⟩ : Omega (plane q))
      map_one' := by
        apply Subtype.ext
        exact map_one (pushHom q)
      map_mul' := fun x y => by
        apply Subtype.ext
        exact map_mul (pushHom q) x.val y.val }
  let U : Subgroup (Omega (plane q)) := ψH.range
  have hψH_inj : Function.Injective ψH := by
    intro a b hab
    apply Subtype.ext
    apply pushHom_injective q
    exact congrArg Subtype.val hab
  have hU : ∀ x : H, ψH x ∈ Stab := by
    intro x
    change (ψH x).val.val (left K E) = left K E
    change (pushHom q x.val).val (left K E) = left K E
    change (push q x.val.toAdd).val (left K E) = left K E
    exact push_left q x.val.toAdd
  have hL : ∀ g : Omega (plane q), g ∈ L → g ∈ Stab := by
    rintro g ⟨k, rfl⟩
    change (liftOmega q k).val.val (left K E) = left K E
    exact liftOmega_left q k
  have hUL : U ⊓ L = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    obtain ⟨hgU, hgL⟩ := hg
    rw [Subgroup.mem_bot]
    obtain ⟨x, hx⟩ := hgU
    obtain ⟨k, hk⟩ := hgL
    have hpx : pushHom q x.val = liftHom q k.val := by
      have hval := congrArg Subtype.val (hx.trans hk.symm)
      exact hval
    have hxone : x = 1 := by
      apply Subtype.ext
      apply pushHom_eq_one_of_mem_lift q
      exact ⟨k.val, hpx.symm⟩
    rw [← hx, hxone, map_one]
  let f : H × L → Stab := fun p =>
    ⟨(ψH p.1) * (p.2 : Omega (plane q)),
      Stab.mul_mem (hU p.1) (hL p.2 p.2.property)⟩
  have hf : Function.Injective f := by
    rintro ⟨u1, l1⟩ ⟨u2, l2⟩ he
    have heq : (ψH u1) * (l1 : Omega (plane q)) =
        (ψH u2) * (l2 : Omega (plane q)) := congrArg Subtype.val he
    have hul : (ψH u1)⁻¹ * (ψH u2) =
        (l1 : Omega (plane q)) * (l2 : Omega (plane q))⁻¹ := by
      have hh := congrArg (fun z : Omega (plane q) =>
        (ψH u1)⁻¹ * z * (l2 : Omega (plane q))⁻¹) heq
      simpa [mul_assoc] using hh.symm
    have h1 : (ψH u1)⁻¹ * (ψH u2) ∈ U ⊓ L := by
      refine ⟨?_, ?_⟩
      · have hm : (ψH u1)⁻¹ * (ψH u2) = ψH (u1⁻¹ * u2) := by
          rw [map_mul, map_inv]
        rw [hm]
        exact ⟨u1⁻¹ * u2, rfl⟩
      · rw [hul]
        exact L.mul_mem l1.property (L.inv_mem l2.property)
    rw [hUL, Subgroup.mem_bot] at h1
    have hu : u1 = u2 := by
      have h2 : ψH u1 = ψH u2 := by
        have h3 := congrArg (fun z : Omega (plane q) => (ψH u1) * z) h1
        simpa [mul_assoc] using h3.symm
      exact hψH_inj h2
    have hl : l1 = l2 := by
      have h2 : (l1 : Omega (plane q)) * (l2 : Omega (plane q))⁻¹ = 1 := by
        rw [← hul, h1]
      apply Subtype.ext
      have hh := congrArg (fun z : Omega (plane q) =>
        z * (l2 : Omega (plane q))) h2
      simpa [mul_assoc] using hh
    exact Prod.ext hu hl
  have hprod : Nat.card H * Nat.card (Omega q) ≤ Nat.card Stab := by
    have hLc : Nat.card (Omega q) ≤ Nat.card L := by
      refine Nat.card_le_card_of_injective
        (fun g : Omega q => (⟨liftOmega q g, ⟨g, rfl⟩⟩ : L)) ?_
      intro a b hab
      apply liftOmega_injective q
      exact congrArg Subtype.val hab
    have hle := Nat.card_le_card_of_injective f hf
    calc Nat.card H * Nat.card (Omega q)
        ≤ Nat.card H * Nat.card L := Nat.mul_le_mul_left _ hLc
      _ = Nat.card (H × L) := (Nat.card_prod _ _).symm
      _ ≤ Nat.card Stab := hle
  have hs : 0 < Nat.card (Singular (plane q)) := by
    haveI : Nonempty (Singular (plane q)) :=
      ⟨⟨left K E, left_zero q, hx0nz⟩⟩
    exact Nat.card_pos
  have hm : 0 < Nat.card (Omega q) := by
    haveI : Nonempty (Omega q) := ⟨1⟩
    exact Nat.card_pos
  have hHpos : 0 < Nat.card H := by
    haveI : Nonempty H := ⟨1⟩
    exact Nat.card_pos
  have ho := plane_size q hr
  have hp : (Omega (plane q)).index * Nat.card (Omega (plane q)) =
      Nat.card (orth (plane q)) := (Omega (plane q)).index_mul_card
  have hq : (Omega q).index * Nat.card (Omega q) = Nat.card (orth q) :=
    (Omega q).index_mul_card
  have hle1 : (Omega (plane q)).index *
        (Nat.card (Singular (plane q)) * (Nat.card H * Nat.card (Omega q))) ≤
      (Nat.card E * (Omega q).index) *
        (Nat.card (Singular (plane q)) * Nat.card (Omega q)) := by
    calc (Omega (plane q)).index *
          (Nat.card (Singular (plane q)) * (Nat.card H * Nat.card (Omega q)))
        ≤ (Omega (plane q)).index *
            (Nat.card (Singular (plane q)) * Nat.card Stab) := by
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul_left
          exact hprod
      _ = (Omega (plane q)).index * Nat.card (Omega (plane q)) := by rw [hΩcard]
      _ = Nat.card (orth (plane q)) := hp
      _ = Nat.card (Singular (plane q)) * (Nat.card E * Nat.card (orth q)) := ho
      _ = Nat.card (Singular (plane q)) *
            (Nat.card E * ((Omega q).index * Nat.card (Omega q))) := by rw [hq]
      _ = (Nat.card E * (Omega q).index) *
            (Nat.card (Singular (plane q)) * Nat.card (Omega q)) := by ring
  have hCpos : 0 < Nat.card (Singular (plane q)) * Nat.card (Omega q) :=
    Nat.mul_pos hs hm
  have hle2 : (Omega (plane q)).index * Nat.card H ≤ Nat.card E * (Omega q).index := by
    apply Nat.le_of_mul_le_mul_right _ hCpos
    rw [show (Omega (plane q)).index * Nat.card H *
        (Nat.card (Singular (plane q)) * Nat.card (Omega q)) =
      (Omega (plane q)).index *
        (Nat.card (Singular (plane q)) * (Nat.card H * Nat.card (Omega q))) by ring]
    exact hle1
  have hMW : Nat.card (Multiplicative E) = Nat.card E :=
    Nat.card_congr
      { toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd,
        left_inv := fun x => by cases x; rfl, right_inv := fun x => rfl }
  have hW : Nat.card E = H.index * Nat.card H := by
    rw [← hMW]
    exact (Subgroup.index_mul_card H).symm
  have hle3 : (Omega (plane q)).index * Nat.card H ≤
      (H.index * (Omega q).index) * Nat.card H := by
    calc (Omega (plane q)).index * Nat.card H
        ≤ (H.index * Nat.card H) * (Omega q).index := by
          rw [← hW]
          exact hle2
      _ = (H.index * (Omega q).index) * Nat.card H := by ring
  exact Nat.le_of_mul_le_mul_right hle3 hHpos

#print axioms mk_conj_commutator
#print axioms push_mem_of_nonsingular
#print axioms push_mem_of_anisotropic_exact
#print axioms push_zero
#print axioms pushHom
#print axioms pushHom_apply
#print axioms pushHom_injective
#print axioms lift_fixes_right
#print axioms pushHom_eq_one_of_mem_lift
#print axioms omega_index_plane_le_of_push

end
end HS.AlmostSimple.Quadratic
