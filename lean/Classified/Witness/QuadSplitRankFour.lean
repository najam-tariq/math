module

public import Witness.QuadSplitOrbit
public import Witness.QuadRankResult

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
open QuadraticMap
namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]

/-- Nondegeneracy transports across a linear form equivalence. -/
theorem nondeg_of_linearEquiv {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (q : QuadraticForm K V) (r : QuadraticForm K W)
    (e : V ≃ₗ[K] W) (he : ∀ x, r (e x) = q x) (hr : Nondeg r) : Nondeg q := by
  intro x hx
  have hex : e x ≠ 0 := by
    intro h0
    apply hx
    exact e.injective (by simpa using h0)
  obtain ⟨y, hy⟩ := hr (e x) hex
  refine ⟨e.symm y, ?_⟩
  rw [← e.apply_symm_apply y] at hy
  have hp : polar r (e x) (e (e.symm y)) = polar q x (e.symm y) := by
    rw [polar, polar, ← map_add e, he, he, he]
  rwa [hp] at hy

/-- The plane model over a zero-dimensional residual space is nondegenerate. -/
theorem nondeg_plane_three_of_finrank_zero (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) :
    Nondeg (plane (form Q 3)) := by
  have hE : Nat.card E = 1 := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := E), hfin, pow_zero]
  have hAni : Q.Anisotropic := by
    intro x hx
    haveI : Subsingleton E := (Nat.card_eq_one_iff_unique.mp hE).1
    exact Subsingleton.elim x 0
  have hnd4 : Nondeg (form Q 4) :=
    form_nondeg (Q := Q) hAni hfin (by omega) (fun h1 => by omega) 4
  let e := planeEquiv (K := K) (E := E) 3
  have he : ∀ x : PlaneSpace K (Space K E 3), form Q 4 (e.symm x) =
      plane (form Q 3) x := by
    intro x
    rw [← planeEquiv_form Q 3 (e.symm x), e.apply_symm_apply]
  exact nondeg_of_linearEquiv (plane (form Q 3)) (form Q 4) e.symm he hnd4

/-- The point-translation group in the split eight-dimensional paired model
has cardinal `|K|^6`. -/
theorem pointGroup_card_three (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) :
    Nat.card (pointGroup (form Q 3) (twoPairs_form Q 1)) = Nat.card K ^ 6 := by
  have hinj : Function.Injective (pointMap (form Q 3) (twoPairs_form Q 1)) :=
    point_injective (form Q 3) (twoPairs_form Q 1)
  have h1 : Nat.card (pointGroup (form Q 3) (twoPairs_form Q 1)) =
      Nat.card (Multiplicative (Space K E 3)) :=
    Nat.card_range_of_injective hinj
  have hmul : Nat.card (Multiplicative (Space K E 3)) = Nat.card (Space K E 3) :=
    Nat.card_congr
      { toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd,
        left_inv := fun x => by cases x; rfl, right_inv := fun x => rfl }
  have hEcard : Nat.card E = 1 := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := E), hfin, pow_zero]
  rw [h1, hmul, space_card (K := K) (E := E) 3, hEcard, mul_one]

/-- The quotient map `Omega (plane Q) → POmega Q` is injective on every
`p`-subgroup for the characteristic prime. -/
theorem card_map_bar_of_pgroup (Q : QuadraticForm K E) (h : TwoPairs Q)
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (P : Subgroup (Omega (plane Q))) (hP : IsPGroup p P) :
    Nat.card P = Nat.card (P.map (bar (plane Q))) := by
  have hinj : Function.Injective (fun x : P => (bar (plane Q)) x.val) := by
    intro a b hab
    have hz : a.val * b.val⁻¹ ∈ Subgroup.center (Omega (plane Q)) := central_div hab
    have hmem : a.val * b.val⁻¹ ∈ P := P.mul_mem a.property (P.inv_mem b.property)
    obtain ⟨n, hn⟩ := hP ⟨a.val * b.val⁻¹, hmem⟩
    have hn' : (a.val * b.val⁻¹) ^ (p ^ n) = 1 := by
      have hcast := congrArg Subtype.val hn
      simpa using hcast
    have h1 : a.val * b.val⁻¹ = 1 := center_primary Q h p hz hn'
    exact Subtype.ext (mul_inv_eq_one.mp h1)
  let f : P → P.map (bar (plane Q)) := fun x =>
    ⟨bar (plane Q) x.val, Subgroup.mem_map_of_mem _ x.property⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact hinj (congrArg Subtype.val hab)
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
    exact ⟨⟨x, hx⟩, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)

private theorem le_of_le_of_card_eq {G : Type} [Group G] [Finite G]
    {H K : Subgroup G} (h : H ≤ K) (hc : Nat.card H = Nat.card K) : K ≤ H := by
  have hrel : H.relIndex K = 1 := by
    have hsub : Nat.card (H.subgroupOf K) = Nat.card H :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv
    have hi := Subgroup.index_mul_card (H.subgroupOf K)
    rw [show (H.subgroupOf K).index = H.relIndex K from rfl, hsub] at hi
    rw [hc] at hi
    have hpos : 0 < Nat.card K := Nat.card_pos
    exact Nat.mul_right_cancel hpos (hi.trans (one_mul (Nat.card K)).symm)
  exact Subgroup.relIndex_eq_one.mp hrel

/-- In the split eight-dimensional plane model, a `p`-subgroup whose fixed
singular space is a maximal totally singular four-space equals its pointwise
stabilizer. -/
theorem pgroup_eq_pointwiseStabilizer_plane (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0)
    (W : Submodule K (PlaneSpace K (Space K E 3)))
    (hW : ∀ w ∈ W, plane (form Q 3) w = 0)
    (hWdim : Module.finrank K W = 4)
    (P : Subgroup (Omega (plane (form Q 3))))
    (hP : IsPGroup (ringChar K) P)
    (hfix : ∀ v, v ∈ W ↔ v ∈ fixedSpace (plane (form Q 3)) P ∧
      plane (form Q 3) v = 0)
    (hcard : Nat.card (P.map (bar (plane (form Q 3)))) = Nat.card K ^ 6) :
    P.map (Omega (plane (form Q 3))).subtype =
      pointwiseStabilizer (plane (form Q 3)) W := by
  classical
  haveI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  have hnd : Nondeg (plane (form Q 3)) := nondeg_plane_three_of_finrank_zero Q hfin
  have hSpace : Module.finrank K (Space K E 3) = 6 := by
    rw [space_finrank (K := K) (E := E) 3, hfin]
  have hVdim : Module.finrank K (PlaneSpace K (Space K E 3)) = 8 := by
    change Module.finrank K (K × K × Space K E 3) = 8
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hSpace]
  have hbar := card_map_bar_of_pgroup (form Q 3) (twoPairs_form Q 1) (ringChar K) P hP
  have hPcard : Nat.card P = Nat.card K ^ 6 := by
    rw [hbar, hcard]
  have hle : P.map (Omega (plane (form Q 3))).subtype ≤
      pointwiseStabilizer (plane (form Q 3)) W := by
    rintro x ⟨g, hg, rfl⟩
    intro w hw
    have hfw : w ∈ fixedSpace (plane (form Q 3)) P := ((hfix w).mp hw).1
    exact hfw g hg
  have hcardPmap : Nat.card (P.map (Omega (plane (form Q 3))).subtype) = Nat.card P := by
    let f : P → P.map (Omega (plane (form Q 3))).subtype := fun x =>
      ⟨(x : orth (plane (form Q 3))), Subgroup.mem_map_of_mem _ x.property⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : P.map (Omega (plane (form Q 3))).subtype =>
        (z : orth (plane (form Q 3)))) hab
    have hf_surj : Function.Surjective f := by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
      exact ⟨⟨x, hx⟩, rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)).symm
  have hcardStab : Nat.card (pointwiseStabilizer (plane (form Q 3)) W) =
      Nat.card K ^ 6 :=
    card_pointwiseStabilizer (plane (form Q 3)) hnd W hW hWdim hVdim
  have hcard_eq : Nat.card (P.map (Omega (plane (form Q 3))).subtype) =
      Nat.card (pointwiseStabilizer (plane (form Q 3)) W) := by
    rw [hcardPmap, hPcard, hcardStab]
  exact le_antisymm hle (le_of_le_of_card_eq hle hcard_eq)

#print axioms nondeg_of_linearEquiv
#print axioms nondeg_plane_three_of_finrank_zero
#print axioms pointGroup_card_three
#print axioms card_map_bar_of_pgroup
#print axioms pgroup_eq_pointwiseStabilizer_plane
end
end HS.AlmostSimple.Quadratic
