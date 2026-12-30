module

public import Witness.QuadSplitRank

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

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Finite K] [Finite V]

/-- The pointwise stabilizer of a subspace inside the full orthogonal group. -/
def pointwiseStabilizer (q : QuadraticForm K V) (W : Submodule K V) : Subgroup (orth q) where
  carrier := {g | ∀ w : V, w ∈ W → g.val w = w}
  one_mem' := by intro w _; rfl
  mul_mem' := by
    intro g h hg hh w hw
    change g.val (h.val w) = w
    rw [hh w hw, hg w hw]
  inv_mem' := by
    intro g hg w hw
    calc g.val.symm w = g.val.symm (g.val w) := by rw [hg w hw]
      _ = w := g.val.symm_apply_apply w

def stabDelta (q : QuadraticForm K V) (W : Submodule K V) (g : pointwiseStabilizer q W) :
    V →ₗ[K] V :=
  ((g : orth q).val : V →ₗ[K] V) - LinearMap.id

theorem stabDelta_apply (q : QuadraticForm K V) (W : Submodule K V)
    (g : pointwiseStabilizer q W) (y : V) :
    stabDelta q W g y = (g : orth q).val y - y := by
  rw [stabDelta]
  rfl

def stabRaw (q : QuadraticForm K V) (W : Submodule K V) (g : pointwiseStabilizer q W) :
    LinearMap.BilinForm K V :=
  (polarForm q).compRight (stabDelta q W g)

theorem stabRaw_apply (q : QuadraticForm K V) (W : Submodule K V)
    (g : pointwiseStabilizer q W) (x y : V) :
    stabRaw q W g x y = polar q x ((g : orth q).val y - y) := by
  rw [stabRaw, LinearMap.BilinForm.compRight_apply, stabDelta_apply]
  rfl

def stabBeta (q : QuadraticForm K V) (hnd : Nondeg q) (W : Submodule K V)
    (hW : ∀ w ∈ W, q w = 0)
    (hWdim : Module.finrank K W = 4) (hVdim : Module.finrank K V = 8)
    (g : pointwiseStabilizer q W) : LinearMap.BilinForm K (V ⧸ W) := by
  classical
  let raw := stabRaw q W g
  have hperp : perpSub q W = W :=
    perpSub_eq_self_of_total q hnd W hW (by omega)
  have hWpol : ∀ x ∈ W, ∀ y ∈ W, polar q x y = 0 := by
    intro x hx y hy
    have h1 := QuadraticMap.map_add q x y
    rw [hW x hx, hW y hy, zero_add, zero_add, hW (x + y) (W.add_mem hx hy)] at h1
    exact h1.symm
  have hδmem : ∀ y : V, (g : orth q).val y - y ∈ W := by
    intro y
    have hmem : (g : orth q).val y - y ∈ perpSub q W := by
      rw [mem_perp_iff]
      intro w hw
      have hgw : (g : orth q).val w = w := g.2 w hw
      have hp : polar q ((g : orth q).val y) w = polar q y w := by
        have h := preserve q (g : orth q) y w
        rwa [hgw] at h
      rw [polar_sub_left, hp, sub_self]
    rwa [hperp] at hmem
  have hM' : W ≤ raw.ker := by
    intro x hx
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro y
    rw [stabRaw_apply]
    exact hWpol x hx _ (hδmem y)
  have hN' : W ≤ raw.flip.ker := by
    intro y hy
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro x
    rw [LinearMap.BilinForm.flip_apply, stabRaw_apply]
    have h0 : (g : orth q).val y - y = 0 := by rw [g.2 y hy, sub_self]
    rw [h0]
    simp
  exact raw.liftQ₂ W W hM' hN'

theorem stabBeta_mk (q : QuadraticForm K V) (hnd : Nondeg q) (W : Submodule K V)
    (hW : ∀ w ∈ W, q w = 0)
    (hWdim : Module.finrank K W = 4) (hVdim : Module.finrank K V = 8)
    (g : pointwiseStabilizer q W) (x y : V) :
    stabBeta q hnd W hW hWdim hVdim g (Submodule.Quotient.mk x)
      (Submodule.Quotient.mk y) = polar q x ((g : orth q).val y - y) := by
  unfold stabBeta
  dsimp only
  erw [LinearMap.liftQ₂_mk, stabRaw_apply]

theorem stabBeta_isAlt (q : QuadraticForm K V) (hnd : Nondeg q) (W : Submodule K V)
    (hW : ∀ w ∈ W, q w = 0)
    (hWdim : Module.finrank K W = 4) (hVdim : Module.finrank K V = 8)
    (g : pointwiseStabilizer q W) :
    LinearMap.IsAlt (stabBeta q hnd W hW hWdim hVdim g) := by
  classical
  intro qx
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W qx
  rw [stabBeta_mk]
  have hperp : perpSub q W = W :=
    perpSub_eq_self_of_total q hnd W hW (by omega)
  have hδmem : (g : orth q).val x - x ∈ W := by
    have hmem : (g : orth q).val x - x ∈ perpSub q W := by
      rw [mem_perp_iff]
      intro w hw
      have hgw : (g : orth q).val w = w := g.2 w hw
      have hp : polar q ((g : orth q).val x) w = polar q x w := by
        have h := preserve q (g : orth q) x w
        rwa [hgw] at h
      rw [polar_sub_left, hp, sub_self]
    rwa [hperp] at hmem
  have hv0 : q ((g : orth q).val x - x) = 0 := hW _ hδmem
  have hm := QuadraticMap.map_add q x ((g : orth q).val x - x)
  rw [hv0, add_zero] at hm
  have hxeq : x + ((g : orth q).val x - x) = (g : orth q).val x := by abel
  rw [hxeq] at hm
  have hqg := (g : orth q).property x
  rw [hm] at hqg
  exact add_left_cancel (hqg.trans (add_zero (q x)).symm)

def altPhi (q : QuadraticForm K V) (hnd : Nondeg q) (W : Submodule K V)
    (β : LinearMap.BilinForm K (V ⧸ W)) : V →ₗ[K] V := by
  classical
  haveI : Module.Finite K V := Module.Finite.of_finite
  let mkq : V →ₗ[K] (V ⧸ W) := Submodule.mkQ W
  let ℓmap : V →ₗ[K] Module.Dual K V :=
    { toFun := fun y => (β.flip (mkq y)).comp mkq
      map_add' := by
        intro y1 y2
        ext x
        simp [mkq, map_add]
      map_smul' := by
        intro c y
        ext x
        simp [mkq, map_smul] }
  let dualEquiv : V ≃ₗ[K] Module.Dual K V :=
    (polarForm q).toDual (polarForm_nondegenerate q hnd)
  exact (dualEquiv.symm.toLinearMap).comp ℓmap

theorem altPhi_polar (q : QuadraticForm K V) (hnd : Nondeg q) (W : Submodule K V)
    (β : LinearMap.BilinForm K (V ⧸ W)) (x y : V) :
    polar q x (altPhi q hnd W β y) =
      β (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) := by
  classical
  haveI : Module.Finite K V := Module.Finite.of_finite
  let mkq : V →ₗ[K] (V ⧸ W) := Submodule.mkQ W
  let ℓmap : V →ₗ[K] Module.Dual K V :=
    { toFun := fun y => (β.flip (mkq y)).comp mkq
      map_add' := by
        intro y1 y2
        ext x
        simp [mkq, map_add]
      map_smul' := by
        intro c y
        ext x
        simp [mkq, map_smul] }
  let dualEquiv : V ≃ₗ[K] Module.Dual K V :=
    (polarForm q).toDual (polarForm_nondegenerate q hnd)
  have hφ : altPhi q hnd W β = (dualEquiv.symm.toLinearMap).comp ℓmap := by
    rfl
  rw [hφ]
  have h1 : polarForm q ((dualEquiv.symm.toLinearMap.comp ℓmap) y) x =
      ℓmap y x := by
    exact LinearMap.BilinForm.apply_toDual_symm_apply (B := polarForm q)
      (hB := polarForm_nondegenerate q hnd) (ℓmap y) x
  rw [polar_comm]
  change polarForm q ((dualEquiv.symm.toLinearMap.comp ℓmap) y) x = _
  rw [h1]
  rfl

theorem altPhi_mem (q : QuadraticForm K V) (hnd : Nondeg q) (W : Submodule K V)
    (hW : ∀ w ∈ W, q w = 0)
    (hWdim : Module.finrank K W = 4) (hVdim : Module.finrank K V = 8)
    (β : LinearMap.BilinForm K (V ⧸ W)) (y : V) :
    altPhi q hnd W β y ∈ W := by
  have hperp : perpSub q W = W :=
    perpSub_eq_self_of_total q hnd W hW (by omega)
  have hmem : altPhi q hnd W β y ∈ perpSub q W := by
    rw [mem_perp_iff]
    intro x hx
    rw [polar_comm, altPhi_polar]
    have hx0 : Submodule.Quotient.mk (p := W) x = 0 :=
      (Submodule.Quotient.mk_eq_zero W).mpr hx
    rw [hx0]
    simp
  rwa [hperp] at hmem

theorem altPhi_zero (q : QuadraticForm K V) (hnd : Nondeg q) (W : Submodule K V)
    (hW : ∀ w ∈ W, q w = 0)
    (hWdim : Module.finrank K W = 4) (hVdim : Module.finrank K V = 8)
    (β : LinearMap.BilinForm K (V ⧸ W)) {y : V} (hy : y ∈ W) :
    altPhi q hnd W β y = 0 := by
  have hzero : ∀ x : V, polar q x (altPhi q hnd W β y) = 0 := by
    intro x
    rw [altPhi_polar]
    have hy0 : Submodule.Quotient.mk (p := W) y = 0 :=
      (Submodule.Quotient.mk_eq_zero W).mpr hy
    rw [hy0]
    simp
  by_contra hne
  obtain ⟨x, hx⟩ := hnd (altPhi q hnd W β y) hne
  rw [polar_comm] at hx
  exact hx (hzero x)

def altFrom (q : QuadraticForm K V) (hnd : Nondeg q) (W : Submodule K V)
    (hW : ∀ w ∈ W, q w = 0)
    (hWdim : Module.finrank K W = 4) (hVdim : Module.finrank K V = 8)
    (β : {β : LinearMap.BilinForm K (V ⧸ W) // LinearMap.IsAlt β}) :
    pointwiseStabilizer q W := by
  classical
  let b := β.1
  have hbalt : LinearMap.IsAlt b := β.2
  let φV := altPhi q hnd W b
  have hφmem : ∀ y : V, φV y ∈ W := fun y => altPhi_mem q hnd W hW hWdim hVdim b y
  have hφzero : ∀ y ∈ W, φV y = 0 := by
    intro y hy
    exact altPhi_zero q hnd W hW hWdim hVdim b hy
  have hφsq : ∀ x : V, φV (φV x) = 0 := fun x => hφzero _ (hφmem x)
  have hcomp1 : (LinearMap.id + φV).comp (LinearMap.id - φV) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply]
    rw [map_sub, hφsq x]
    abel
  have hcomp2 : (LinearMap.id - φV).comp (LinearMap.id + φV) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply]
    rw [map_add, hφsq x]
    abel
  let L : V ≃ₗ[K] V :=
    LinearEquiv.ofLinear (LinearMap.id + φV) (LinearMap.id - φV) hcomp1 hcomp2
  have hLapply : ∀ x : V, L x = x + φV x := by
    intro x
    rfl
  have hLform : ∀ x : V, q (L x) = q x := by
    intro x
    rw [hLapply]
    have hm := QuadraticMap.map_add q x (φV x)
    rw [hm]
    have hq0 : q (φV x) = 0 := hW _ (hφmem x)
    rw [hq0, add_zero, altPhi_polar, hbalt (Submodule.Quotient.mk x), add_zero]
  have hLfix : ∀ w ∈ W, L w = w := by
    intro w hw
    rw [hLapply, hφzero w hw, add_zero]
  exact ⟨⟨L, hLform⟩, hLfix⟩

theorem altFrom_val_apply (q : QuadraticForm K V) (hnd : Nondeg q) (W : Submodule K V)
    (hW : ∀ w ∈ W, q w = 0)
    (hWdim : Module.finrank K W = 4) (hVdim : Module.finrank K V = 8)
    (β : {β : LinearMap.BilinForm K (V ⧸ W) // LinearMap.IsAlt β}) (x : V) :
    (altFrom q hnd W hW hWdim hVdim β : orth q).val x =
      x + altPhi q hnd W β.1 x := by
  rfl

theorem stabBeta_altFrom (q : QuadraticForm K V) (hnd : Nondeg q) (W : Submodule K V)
    (hW : ∀ w ∈ W, q w = 0)
    (hWdim : Module.finrank K W = 4) (hVdim : Module.finrank K V = 8)
    (β : {β : LinearMap.BilinForm K (V ⧸ W) // LinearMap.IsAlt β}) :
    stabBeta q hnd W hW hWdim hVdim (altFrom q hnd W hW hWdim hVdim β) = β.1 := by
  apply LinearMap.BilinForm.ext
  intro x y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective W y
  rw [stabBeta_mk, altFrom_val_apply]
  have h1 : y + altPhi q hnd W β.1 y - y = altPhi q hnd W β.1 y := by abel
  rw [h1, altPhi_polar]

theorem polar_eq_of_polar_eq (q : QuadraticForm K V) (hnd : Nondeg q) {u v : V}
    (h : ∀ x : V, polar q x u = polar q x v) : u = v := by
  by_contra hne
  have hdiff : u - v ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨x, hx⟩ := hnd (u - v) hdiff
  have hsub : polar q (u - v) x = 0 := by
    rw [polar_sub_left]
    have h1 : polar q u x = polar q x u := polar_comm q u x
    have h2 : polar q v x = polar q x v := polar_comm q v x
    rw [h1, h2, h x, sub_self]
  exact hx hsub

theorem altFrom_stabBeta (q : QuadraticForm K V) (hnd : Nondeg q) (W : Submodule K V)
    (hW : ∀ w ∈ W, q w = 0)
    (hWdim : Module.finrank K W = 4) (hVdim : Module.finrank K V = 8)
    (g : pointwiseStabilizer q W) :
    altFrom q hnd W hW hWdim hVdim
      ⟨stabBeta q hnd W hW hWdim hVdim g,
        stabBeta_isAlt q hnd W hW hWdim hVdim g⟩ = g := by
  apply Subtype.ext
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  rw [altFrom_val_apply]
  have hφ : altPhi q hnd W (stabBeta q hnd W hW hWdim hVdim g) y =
      (g : orth q).val y - y := by
    apply polar_eq_of_polar_eq q hnd
    intro x
    rw [altPhi_polar, stabBeta_mk]
  rw [hφ]
  abel

/-- The pointwise stabilizer of a maximal totally singular four-space in an
eight-dimensional nondegenerate quadratic space has cardinal `|K|^6`. -/
theorem card_pointwiseStabilizer
    (q : QuadraticForm K V) (hnd : Nondeg q) (W : Submodule K V)
    (hW : ∀ w ∈ W, q w = 0)
    (hWdim : Module.finrank K W = 4) (hVdim : Module.finrank K V = 8) :
    Nat.card (pointwiseStabilizer q W) = Nat.card K ^ 6 := by
  classical
  haveI : Module.Finite K V := Module.Finite.of_finite
  let e : pointwiseStabilizer q W ≃
      {β : LinearMap.BilinForm K (V ⧸ W) // LinearMap.IsAlt β} :=
    { toFun := fun g => ⟨stabBeta q hnd W hW hWdim hVdim g,
        stabBeta_isAlt q hnd W hW hWdim hVdim g⟩
      invFun := fun β => altFrom q hnd W hW hWdim hVdim β
      left_inv := fun g => altFrom_stabBeta q hnd W hW hWdim hVdim g
      right_inv := by
        intro β
        apply Subtype.ext
        exact stabBeta_altFrom q hnd W hW hWdim hVdim β }
  haveI : Finite (V ⧸ W) :=
    Finite.of_surjective (Submodule.mkQ W) (Submodule.Quotient.mk_surjective W)
  rw [Nat.card_congr e]
  have hqbar : Module.finrank K (V ⧸ W) = 4 := by
    have h := Submodule.finrank_quotient_add_finrank (R := K) (M := V) W
    omega
  exact card_alt_bilin_four (K := K) (U := V ⧸ W) hqbar

#print axioms stabBeta_isAlt
#print axioms altFrom_val_apply
#print axioms stabBeta_altFrom
#print axioms altFrom_stabBeta
#print axioms card_pointwiseStabilizer
end
end HS.AlmostSimple.Quadratic
