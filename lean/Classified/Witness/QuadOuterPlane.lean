module

public import Witness.QuadOuterBase
public import Witness.QuadOuterBound
public import Witness.QuadResidualTravel

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

open QuadraticMap

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

/-- Swapping the two hyperbolic coordinates of `plane Q`. -/
def planeSwap : PlaneSpace K E ≃ₗ[K] PlaneSpace K E where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun x := (x.2.1, x.1, x.2.2)
  left_inv x := by rcases x with ⟨a,b,z⟩; rfl
  right_inv x := by rcases x with ⟨a,b,z⟩; rfl
  map_add' x y := rfl
  map_smul' c x := rfl

theorem planeSwap_apply (x : PlaneSpace K E) :
    planeSwap (K := K) (E := E) x = (x.2.1, x.1, x.2.2) := rfl

/-- The coordinate swap is an isometry of `plane Q`. -/
def planeSwapOrth (Q : QuadraticForm K E) : orth (plane Q) :=
  ⟨planeSwap, fun x => by
    change plane Q (planeSwap x) = plane Q x
    rw [plane_eval, plane_eval]
    simp only [planeSwap_apply]
    rw [mul_comm]⟩

theorem planeSwapOrth_apply (Q : QuadraticForm K E) (x : PlaneSpace K E) :
    (planeSwapOrth Q).val x = (x.2.1, x.1, x.2.2) := rfl

theorem planeSwapOrth_mul_self (Q : QuadraticForm K E) :
    planeSwapOrth Q * planeSwapOrth Q = 1 := by
  apply ortho_ext
  intro x
  change planeSwap (planeSwap x) = x
  rcases x with ⟨a,b,z⟩
  rfl

theorem planeSwapOrth_inv (Q : QuadraticForm K E) :
    (planeSwapOrth Q)⁻¹ = planeSwapOrth Q :=
  inv_eq_of_mul_eq_one_right (planeSwapOrth_mul_self Q)

theorem units_mul_inv_val (u : Kˣ) : (u : K) * ((u⁻¹ : Kˣ) : K) = 1 :=
  Units.mul_inv u

theorem units_inv_mul_val (u : Kˣ) : ((u⁻¹ : Kˣ) : K) * (u : K) = 1 :=
  Units.inv_mul u

/-- Scaling the two hyperbolic coordinates inversely. -/
def planeScal (u : Kˣ) : PlaneSpace K E ≃ₗ[K] PlaneSpace K E where
  toFun x := ((u : K) * x.1, ((u⁻¹ : Kˣ) : K) * x.2.1, x.2.2)
  invFun x := (((u⁻¹ : Kˣ) : K) * x.1, (u : K) * x.2.1, x.2.2)
  left_inv x := by
    rcases x with ⟨a,b,z⟩
    apply Prod.ext
    · dsimp only
      change ((u⁻¹ : Kˣ) : K) * ((u : K) * a) = a
      rw [← mul_assoc, units_inv_mul_val u, one_mul]
    · apply Prod.ext
      · dsimp only
        change (u : K) * (((u⁻¹ : Kˣ) : K) * b) = b
        rw [← mul_assoc, units_mul_inv_val u, one_mul]
      · rfl
  right_inv x := by
    rcases x with ⟨a,b,z⟩
    apply Prod.ext
    · dsimp only
      change (u : K) * (((u⁻¹ : Kˣ) : K) * a) = a
      rw [← mul_assoc, units_mul_inv_val u, one_mul]
    · apply Prod.ext
      · dsimp only
        change ((u⁻¹ : Kˣ) : K) * ((u : K) * b) = b
        rw [← mul_assoc, units_inv_mul_val u, one_mul]
      · rfl
  map_add' x y := by
    apply Prod.ext
    · change (u : K) * (x.1 + y.1) = (u : K) * x.1 + (u : K) * y.1
      ring
    · apply Prod.ext
      · change ((u⁻¹ : Kˣ) : K) * (x.2.1 + y.2.1) =
          ((u⁻¹ : Kˣ) : K) * x.2.1 + ((u⁻¹ : Kˣ) : K) * y.2.1
        ring
      · rfl
  map_smul' c x := by
    apply Prod.ext
    · change (u : K) * (c * x.1) = c * ((u : K) * x.1)
      ring
    · apply Prod.ext
      · change ((u⁻¹ : Kˣ) : K) * (c * x.2.1) = c * (((u⁻¹ : Kˣ) : K) * x.2.1)
        ring
      · rfl

theorem planeScal_apply (u : Kˣ) (x : PlaneSpace K E) :
    planeScal (K := K) (E := E) u x =
      ((u : K) * x.1, ((u⁻¹ : Kˣ) : K) * x.2.1, x.2.2) := rfl

/-- The inverse scaling is an isometry of `plane Q`. -/
def planeScalOrth (Q : QuadraticForm K E) (u : Kˣ) : orth (plane Q) :=
  ⟨planeScal u, fun x => by
    change plane Q (planeScal u x) = plane Q x
    rw [plane_eval, plane_eval]
    simp only [planeScal_apply]
    rw [show (u : K) * x.1 * (((u⁻¹ : Kˣ) : K) * x.2.1) =
      ((u : K) * ((u⁻¹ : Kˣ) : K)) * (x.1 * x.2.1) by ring,
      units_mul_inv_val u, one_mul]⟩

theorem planeScalOrth_apply (Q : QuadraticForm K E) (u : Kˣ) (x : PlaneSpace K E) :
    (planeScalOrth Q u).val x =
      ((u : K) * x.1, ((u⁻¹ : Kˣ) : K) * x.2.1, x.2.2) := rfl

theorem planeScalOrth_inv_apply (Q : QuadraticForm K E) (u : Kˣ) (a b : K) (z : E) :
    ((planeScalOrth Q u)⁻¹).val (a, b, z) =
      (((u⁻¹ : Kˣ) : K) * a, (u : K) * b, z) := by
  change (planeScal u).symm (a, b, z) = _
  rfl

/-- The commutator of the inverse scaling and the coordinate swap is a
diagonal scaling by a square in the derived orthogonal group. -/
def planeDiagSq (Q : QuadraticForm K E) (u : Kˣ) : Omega (plane Q) :=
  ⟨⁅planeScalOrth Q u, planeSwapOrth Q⁆,
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩

theorem planeDiagSq_apply (Q : QuadraticForm K E) (u : Kˣ) (a b : K) (z : E) :
    (planeDiagSq Q u).val.val (a, b, z) =
      ((u : K) ^ 2 * a, ((u⁻¹ : Kˣ) : K) ^ 2 * b, z) := by
  change ((⁅planeScalOrth Q u, planeSwapOrth Q⁆ : orth (plane Q)).val) (a, b, z) = _
  rw [commutatorElement_def]
  change (planeScalOrth Q u).val ((planeSwapOrth Q).val
    (((planeScalOrth Q u)⁻¹).val ((planeSwapOrth Q).val (a, b, z)))) = _
  rw [planeSwapOrth_apply, planeScalOrth_inv_apply,
    planeSwapOrth_apply, planeScalOrth_apply]
  apply Prod.ext
  · change (u : K) * ((u : K) * a) = (u : K) ^ 2 * a
    ring
  · apply Prod.ext
    · change ((u⁻¹ : Kˣ) : K) * (((u⁻¹ : Kˣ) : K) * b) =
        ((u⁻¹ : Kˣ) : K) ^ 2 * b
      ring
    · rfl

theorem planeDiagSq_left (Q : QuadraticForm K E) (u : Kˣ) :
    (planeDiagSq Q u).val.val (left K E) = ((u : K) ^ 2, 0, 0) := by
  rw [show left K E = ((1 : K), (0 : K), (0 : E)) from rfl, planeDiagSq_apply]
  simp

/-- The `push` translation along an anisotropic residual vector is an
element of the derived orthogonal group for every residual vector. -/
def pushOmega (Q : QuadraticForm K E) (h : Q.Anisotropic)
    (hpol : ∀ v : E, v ≠ 0 → ∃ z : E, polar Q v z ≠ 0) (x : E) : Omega (plane Q) :=
  ⟨push Q x, push_mem_of_anisotropic_exact Q h hpol x⟩

/-- The conjugate of `push` by the coordinate swap. -/
def swapPushOmega (Q : QuadraticForm K E) (h : Q.Anisotropic)
    (hpol : ∀ v : E, v ≠ 0 → ∃ z : E, polar Q v z ≠ 0) (x : E) : Omega (plane Q) :=
  ⟨planeSwapOrth Q * push Q x * (planeSwapOrth Q)⁻¹,
    Subgroup.Normal.conj_mem (H:=Omega (plane Q)) _
      (push_mem_of_anisotropic_exact Q h hpol x) (planeSwapOrth Q)⟩

theorem planeSwapOrth_mul_self' (Q : QuadraticForm K E) :
    planeSwapOrth Q * planeSwapOrth Q = 1 := planeSwapOrth_mul_self Q

theorem swapPushOmega_left (Q : QuadraticForm K E) (h : Q.Anisotropic)
    (hpol : ∀ v : E, v ≠ 0 → ∃ z : E, polar Q v z ≠ 0) (x : E) :
    (swapPushOmega Q h hpol x).val.val (left K E) = (1, - Q x, x) := by
  change ((planeSwapOrth Q * push Q x * (planeSwapOrth Q)⁻¹).val) (left K E) = _
  have hinner : ((planeSwapOrth Q)⁻¹).val (left K E) = right K E := by
    rw [planeSwapOrth_inv, planeSwapOrth_apply]
    rfl
  rw [act_mul]
  change (planeSwapOrth Q * push Q x).val (((planeSwapOrth Q)⁻¹).val (left K E)) = _
  rw [hinner, act_mul, push_right, planeSwapOrth_apply]
  rfl

/-- The orbit point obtained from a scaling and a swapped translation. -/
def orbitPoint (Q : QuadraticForm K E) (h : Q.Anisotropic)
    (hpol : ∀ v : E, v ≠ 0 → ∃ z : E, polar Q v z ≠ 0) (u : Kˣ) (x : E) :
    Omega (plane Q) :=
  planeDiagSq Q u * swapPushOmega Q h hpol x

theorem orbitPoint_left (Q : QuadraticForm K E) (h : Q.Anisotropic)
    (hpol : ∀ v : E, v ≠ 0 → ∃ z : E, polar Q v z ≠ 0) (u : Kˣ) (x : E) :
    (orbitPoint Q h hpol u x).val.val (left K E) =
      ((u : K) ^ 2, ((u⁻¹ : Kˣ) : K) ^ 2 * (- Q x), x) := by
  have h1 : (orbitPoint Q h hpol u x).val.val (left K E) =
      (planeDiagSq Q u).val.val ((swapPushOmega Q h hpol x).val.val (left K E)) := by
    rw [orbitPoint]
    change ((planeDiagSq Q u).val * (swapPushOmega Q h hpol x).val).val (left K E) = _
    rw [act_mul]
  rw [h1, swapPushOmega_left]
  change (planeDiagSq Q u).val.val (1, - Q x, x) = _
  rw [planeDiagSq_apply]
  apply Prod.ext
  · change (u : K) ^ 2 * 1 = (u : K) ^ 2
    ring
  · apply Prod.ext
    · rfl
    · rfl

theorem inv_sq_val (u : Kˣ) :
    ((((u⁻¹ : Kˣ) : K)) ^ 2) = (((u : K) ^ 2)⁻¹) := by
  rw [show ((u⁻¹ : Kˣ) : K) = (u : K)⁻¹ from Units.val_inv_eq_inv_val u]
  rw [inv_pow]

/-- The action of the derived orthogonal group of `plane Q` on the plane
space itself. -/
instance omegaPlaneAction (Q : QuadraticForm K E) :
    MulAction (Omega (plane Q)) (PlaneSpace K E) where
  smul g x := g.val.val x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Replacing the residual coordinate of a plane by `Space K E 0`. -/
def planeResEquiv : PlaneSpace K E ≃ₗ[K] PlaneSpace K (Space K E 0) where
  toFun x := (x.1, x.2.1, (emptyBlock (K:=K) (E:=E)) x.2.2)
  invFun x := (x.1, x.2.1, (emptyBlock (K:=K) (E:=E)).symm x.2.2)
  left_inv x := by rcases x with ⟨a,b,z⟩; simp
  right_inv x := by rcases x with ⟨a,b,w⟩; simp
  map_add' x y := by rcases x with ⟨a,b,z⟩; rcases y with ⟨a',b',z'⟩; simp
  map_smul' c x := by rcases x with ⟨a,b,z⟩; simp

/-- The plane of `Q` and the one-plane paired model have the same form. -/
theorem planeResEquiv_form (Q : QuadraticForm K E) (x : PlaneSpace K E) :
    form Q 1 ((planeResEquiv (K:=K) (E:=E)).trans (insertPair K E 0) x) =
      plane Q x := by
  rcases x with ⟨a,b,z⟩
  change form Q 1 (insertPair K E 0 (a, b, (emptyBlock (K:=K) (E:=E)) z)) =
    plane Q (a, b, z)
  rw [insert_eval Q]
  rw [plane_eval, plane_eval, empty_eval]

/-- The singular vectors of `plane Q` and of `form Q 1` are in bijection. -/
def planeSingEquiv (Q : QuadraticForm K E) :
    Singular (plane Q) ≃ Singular (form Q 1) := by
  let e : PlaneSpace K E ≃ₗ[K] Space K E 1 :=
    (planeResEquiv (K:=K) (E:=E)).trans (insertPair K E 0)
  refine
    { toFun := fun y => ⟨e y.val, ?_, ?_⟩
      invFun := fun y => ⟨e.symm y.val, ?_, ?_⟩
      left_inv := fun y => Subtype.ext (e.symm_apply_apply y.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  · rw [planeResEquiv_form Q y.val]
    exact y.property.1
  · intro h
    exact y.property.2 (e.injective (by rw [h, map_zero]))
  · have hform : plane Q (e.symm y.val) = form Q 1 y.val := by
      rw [← planeResEquiv_form Q (e.symm y.val), e.apply_symm_apply]
    rw [hform]
    exact y.property.1
  · intro h
    exact y.property.2 (by
      have h0 : e (e.symm y.val) = e 0 := by rw [h, map_zero]
      rwa [e.apply_symm_apply, map_zero] at h0)

theorem planeSingEquiv_apply (Q : QuadraticForm K E) (y : Singular (plane Q)) :
    (planeSingEquiv Q y).val =
      ((planeResEquiv (K:=K) (E:=E)).trans (insertPair K E 0)) y.val := rfl

section Finite
variable [Finite K] [Finite E]

/-- The orbit of the left coordinate vector under `Omega (plane Q)`. -/
def planeOrbit (Q : QuadraticForm K E) : Set (PlaneSpace K E) :=
  MulAction.orbit (Omega (plane Q)) (left K E)

/-- The stabilizer of the left coordinate vector in `Omega (plane Q)`. -/
def planeStab (Q : QuadraticForm K E) : Subgroup (Omega (plane Q)) :=
  MulAction.stabilizer (Omega (plane Q)) (left K E)

omit [Finite K] [Finite E] in
theorem omega_plane_card_eq_orbit_mul_stab (Q : QuadraticForm K E) :
    Nat.card (Omega (plane Q)) =
      Nat.card (planeOrbit Q) * Nat.card (planeStab Q) := by
  classical
  have h2 : (planeStab Q).index = Nat.card (planeOrbit Q) := by
    rw [show (planeStab Q).index =
      Nat.card (Omega (plane Q) ⧸ planeStab Q) from rfl]
    change Nat.card (Omega (plane Q) ⧸
      MulAction.stabilizer (Omega (plane Q)) (left K E)) = _
    rw [← Nat.card_congr
      (MulAction.orbitEquivQuotientStabilizer (Omega (plane Q)) (left K E))]
    rfl
  have h := (planeStab Q).index_mul_card
  rw [h2] at h
  exact h.symm

omit [Finite K] [Finite E] in
/-- Membership of an orbit point in the orbit of `left`. -/
theorem orbitPoint_mem_orbit (Q : QuadraticForm K E) (h : Q.Anisotropic)
    (hpol : ∀ v : E, v ≠ 0 → ∃ z : E, polar Q v z ≠ 0) (u : Kˣ) (x : E) :
    (orbitPoint Q h hpol u x).val.val (left K E) ∈ planeOrbit Q := by
  refine ⟨orbitPoint Q h hpol u x, ?_⟩
  rfl

omit [Finite K] [Finite E] in
/-- A product of a push and a lifted derived isometry fixes the left
coordinate. -/
theorem push_lift_fixes_left (Q : QuadraticForm K E) (h : Q.Anisotropic)
    (hpol : ∀ v : E, v ≠ 0 → ∃ z : E, polar Q v z ≠ 0) (x : E) (k : Omega Q) :
    ((pushOmega Q h hpol x).val * (liftOmega Q k).val).val (left K E) = left K E := by
  change ((push Q x) * (liftHom Q k.val)).val (left K E) = left K E
  rw [act_mul, lift_left, push_left]

/-- The stabilizer of `left` contains a copy of `E × Omega Q`. -/
theorem stab_card_ge (Q : QuadraticForm K E) (h : Q.Anisotropic)
    (hpol : ∀ v : E, v ≠ 0 → ∃ z : E, polar Q v z ≠ 0) :
    Nat.card E * Nat.card (Omega Q) ≤ Nat.card (planeStab Q) := by
  classical
  let g : Multiplicative E × Omega Q → Omega (plane Q) := fun p =>
    pushOmega Q h hpol (Multiplicative.toAdd p.1) * liftOmega Q p.2
  have hfix : ∀ p, g p ∈ planeStab Q := by
    intro p
    change (g p).val.val (left K E) = left K E
    exact push_lift_fixes_left Q h hpol (Multiplicative.toAdd p.1) p.2
  have hginj : Function.Injective g := by
    rintro ⟨x1,k1⟩ ⟨x2,k2⟩ he
    have horth : (pushOmega Q h hpol (Multiplicative.toAdd x1) * liftOmega Q k1).val =
        (pushOmega Q h hpol (Multiplicative.toAdd x2) * liftOmega Q k2).val :=
      congrArg Subtype.val he
    have hmul : pushHom Q x1 * liftHom Q k1.val =
        pushHom Q x2 * liftHom Q k2.val := by
      exact horth
    have h2 : (pushHom Q x2)⁻¹ * pushHom Q x1 =
        liftHom Q k2.val * (liftHom Q k1.val)⁻¹ := by
      calc (pushHom Q x2)⁻¹ * pushHom Q x1
          = (pushHom Q x2)⁻¹ * (pushHom Q x1 * liftHom Q k1.val) *
              (liftHom Q k1.val)⁻¹ := by group
        _ = (pushHom Q x2)⁻¹ * (pushHom Q x2 * liftHom Q k2.val) *
              (liftHom Q k1.val)⁻¹ := by rw [hmul]
        _ = liftHom Q k2.val * (liftHom Q k1.val)⁻¹ := by group
    have hstep : pushHom Q (x2⁻¹ * x1) =
        liftHom Q (k2.val * k1.val⁻¹) := by
      rw [map_mul, map_inv, map_mul (liftHom Q), map_inv]
      exact h2
    have hx : x2⁻¹ * x1 = 1 := by
      apply pushHom_eq_one_of_mem_lift Q
      exact ⟨k2.val * k1.val⁻¹, hstep.symm⟩
    have hxeq : x1 = x2 := by
      have := congrArg (fun z => x2 * z) hx
      simpa [mul_assoc] using this
    have hk : k1 = k2 := by
      rw [hxeq] at hmul
      have hcancel : liftHom Q k1.val = liftHom Q k2.val :=
        mul_left_cancel hmul
      have hkv : k1.val = k2.val := liftHom_injective Q hcancel
      exact Subtype.ext hkv
    exact Prod.ext hxeq hk
  have hinj : Function.Injective
      (fun p : Multiplicative E × Omega Q => (⟨g p, hfix p⟩ : planeStab Q)) := by
    intro p1 p2 he
    exact hginj (congrArg Subtype.val he)
  have hle := Nat.card_le_card_of_injective
    (fun p : Multiplicative E × Omega Q => (⟨g p, hfix p⟩ : planeStab Q)) hinj
  rw [Nat.card_prod] at hle
  have hEcard : Nat.card (Multiplicative E) = Nat.card E :=
    Nat.card_congr
      { toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd,
        left_inv := fun x => by cases x; rfl, right_inv := fun x => rfl }
  rwa [hEcard] at hle

/-- The orbit of `left` has at least `(#squares) * |E|` elements. -/
theorem orbit_card_ge (Q : QuadraticForm K E) (h : Q.Anisotropic)
    (hpol : ∀ v : E, v ≠ 0 → ∃ z : E, polar Q v z ≠ 0) :
    Nat.card (squaresSub K) * Nat.card E ≤ Nat.card (planeOrbit Q) := by
  classical
  let root : squaresSub K → Kˣ := fun t => Classical.choose t.property
  have hroot : ∀ t : squaresSub K, ((root t : Kˣ) : K) ^ 2 = ((t : Kˣ) : K) := by
    intro t
    have h := Classical.choose_spec t.property
    have hval := congrArg (fun z : Kˣ => (z : K)) h
    simpa [squareHom, root] using hval
  let F : squaresSub K × E → planeOrbit Q := fun p =>
    ⟨(orbitPoint Q h hpol (root p.1) p.2).val.val (left K E),
      orbitPoint_mem_orbit Q h hpol (root p.1) p.2⟩
  have hF : Function.Injective F := by
    rintro ⟨t1,x1⟩ ⟨t2,x2⟩ he
    have hvec : (orbitPoint Q h hpol (root t1) x1).val.val (left K E) =
        (orbitPoint Q h hpol (root t2) x2).val.val (left K E) :=
      congrArg Subtype.val he
    rw [orbitPoint_left, orbitPoint_left] at hvec
    have hx : x1 = x2 := congrArg (fun v : PlaneSpace K E => v.2.2) hvec
    have hfirst := congrArg (fun v : PlaneSpace K E => v.1) hvec
    have ht : ((t1 : Kˣ) : K) = ((t2 : Kˣ) : K) := by
      rw [← hroot t1, ← hroot t2]
      exact hfirst
    have ht' : t1 = t2 := by
      apply Subtype.ext
      apply Units.ext
      exact ht
    exact Prod.ext ht' hx
  have hle := Nat.card_le_card_of_injective F hF
  rwa [Nat.card_prod] at hle

/-- The number of singular vectors of `plane Q`. -/
theorem singular_plane_card (Q : QuadraticForm K E) (h : Q.Anisotropic) :
    Nat.card (Singular (plane Q)) = (Nat.card K - 1) * (Nat.card E + 1) := by
  have hcard : Nat.card (Singular (plane Q)) = Nat.card (Singular (form Q 1)) :=
    Nat.card_congr (planeSingEquiv Q)
  rw [hcard]
  have hn : Nat.card (Null (form Q 1)) = (Nat.card K - 1) * (Nat.card E + 1) + 1 := by
    have h := null_number Q h 0
    simpa [Nat.pow_one, Nat.pow_zero] using h
  have hsc := singular_card (form Q 1)
  rw [hn] at hsc
  omega

/-- A finite field has at least half as many squares as nonzero elements. -/
theorem squares_card_ge : Nat.card K - 1 ≤ 2 * Nat.card (squaresSub K) := by
  have hcard := Subgroup.index_mul_card (squaresSub K)
  have hun : Nat.card Kˣ = Nat.card K - 1 := Nat.card_units K
  rw [hun] at hcard
  have hidx := squaresSub_index_le_two K
  calc Nat.card K - 1 = (squaresSub K).index * Nat.card (squaresSub K) := hcard.symm
    _ ≤ 2 * Nat.card (squaresSub K) := Nat.mul_le_mul_right _ hidx

/-- Over a finite field of odd characteristic there is an element `w` for
which `w^2 + 1` is not a square.  The proof counts the solutions of
`y^2 = w^2 + 1`: they are in bijection with the unit group, while a square
root for every `w` would inject the field into them. -/
theorem exists_sq_add_one_not_square (K : Type) [Field K] [Finite K]
    (h2 : (2 : K) ≠ 0) :
    ∃ w : K, ¬ ∃ t : K, t ^ 2 = w ^ 2 + 1 := by
  classical
  by_contra h
  push Not at h
  let S := {p : K × K // p.2 ^ 2 = p.1 ^ 2 + 1}
  let f : Kˣ → S := fun u =>
    ⟨(((u : K)⁻¹ - (u : K)) / (2 : K), ((u : K)⁻¹ + (u : K)) / (2 : K)), by
      change (((u : K)⁻¹ + (u : K)) / (2 : K)) ^ 2 =
        (((u : K)⁻¹ - (u : K)) / (2 : K)) ^ 2 + 1
      have hu : (u : K) ≠ 0 := Units.ne_zero u
      field_simp
      ring⟩
  let g : S → Kˣ := fun p =>
    Units.mk0 (p.val.2 - p.val.1) (by
      intro h0
      have hprod : (p.val.2 - p.val.1) * (p.val.2 + p.val.1) = 1 := by
        calc (p.val.2 - p.val.1) * (p.val.2 + p.val.1)
            = p.val.2 ^ 2 - p.val.1 ^ 2 := by ring
          _ = 1 := by rw [p.property]; ring
      rw [h0, zero_mul] at hprod
      exact one_ne_zero hprod.symm)
  have hfg : Function.LeftInverse g f := by
    intro u
    apply Units.ext
    dsimp only [g, f]
    change ((u : K)⁻¹ + (u : K)) / (2 : K) - ((u : K)⁻¹ - (u : K)) / (2 : K) = (u : K)
    field_simp
    ring
  have hgf : Function.RightInverse g f := by
    intro p
    apply Subtype.ext
    obtain ⟨⟨x, y⟩, hxy⟩ := p
    dsimp only [g, f]
    change (((y - x)⁻¹ - (y - x)) / (2 : K), ((y - x)⁻¹ + (y - x)) / (2 : K)) = (x, y)
    have hprod : (y - x) * (y + x) = 1 := by
      calc (y - x) * (y + x) = y ^ 2 - x ^ 2 := by ring
        _ = 1 := by rw [show y ^ 2 = x ^ 2 + 1 from hxy]; ring
    have hinv : (y - x)⁻¹ = y + x := inv_eq_of_mul_eq_one_right hprod
    rw [hinv]
    ext <;> field_simp <;> ring
  have hcard : Nat.card S = Nat.card K - 1 := by
    have hbij : Function.Bijective f := ⟨hfg.injective, hgf.surjective⟩
    have hc := Nat.card_congr (Equiv.ofBijective f hbij)
    rw [← hc]
    exact Nat.card_units K
  let g0 : K → S := fun w =>
    ⟨(w, Classical.choose (h w)), by
      change (Classical.choose (h w)) ^ 2 = w ^ 2 + 1
      exact Classical.choose_spec (h w)⟩
  have hinj : Function.Injective g0 := fun a b hab =>
    congrArg (fun p : S => p.val.1) hab
  have hle : Nat.card K ≤ Nat.card S := Nat.card_le_card_of_injective g0 hinj
  have hcardK : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  omega

theorem exists_sq_add_not_square (K : Type) [Field K] [Finite K]
    (h2 : (2 : K) ≠ 0) {c : K} (hc : c ≠ 0) :
    ∃ w : K, ¬ ∃ t : K, t ^ 2 = w ^ 2 + c := by
  by_cases hcsq : ∃ s : K, s ^ 2 = c
  · obtain ⟨s, hs⟩ := hcsq
    have hs0 : s ≠ 0 := by intro e; rw [e, zero_pow two_ne_zero] at hs; exact hc hs.symm
    obtain ⟨w0, hw0⟩ := exists_sq_add_one_not_square (K := K) h2
    refine ⟨s * w0, ?_⟩
    rintro ⟨t, ht⟩
    apply hw0
    refine ⟨t / s, ?_⟩
    rw [div_pow, ht, mul_pow, ← hs]
    field_simp
  · refine ⟨0, ?_⟩
    rintro ⟨t, ht⟩
    apply hcsq
    exact ⟨t, by simpa using ht⟩

variable [Finite K] [Finite E]

/-- In an anisotropic binary residual space over an odd-characteristic
finite field there is an element of the derived orthogonal group of the
plane whose image of the left coordinate vector has a nonsquare first
coordinate and nonzero second coordinate. -/
theorem exists_orbit_nonsquare_with (Q : QuadraticForm K E) (h : Q.Anisotropic)
    (hs : Module.finrank K E = 2) (h2 : (2 : K) ≠ 0) :
    ∃ g : Omega (plane Q), (¬ ∃ t : K, t ^ 2 = (g.val.val (left K E)).1) ∧
      (g.val.val (left K E)).2.1 ≠ 0 := by
  classical
  have hcardE : Nat.card E = Nat.card K ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := E), hs]
  have hq1 : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hE1 : 1 < Nat.card E := by rw [hcardE]; exact one_lt_pow₀ hq1 (by decide)
  haveI : Nontrivial E := Finite.one_lt_card_iff_nontrivial.mp hE1
  obtain ⟨x, hx⟩ : ∃ x : E, x ≠ 0 := exists_ne 0
  have hQx : Q x ≠ 0 := fun e => hx (h x e)
  have hperpcard : Nat.card (perp Q x) = Nat.card K := perp_count Q h hcardE hx
  haveI : Nontrivial (perp Q x) := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    rw [hperpcard]; exact hq1
  obtain ⟨z, hz0⟩ := exists_ne (0 : perp Q x)
  have hz : z.val ≠ 0 := fun e => hz0 (Subtype.ext e)
  have hQz : Q z.val ≠ 0 := fun e => hz (h _ e)
  have hxz : polar Q x z.val = 0 := z.property
  have hpol : ∀ v : E, v ≠ 0 → ∃ w : E, polar Q v w ≠ 0 := by
    intro v hv
    by_contra hcon
    push Not at hcon
    have hmem : polar Q x v = 0 := by
      rw [polar_comm]
      exact hcon x
    have hzero : v ∈ perp Q x := by
      change polar Q x v = 0
      exact hmem
    have hvv : polar Q v v = 0 := hcon v
    rw [polar_self, two_smul] at hvv
    have h2q : (2 : K) * Q v = 0 := by
      rw [two_mul]
      exact hvv
    have hQv : Q v = 0 := by
      rcases mul_eq_zero.mp h2q with e | e
      · exact absurd e h2
      · exact e
    exact hv (h v hQv)
  have hc : Q z.val * Q x ≠ 0 := mul_ne_zero hQz hQx
  obtain ⟨w, hw⟩ := exists_sq_add_not_square (K := K) h2 hc
  let α : K := (1 - w) / Q x
  have hα : 1 - α * Q x = w := by
    dsimp only [α]
    field_simp
    ring
  let y : E := α • x + z.val
  have hpol_yx : polar Q y x = 2 * α * Q x := by
    dsimp only [y]
    rw [polar_add_left, polar_smul_left]
    have hzx : polar Q z.val x = 0 := by rw [polar_comm]; exact hxz
    rw [hzx, add_zero, polar_self, two_smul, smul_eq_mul]
    ring
  have hQy : Q y = α ^ 2 * Q x + Q z.val := by
    dsimp only [y]
    rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, polar_smul_left, hxz, smul_zero, add_zero]
    rw [smul_eq_mul, pow_two]
  let g : Omega (plane Q) :=
    pushOmega Q h hpol y * orbitPoint Q h hpol (1 : Kˣ) x
  have hg : g.val.val (left K E) =
      (1 - (polar Q y x + Q y * (- Q x)), - Q x, x + (- Q x) • y) := by
    change ((push Q y) * (orbitPoint Q h hpol (1 : Kˣ) x).val).val (left K E) = _
    rw [act_mul, orbitPoint_left]
    simp only [Units.val_one, inv_one, one_pow, one_mul]
    rw [push_eval]
  have hfirst : (g.val.val (left K E)).1 = w ^ 2 + (Q z.val * Q x) := by
    rw [hg, hpol_yx, hQy]
    have hexp : 1 - (2 * α * Q x + (α ^ 2 * Q x + Q z.val) * (- Q x)) =
        (1 - α * Q x) ^ 2 + Q z.val * Q x := by ring
    rw [hexp, hα]
  refine ⟨g, ?_, ?_⟩
  · rw [hfirst]
    exact hw
  · rw [hg]
    exact neg_ne_zero.mpr hQx

/-- In an anisotropic binary residual space over an odd-characteristic
finite field there is an element of the derived orthogonal group of the
plane whose image of the left coordinate vector has a nonsquare first
coordinate. -/
theorem exists_orbit_nonsquare (Q : QuadraticForm K E) (h : Q.Anisotropic)
    (hs : Module.finrank K E = 2) (h2 : (2 : K) ≠ 0) :
    ∃ g : Omega (plane Q), ¬ ∃ t : K, t ^ 2 = (g.val.val (left K E)).1 := by
  obtain ⟨g, hg, _⟩ := exists_orbit_nonsquare_with Q h hs h2
  exact ⟨g, hg⟩

/-- Action of the swapped translation on an arbitrary vector: it fixes the
first coordinate and translates the residual coordinate by a multiple of
that first coordinate. -/
theorem swapPushOmega_apply (Q : QuadraticForm K E) (h : Q.Anisotropic)
    (hpol : ∀ v : E, v ≠ 0 → ∃ z : E, polar Q v z ≠ 0) (x : E)
    (p : PlaneSpace K E) :
    (swapPushOmega Q h hpol x).val.val p =
      (p.1, p.2.1 - (polar Q x p.2.2 + Q x * p.1), p.2.2 + p.1 • x) := by
  rcases p with ⟨a, b, z⟩
  change ((planeSwapOrth Q * push Q x * (planeSwapOrth Q)⁻¹).val) (a, b, z) = _
  have hinner : ((planeSwapOrth Q)⁻¹).val (a, b, z) = (b, a, z) := by
    rw [planeSwapOrth_inv]
    rfl
  rw [act_mul]
  change (planeSwapOrth Q * push Q x).val (((planeSwapOrth Q)⁻¹).val (a, b, z)) = _
  rw [hinner, act_mul, push_eval, planeSwapOrth_apply]

/-- In an anisotropic binary residual space over an odd-characteristic
finite field the derived plane orbit contains points in both square
classes of first coordinate, so it has at least `(q - 1) * |E|`
elements. -/
theorem planeOrbit_card_ge_of_finrank_two (Q : QuadraticForm K E)
    (h : Q.Anisotropic) (hs : Module.finrank K E = 2) (h2 : (2 : K) ≠ 0) :
    (Nat.card K - 1) * Nat.card E ≤ Nat.card (planeOrbit Q) := by
  classical
  have hpol : ∀ v : E, v ≠ 0 → ∃ z : E, polar Q v z ≠ 0 :=
    standard_nondeg Q h hs (by omega) (fun hh => by omega)
  obtain ⟨g0, hg0ns, hg0b⟩ := exists_orbit_nonsquare_with Q h hs h2
  set v0 : PlaneSpace K E := g0.val.val (left K E) with hv0
  set a0 : K := v0.1 with ha0def
  set b0 : K := v0.2.1 with hb0def
  set z0 : E := v0.2.2 with hz0def
  have hb0 : b0 ≠ 0 := hg0b
  have hns : ¬ ∃ t : K, t ^ 2 = a0 := hg0ns
  have ha0 : a0 ≠ 0 := by
    intro e
    exact hns ⟨0, by rw [e]; norm_num⟩
  let root : squaresSub K → Kˣ := fun t => Classical.choose t.property
  have hroot : ∀ t : squaresSub K,
      ((root t : Kˣ) : K) ^ 2 = ((t : Kˣ) : K) := by
    intro t
    have hh := Classical.choose_spec t.property
    have hval := congrArg (fun z : Kˣ => (z : K)) hh
    simpa [squareHom, root] using hval
  let F0 : squaresSub K × E → planeOrbit Q := fun p =>
    ⟨(orbitPoint Q h hpol (root p.1) p.2).val.val (left K E),
      orbitPoint_mem_orbit Q h hpol (root p.1) p.2⟩
  have hF0 : Function.Injective F0 := by
    rintro ⟨t1, x1⟩ ⟨t2, x2⟩ he
    have hvec : (orbitPoint Q h hpol (root t1) x1).val.val (left K E) =
        (orbitPoint Q h hpol (root t2) x2).val.val (left K E) :=
      congrArg Subtype.val he
    rw [orbitPoint_left, orbitPoint_left] at hvec
    have hx : x1 = x2 := congrArg (fun v : PlaneSpace K E => v.2.2) hvec
    have hfirst := congrArg (fun v : PlaneSpace K E => v.1) hvec
    have ht : ((t1 : Kˣ) : K) = ((t2 : Kˣ) : K) := by
      rw [← hroot t1, ← hroot t2]
      exact hfirst
    have ht' : t1 = t2 := by
      apply Subtype.ext
      apply Units.ext
      exact ht
    exact Prod.ext ht' hx
  let G : squaresSub K × E → Omega (plane Q) := fun p =>
    let u := root p.1
    let sc : K := a0 * ((p.1 : Kˣ) : K)
    let x : E := sc⁻¹ • (p.2 - z0)
    swapPushOmega Q h hpol x * (planeDiagSq Q u * g0)
  let F1 : squaresSub K × E → planeOrbit Q := fun p =>
    ⟨(G p).val.val (left K E), ⟨G p, rfl⟩⟩
  have hGval : ∀ p : squaresSub K × E,
      (G p).val.val (left K E) =
        (swapPushOmega Q h hpol
            ((a0 * ((p.1 : Kˣ) : K))⁻¹ • (p.2 - z0))).val.val
          ((planeDiagSq Q (root p.1)).val.val (g0.val.val (left K E))) := by
    intro p
    let u := root p.1
    let sc : K := a0 * ((p.1 : Kˣ) : K)
    let x : E := sc⁻¹ • (p.2 - z0)
    change ((swapPushOmega Q h hpol x).val *
      ((planeDiagSq Q u).val * g0.val)).val (left K E) = _
    rw [act_mul, act_mul]
  have hmid : ∀ p : squaresSub K × E,
      (planeDiagSq Q (root p.1)).val.val (g0.val.val (left K E)) =
        (((root p.1 : Kˣ) : K) ^ 2 * a0,
          ((root p.1 : Kˣ)⁻¹ : Kˣ).val ^ 2 * b0, z0) := by
    intro p
    have hv : g0.val.val (left K E) = (a0, b0, z0) := rfl
    rw [hv]
    exact planeDiagSq_apply Q (root p.1) a0 b0 z0
  have hfirst1 : ∀ p : squaresSub K × E,
      ((G p).val.val (left K E)).1 = a0 * ((p.1 : Kˣ) : K) := by
    intro p
    rw [hGval p, swapPushOmega_apply, hmid p]
    dsimp only
    rw [hroot p.1]
    ring
  have hthird1 : ∀ p : squaresSub K × E,
      ((G p).val.val (left K E)).2.2 = p.2 := by
    intro p
    rw [hGval p, swapPushOmega_apply, hmid p]
    dsimp only
    have hat : ((root p.1 : Kˣ) : K) ^ 2 * a0 = a0 * ((p.1 : Kˣ) : K) := by
      rw [hroot p.1, mul_comm]
    rw [hat]
    have hne : a0 * ((p.1 : Kˣ) : K) ≠ 0 :=
      mul_ne_zero ha0 (Units.ne_zero (p.1 : Kˣ))
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    abel
  have hF1 : Function.Injective F1 := by
    rintro ⟨t1, z1⟩ ⟨t2, z2⟩ he
    have hvec : (G (t1, z1)).val.val (left K E) = (G (t2, z2)).val.val (left K E) :=
      congrArg Subtype.val he
    have hfirst := congrArg (fun v : PlaneSpace K E => v.1) hvec
    try simp only [] at hfirst
    rw [hfirst1 (t1, z1), hfirst1 (t2, z2)] at hfirst
    have ht : ((t1 : Kˣ) : K) = ((t2 : Kˣ) : K) :=
      mul_left_cancel₀ ha0 hfirst
    have ht' : t1 = t2 := by
      apply Subtype.ext
      apply Units.ext
      exact ht
    have hthird := congrArg (fun v : PlaneSpace K E => v.2.2) hvec
    try simp only [] at hthird
    rw [hthird1 (t1, z1), hthird1 (t2, z2)] at hthird
    exact Prod.ext ht' hthird
  have hdisj : ∀ p q : squaresSub K × E,
      (F0 p).val ≠ (F1 q).val := by
    intro p q he
    have hfp := congrArg (fun v : PlaneSpace K E => v.1) he
    try simp only [] at hfp
    have h0first : (F0 p).val.1 = ((p.1 : Kˣ) : K) := by
      change ((orbitPoint Q h hpol (root p.1) p.2).val.val (left K E)).1 = _
      rw [orbitPoint_left, hroot p.1]
    have h1first : (F1 q).val.1 = a0 * ((q.1 : Kˣ) : K) := by
      change ((G q).val.val (left K E)).1 = _
      exact hfirst1 q
    rw [h0first, h1first] at hfp
    apply hns
    refine ⟨((root p.1 : Kˣ) : K) / ((root q.1 : Kˣ) : K), ?_⟩
    rw [div_pow, hroot p.1, hroot q.1, hfp]
    have hq0 : ((q.1 : Kˣ) : K) ≠ 0 := Units.ne_zero (q.1 : Kˣ)
    field_simp
  let F : (squaresSub K × E) ⊕ (squaresSub K × E) → planeOrbit Q :=
    Sum.elim F0 F1
  have hF : Function.Injective F := by
    intro a b hab
    cases a with
    | inl a1 =>
      cases b with
      | inl b1 => exact congrArg Sum.inl (hF0 hab)
      | inr b2 =>
        exact absurd (congrArg Subtype.val hab) (hdisj a1 b2)
    | inr a2 =>
      cases b with
      | inl b1 =>
        exact absurd (congrArg Subtype.val hab).symm (hdisj b1 a2)
      | inr b2 => exact congrArg Sum.inr (hF1 hab)
  have hcard := Nat.card_le_card_of_injective F hF
  simp only [Nat.card_sum, Nat.card_prod] at hcard
  have hsqeq := squares_card_eq_of_odd K h2
  calc (Nat.card K - 1) * Nat.card E
      = 2 * (Nat.card (squaresSub K) * Nat.card E) := by
        rw [hsqeq]; ring
    _ = Nat.card (squaresSub K) * Nat.card E +
          Nat.card (squaresSub K) * Nat.card E := by ring
    _ ≤ Nat.card (planeOrbit Q) := hcard

/-- The derived orthogonal group of an anisotropic space of dimension at most
two has index at most four. -/
theorem omega_index_aniso_le_four {Q : QuadraticForm K E} (h : Q.Anisotropic) {s : ℕ}
    (hs : Module.finrank K E = s) (hl : s ≤ 2) (hc : s = 1 → (2 : K) ≠ 0) :
    (Omega Q).index ≤ 4 := by
  have hMpos : 0 < Nat.card (Omega Q) := by
    haveI : Nonempty (Omega Q) := ⟨1⟩
    exact Nat.card_pos
  interval_cases s
  · have hb := base_size (Q := Q) h hs (by omega) hc
    have h1 : Nat.card (orth Q) = 1 := by simpa [baseSize] using hb
    have hmul := (Omega Q).index_mul_card
    rw [h1] at hmul
    have hdvd : (Omega Q).index ∣ 1 := ⟨Nat.card (Omega Q), hmul.symm⟩
    exact (Nat.le_of_dvd (by decide) hdvd).trans (by decide)
  · have hb := base_size (Q := Q) h hs (by omega) hc
    have h2 : Nat.card (orth Q) = 2 := by simpa [baseSize] using hb
    have hmul := (Omega Q).index_mul_card
    rw [h2] at hmul
    have hle : (Omega Q).index ≤ (Omega Q).index * Nat.card (Omega Q) :=
      Nat.le_mul_of_pos_right _ hMpos
    omega
  · have hcard : Nat.card E = Nat.card K ^ 2 := by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := E), hs]
    exact omega_index_aniso_plane_le_four h hcard

/-- When the residual space has one element, the anisotropic index is one. -/
theorem omega_index_aniso_of_card_one {Q : QuadraticForm K E} (h : Q.Anisotropic)
    (hR : Nat.card E = 1) : (Omega Q).index ≤ 1 := by
  have hq1 : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hpow := Module.natCard_eq_pow_finrank (K := K) (V := E)
  rw [hR] at hpow
  have hs0 : Module.finrank K E = 0 := by
    by_contra hne
    have hge1 : 1 ≤ Module.finrank K E := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne)
    have hle : Nat.card K ≤ Nat.card K ^ Module.finrank K E := by
      calc Nat.card K = Nat.card K ^ 1 := (pow_one _).symm
        _ ≤ Nat.card K ^ Module.finrank K E := Nat.pow_le_pow_right (by omega) hge1
    omega
  have hb := base_size (Q := Q) h hs0 (by omega) (fun hh => by omega)
  have h1 : Nat.card (orth Q) = 1 := by simpa [baseSize] using hb
  have hmul := (Omega Q).index_mul_card
  rw [h1] at hmul
  have hdvd : (Omega Q).index ∣ 1 := ⟨Nat.card (Omega Q), hmul.symm⟩
  exact Nat.le_of_dvd (by decide) hdvd

/-- The derived orthogonal group of `plane Q` has index at most twelve in
the full orthogonal group, for an anisotropic residual form of dimension at
most two. -/
theorem plane_index_le_twelve {Q : QuadraticForm K E} (h : Q.Anisotropic) {s : ℕ}
    (hs : Module.finrank K E = s) (hl : s ≤ 2) (hc : s = 1 → (2 : K) ≠ 0) :
    (Omega (plane Q)).index ≤ 12 := by
  have hpol : ∀ v : E, v ≠ 0 → ∃ z : E, polar Q v z ≠ 0 :=
    standard_nondeg Q h hs hl hc
  have hr : Regular Q := fun x hx _ => h x hx
  let I := (Omega (plane Q)).index
  let S := Nat.card (Singular (plane Q))
  let R := Nat.card E
  let O := Nat.card (orth Q)
  let IQ := (Omega Q).index
  let M := Nat.card (Omega Q)
  let Sq := Nat.card (squaresSub K)
  let q := Nat.card K
  have hsize : I * Nat.card (Omega (plane Q)) = Nat.card (orth (plane Q)) :=
    (Omega (plane Q)).index_mul_card
  have hplane : Nat.card (orth (plane Q)) = S * (R * O) := plane_size Q hr
  have hM : IQ * M = O := (Omega Q).index_mul_card
  have hΩcard : Nat.card (Omega (plane Q)) = Nat.card (planeOrbit Q) * Nat.card (planeStab Q) :=
    omega_plane_card_eq_orbit_mul_stab Q
  have horb : Sq * R ≤ Nat.card (planeOrbit Q) := orbit_card_ge Q h hpol
  have hst : R * M ≤ Nat.card (planeStab Q) := stab_card_ge Q h hpol
  have hsing : S = (q - 1) * (R + 1) := singular_plane_card Q h
  have hsq : q - 1 ≤ 2 * Sq := squares_card_ge
  have hIQ : IQ ≤ 4 := omega_index_aniso_le_four h hs hl hc
  have hRpos : 0 < R := by
    haveI : Nonempty E := ⟨0⟩
    exact Nat.card_pos
  have hMpos : 0 < M := by
    haveI : Nonempty (Omega Q) := ⟨1⟩
    exact Nat.card_pos
  have hΩge : Sq * R * (R * M) ≤ Nat.card (Omega (plane Q)) := by
    rw [hΩcard]
    have h := Nat.mul_le_mul horb hst
    simpa [mul_assoc] using h
  have h1 : I * (Sq * R * (R * M)) ≤ S * R * IQ * M := by
    calc I * (Sq * R * (R * M))
        ≤ I * Nat.card (Omega (plane Q)) := Nat.mul_le_mul_left _ hΩge
      _ = Nat.card (orth (plane Q)) := hsize
      _ = S * (R * O) := hplane
      _ = S * R * IQ * M := by
          rw [show O = IQ * M from hM.symm]
          ring
  have h2 : (I * (Sq * R)) * (R * M) ≤ (S * IQ) * (R * M) := by
    have e1 : I * (Sq * R * (R * M)) = (I * (Sq * R)) * (R * M) := by ring
    have e2 : S * R * IQ * M = (S * IQ) * (R * M) := by ring
    rw [e1, e2] at h1
    exact h1
  have hRMpos : 0 < R * M := Nat.mul_pos hRpos hMpos
  have h3 : I * (Sq * R) ≤ S * IQ := Nat.le_of_mul_le_mul_right h2 hRMpos
  have h4 : I * (Sq * R) ≤ Sq * (2 * (R + 1) * IQ) := by
    calc I * (Sq * R) ≤ S * IQ := h3
      _ = (q - 1) * (R + 1) * IQ := by rw [hsing]
      _ ≤ (2 * Sq) * (R + 1) * IQ :=
          Nat.mul_le_mul (Nat.mul_le_mul hsq le_rfl) le_rfl
      _ = Sq * (2 * (R + 1) * IQ) := by ring
  have hSqpos : 0 < Sq := by
    haveI : Nonempty (squaresSub K) := ⟨1⟩
    exact Nat.card_pos
  have h5 : I * R ≤ 2 * (R + 1) * IQ := by
    have e1 : I * (Sq * R) = (I * R) * Sq := by ring
    have e2 : Sq * (2 * (R + 1) * IQ) = (2 * (R + 1) * IQ) * Sq := by ring
    rw [e1, e2] at h4
    exact Nat.le_of_mul_le_mul_right h4 hSqpos
  by_cases hR1 : R = 1
  · have hIQ1 : IQ ≤ 1 := omega_index_aniso_of_card_one h hR1
    rw [hR1] at h5
    have hIle : I ≤ 4 := by omega
    omega
  · have hR2 : 2 ≤ R := by omega
    have hIR : I * R ≤ 12 * R := by
      calc I * R ≤ 2 * (R + 1) * IQ := h5
        _ ≤ 2 * (R + 1) * 4 := Nat.mul_le_mul_left _ hIQ
        _ = 8 * R + 8 := by ring
        _ ≤ 12 * R := by omega
    exact Nat.le_of_mul_le_mul_right hIR hRpos

/-- In characteristic two the plane derived index is at most two for every
anisotropic residual form of dimension at most two. -/
theorem plane_index_le_two_of_char_two {Q : QuadraticForm K E} (h : Q.Anisotropic) {s : ℕ}
    (hs : Module.finrank K E = s) (hl : s ≤ 2) (hc : s = 1 → (2 : K) ≠ 0)
    (h2 : (2 : K) = 0) :
    (Omega (plane Q)).index ≤ 2 := by
  have hpol : ∀ v : E, v ≠ 0 → ∃ z : E, polar Q v z ≠ 0 :=
    standard_nondeg Q h hs hl hc
  have hr : Regular Q := fun x hx _ => h x hx
  let I := (Omega (plane Q)).index
  let S := Nat.card (Singular (plane Q))
  let R := Nat.card E
  let O := Nat.card (orth Q)
  let IQ := (Omega Q).index
  let M := Nat.card (Omega Q)
  let Sq := Nat.card (squaresSub K)
  let q := Nat.card K
  have hsize : I * Nat.card (Omega (plane Q)) = Nat.card (orth (plane Q)) :=
    (Omega (plane Q)).index_mul_card
  have hplane : Nat.card (orth (plane Q)) = S * (R * O) := plane_size Q hr
  have hM : IQ * M = O := (Omega Q).index_mul_card
  have hΩcard : Nat.card (Omega (plane Q)) = Nat.card (planeOrbit Q) * Nat.card (planeStab Q) :=
    omega_plane_card_eq_orbit_mul_stab Q
  have horb : Sq * R ≤ Nat.card (planeOrbit Q) := orbit_card_ge Q h hpol
  have hst : R * M ≤ Nat.card (planeStab Q) := stab_card_ge Q h hpol
  have hsing : S = (q - 1) * (R + 1) := singular_plane_card Q h
  have hsqeq : q - 1 = Sq := by
    have hcard := Subgroup.index_mul_card (squaresSub K)
    have hun : Nat.card Kˣ = Nat.card K - 1 := Nat.card_units K
    rw [hun, squaresSub_index_eq_one_of_char_two K h2, one_mul] at hcard
    exact hcard.symm
  have hRpos : 0 < R := Nat.card_pos
  have hMpos : 0 < M := by
    haveI : Nonempty (Omega Q) := ⟨1⟩
    exact Nat.card_pos
  have hSqpos : 0 < Sq := by
    haveI : Nonempty (squaresSub K) := ⟨1⟩
    exact Nat.card_pos
  have hΩge : Sq * R * (R * M) ≤ Nat.card (Omega (plane Q)) := by
    rw [hΩcard]
    have hh := Nat.mul_le_mul horb hst
    simpa [mul_assoc] using hh
  have h1 : I * (Sq * R * (R * M)) ≤ S * R * IQ * M := by
    calc I * (Sq * R * (R * M))
        ≤ I * Nat.card (Omega (plane Q)) := Nat.mul_le_mul_left _ hΩge
      _ = Nat.card (orth (plane Q)) := hsize
      _ = S * (R * O) := hplane
      _ = S * R * IQ * M := by
          rw [show O = IQ * M from hM.symm]
          ring
  have h2' : (I * (Sq * R)) * (R * M) ≤ (S * IQ) * (R * M) := by
    have e1 : I * (Sq * R * (R * M)) = (I * (Sq * R)) * (R * M) := by ring
    have e2 : S * R * IQ * M = (S * IQ) * (R * M) := by ring
    rw [e1, e2] at h1
    exact h1
  have hRMpos : 0 < R * M := Nat.mul_pos hRpos hMpos
  have h3 : I * (Sq * R) ≤ S * IQ := Nat.le_of_mul_le_mul_right h2' hRMpos
  have h4 : I * (Sq * R) ≤ Sq * ((R + 1) * IQ) := by
    calc I * (Sq * R) ≤ S * IQ := h3
      _ = (q - 1) * (R + 1) * IQ := by rw [hsing]
      _ = Sq * ((R + 1) * IQ) := by rw [hsqeq]; ring
  have h5 : I * R ≤ (R + 1) * IQ := by
    have e1 : I * (Sq * R) = (I * R) * Sq := by ring
    have e2 : Sq * ((R + 1) * IQ) = ((R + 1) * IQ) * Sq := by ring
    rw [e1, e2] at h4
    exact Nat.le_of_mul_le_mul_right h4 hSqpos
  interval_cases s
  · have hR1 : R = 1 := by
      have hpow := Module.natCard_eq_pow_finrank (K := K) (V := E)
      rw [hs] at hpow
      simpa [R] using hpow
    have hIQ1 : IQ ≤ 1 := omega_index_aniso_of_card_one h hR1
    have hle : I ≤ 2 * IQ := by simpa [hR1] using h5
    have hle2 : 2 * IQ ≤ 2 := by
      have := Nat.mul_le_mul_left 2 hIQ1
      simpa using this
    omega
  · exact (hc rfl h2).elim
  · have hcardE : Nat.card E = q ^ 2 := by
      have hpow := Module.natCard_eq_pow_finrank (K := K) (V := E)
      rw [hs] at hpow
      simpa [q] using hpow
    have hIQ2 : IQ ≤ 2 := omega_index_aniso_plane_le_two_of_char_two (Q := Q) h hcardE h2
    have hq2 : 2 ≤ q := by
      haveI : Nontrivial K := inferInstance
      exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    have hR : R = q ^ 2 := hcardE
    have hR4 : 4 ≤ R := by
      rw [hR]
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq2 2
    by_contra hI
    have hI3 : 3 ≤ I := by omega
    have hle : I * R ≤ (R + 1) * 2 :=
      h5.trans (Nat.mul_le_mul_left (R + 1) hIQ2)
    have h3R : 3 * R ≤ (R + 1) * 2 :=
      (Nat.mul_le_mul_right R hI3).trans hle
    omega

/-- In a nondegenerate space of dimension at least three, a nonzero singular
vector has an orthogonal pair of vectors in its hyperplane with nonzero
pairing. -/
theorem exists_perp_pair {V : Type} [AddCommGroup V] [Module K V] [Finite V]
    (q : QuadraticForm K V) (hnd : Nondeg q) {x : V} (hx : x ≠ 0)
    (hdim : 3 ≤ Module.finrank K V) :
    ∃ z' z'' : V, polar q x z' = 0 ∧ polar q x z'' = 0 ∧ polar q z' z'' = 1 := by
  let W0 : Submodule K V := perpSub q (spanLine (K := K) x)
  have hnot : ∃ z' z'' : V, z' ∈ W0 ∧ z'' ∈ W0 ∧ polar q z' z'' ≠ 0 := by
    by_contra hcon
    have hzero : ∀ z' z'' : V, z' ∈ W0 → z'' ∈ W0 → polar q z' z'' = 0 := by
      intro z' z'' h1 h2
      by_contra hne
      exact hcon ⟨z', z'', h1, h2, hne⟩
    have hhalf := finrank_le_half_of_polar_zero q hnd W0
      (fun z' hz' z'' hz'' => hzero z' z'' hz' hz'')
    have hspan : Module.finrank K (spanLine (K := K) x) = 1 := by
      rw [spanLine]
      exact finrank_span_singleton hx
    have hfrW : Module.finrank K W0 + 1 = Module.finrank K V := by
      have h := finrank_perpSub q hnd (spanLine (K := K) x)
      rw [hspan] at h
      exact h
    omega
  obtain ⟨z', z'', hz'mem, hz''mem, hpair⟩ := hnot
  have hxperp : ∀ z : V, z ∈ W0 → polar q x z = 0 := by
    intro z hz
    have h1 := (mem_perp_iff q z (spanLine (K := K) x)).mp hz
      x (Submodule.mem_span_singleton_self x)
    rw [polar_comm]
    exact h1
  refine ⟨z', ((polar q z' z'')⁻¹) • z'', ?_, ?_, ?_⟩
  · exact hxperp z' hz'mem
  · rw [polar_smul_right, hxperp z'' hz''mem, smul_zero]
  · rw [polar_smul_right, smul_eq_mul]
    exact inv_mul_cancel₀ hpair

/-- A finite field with more than two elements has an element avoiding zero
and a prescribed element. -/
theorem exists_ne_zero_ne (hcard : 2 < Nat.card K) (a : K) :
    ∃ t : K, t ≠ 0 ∧ t ≠ a := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  have hcard' : 2 < Fintype.card K := by simpa [Nat.card_eq_fintype_card] using hcard
  by_contra hcon
  have hsub : (Finset.univ : Finset K) ⊆ {0, a} := by
    intro x _
    by_cases hx : x = 0
    · simp [hx]
    · have hxa : x = a := by
        by_contra hne
        exact hcon ⟨x, hx, hne⟩
      simp [hxa]
  have hle := Finset.card_le_card hsub
  have h2le : ({0, a} : Finset K).card ≤ 2 := by
    calc ({0, a} : Finset K).card ≤ ({a} : Finset K).card + 1 :=
          Finset.card_insert_le _ _
      _ = 2 := by simp
  rw [Finset.card_univ] at hle
  omega

/-- In residual dimension zero and with more than two scalars, every vector
of the plane space is a sum of two nonsingular vectors. -/
theorem plane_sum_nonsingular_of_finrank_zero (Q : QuadraticForm K E)
    (hdim0 : Module.finrank K E = 0) (hcard : 2 < Nat.card K) :
    ∀ y : PlaneSpace K E, ∃ u v : PlaneSpace K E,
      plane Q u ≠ 0 ∧ plane Q v ≠ 0 ∧ y = u + v := by
  have hE1 : Nat.card E = 1 := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := E), hdim0, pow_zero]
  have hsub : Subsingleton E := (Nat.card_eq_one_iff_unique.mp hE1).1
  have hplane : ∀ y : PlaneSpace K E, plane Q y = y.1 * y.2.1 := by
    rintro ⟨a,b,z⟩
    rw [plane_eval, show z = 0 from Subsingleton.elim z 0, map_zero, add_zero]
  rintro ⟨a,b,z⟩
  obtain ⟨a1, ha10, ha1a⟩ := exists_ne_zero_ne hcard a
  obtain ⟨b1, hb10, hb1b⟩ := exists_ne_zero_ne hcard b
  let a2 := a - a1
  let b2 := b - b1
  have ha2 : a2 ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1a)
  have hb2 : b2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hb1b)
  refine ⟨(a1, b1, 0), (a2, b2, z), ?_, ?_, ?_⟩
  · rw [hplane]
    exact mul_ne_zero ha10 hb10
  · rw [hplane]
    exact mul_ne_zero ha2 hb2
  · apply Prod.ext
    · change a = a1 + a2
      show a = a1 + (a - a1)
      rw [add_comm, sub_add_cancel]
    · apply Prod.ext
      · change b = b1 + b2
        show b = b1 + (b - b1)
        rw [add_comm, sub_add_cancel]
      · change z = 0 + z
        rw [zero_add]

/-- Transporting the plane-space decomposition to the one-plane model. -/
theorem form_one_sum_nonsingular (Q : QuadraticForm K E)
    (hdim0 : Module.finrank K E = 0) (hcard : 2 < Nat.card K)
    (x : Space K E 1) :
    ∃ u v : Space K E 1,
      form Q 1 u ≠ 0 ∧ form Q 1 v ≠ 0 ∧ x = u + v := by
  let e : PlaneSpace K E ≃ₗ[K] Space K E 1 :=
    (planeResEquiv (K:=K) (E:=E)).trans (insertPair K E 0)
  obtain ⟨u', v', hu', hv', hy⟩ :=
    plane_sum_nonsingular_of_finrank_zero Q hdim0 hcard (e.symm x)
  refine ⟨e u', e v', ?_, ?_, ?_⟩
  · rw [show form Q 1 (e u') = plane Q u' from planeResEquiv_form Q u']
    exact hu'
  · rw [show form Q 1 (e v') = plane Q v' from planeResEquiv_form Q v']
    exact hv'
  · have h' := congrArg e hy
    simpa [map_add] using h'

/-- Every `push` along `form Q 1` lies in the derived orthogonal group of
`plane (form Q 1)`, outside the exceptional binary residual-zero case. -/
theorem push_form_one_mem_Omega {Q : QuadraticForm K E} (h : Q.Anisotropic) {s : ℕ}
    (hs : Module.finrank K E = s) (hl : s ≤ 2) (hc : s = 1 → (2 : K) ≠ 0)
    (hnex : ¬ (Nat.card K = 2 ∧ Module.finrank K E = 0)) (x : Space K E 1) :
    push (form Q 1) x ∈ Omega (plane (form Q 1)) := by
  have hnd : Nondeg (form Q 1) := form_nondeg (Q := Q) h hs hl hc 1
  by_cases hx : form Q 1 x = 0
  · by_cases hx0 : x = 0
    · subst hx0
      rw [push_zero]
      exact Subgroup.one_mem _
    · by_cases hdim0 : Module.finrank K E = 0
      · have hcard : 2 < Nat.card K := by
          have hk1 : 1 < Nat.card K :=
            Finite.one_lt_card_iff_nontrivial.mpr inferInstance
          by_contra hle
          have hK2 : Nat.card K = 2 := by omega
          exact hnex ⟨hK2, hdim0⟩
        obtain ⟨u, v, hu, hv, huv⟩ :=
          form_one_sum_nonsingular Q hdim0 hcard x
        have hpushu : push (form Q 1) u ∈ Omega (plane (form Q 1)) :=
          push_mem_of_nonsingular (form Q 1) hnd hu
        have hpushv : push (form Q 1) v ∈ Omega (plane (form Q 1)) :=
          push_mem_of_nonsingular (form Q 1) hnd hv
        have hsum : push (form Q 1) x =
            push (form Q 1) u * push (form Q 1) v := by
          rw [huv, push_add]
        rw [hsum]
        exact (Omega (plane (form Q 1))).mul_mem hpushu hpushv
      · have hdim : 3 ≤ Module.finrank K (Space K E 1) := by
          rw [space_finrank (K := K) (E := E) 1]
          have hpos : 1 ≤ Module.finrank K E :=
            Nat.succ_le_of_lt (Nat.pos_of_ne_zero hdim0)
          omega
        obtain ⟨z', z'', hxz', hxz'', hzz⟩ :=
          exists_perp_pair (form Q 1) hnd hx0 hdim
        have hmem := root_mem (plane (form Q 1))
          (u := mid K x) (v := left K (Space K E 1))
          (w := mid K z') (z := mid K z'')
          (by rw [mid_eval]; exact hx)
          (left_zero (form Q 1))
          (by simp [mid])
          (by rw [mid_pair]; exact hxz')
          (by simp [mid])
          (by simp [mid])
          (by rw [mid_pair]; exact hxz'')
          (by rw [mid_pair]; exact hzz)
          (1 : K)
        simpa [push] using hmem
  · exact push_mem_of_nonsingular (form Q 1) hnd hx

omit [Finite K] [Finite E] in
/-- The index of the derived orthogonal group is unchanged by the linear
equivalence between the plane of `form Q 1` and `form Q 2`. -/
theorem form_two_index_eq_plane (Q : QuadraticForm K E) :
    (Omega (form Q 2)).index = (Omega (plane (form Q 1))).index := by
  let e := insertPair K E 1
  have hform : ∀ x : PlaneSpace K (Space K E 1),
      form Q 2 (e x) = plane (form Q 1) x := fun x => insert_eval Q x
  let oe : orth (plane (form Q 1)) ≃* orth (form Q 2) :=
    changeOrth (plane (form Q 1)) (form Q 2) e hform
  have hmap : commutator (orth (form Q 2)) =
      (commutator (orth (plane (form Q 1)))).map oe.toMonoidHom := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr oe.surjective]
    rfl
  rw [show Omega (form Q 2) =
      (commutator (orth (plane (form Q 1)))).map oe.toMonoidHom from hmap]
  exact Subgroup.index_map_equiv (H := Omega (plane (form Q 1))) oe

omit [Finite K] [Finite E] in
/-- If `Omega (plane q)` is transitive on singular vectors, the orbit of the
left coordinate vector is the full singular set. -/
theorem orbit_card_eq_singular_of_transNull (q : QuadraticForm K E)
    (ht : TransNull (plane q)) :
    Nat.card (planeOrbit q) = Nat.card (Singular (plane q)) := by
  have hleft_sing : plane q (left K E) = 0 ∧ left K E ≠ 0 :=
    ⟨left_zero q, fun h => one_ne_zero (α := K) (congrArg Prod.fst h)⟩
  have hset : planeOrbit q = {y : PlaneSpace K E | plane q y = 0 ∧ y ≠ 0} := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨?_, ?_⟩
      · change plane q (g.val.val (left K E)) = 0
        rw [g.val.property (left K E)]
        exact hleft_sing.1
      · change g.val.val (left K E) ≠ 0
        intro h0
        exact hleft_sing.2 (g.val.val.map_eq_zero_iff.mp h0)
    · rintro ⟨hy, hy0⟩
      exact ht ⟨left K E, hleft_sing.1, hleft_sing.2⟩ ⟨y, hy, hy0⟩
  rw [hset]
  change Nat.card {y : PlaneSpace K E // plane q y = 0 ∧ y ≠ 0} =
    Nat.card (Singular (plane q))
  rfl

/-- The two-plane model has derived-orthogonal index at most twelve. -/
theorem form_two_index_le_twelve {Q : QuadraticForm K E} (h : Q.Anisotropic) {s : ℕ}
    (hs : Module.finrank K E = s) (hl : s ≤ 2) (hc : s = 1 → (2 : K) ≠ 0) :
    (Omega (form Q 2)).index ≤ 12 := by
  rw [form_two_index_eq_plane Q]
  by_cases hsex : Nat.card K = 2 ∧ Module.finrank K E = 0
  · obtain ⟨hK2, hdim0⟩ := hsex
    let q : QuadraticForm K (Space K E 1) := form Q 1
    have htrans2 : TransNull (form Q 2) := residual_trans Q h 0
    have he : ∀ x : Space K E 2,
        plane (form Q 1) ((insertPair K E 1).symm x) = form Q 2 x := by
      intro x
      have hh := insert_eval Q ((insertPair K E 1).symm x)
      rw [← hh, LinearEquiv.apply_symm_apply]
    have htrans : TransNull (plane (form Q 1)) :=
      change_trans (form Q 2) (plane (form Q 1))
        (insertPair K E 1).symm he htrans2
    have hsing_eq : Nat.card (Singular (plane (form Q 1))) =
        Nat.card (Singular (form Q 2)) := by
      refine Nat.card_congr (Equiv.subtypeEquiv (insertPair K E 1).toEquiv ?_)
      intro x
      change (plane (form Q 1) x = 0 ∧ x ≠ 0) ↔
        (form Q 2 (insertPair K E 1 x) = 0 ∧ insertPair K E 1 x ≠ 0)
      have hx : form Q 2 (insertPair K E 1 x) = plane (form Q 1) x :=
        insert_eval Q x
      constructor
      · rintro ⟨h0, hn⟩
        refine ⟨?_, ?_⟩
        · rw [hx]; exact h0
        · intro h
          apply hn
          have := congrArg (insertPair K E 1).symm h
          simpa using this
      · rintro ⟨h0, hn⟩
        refine ⟨?_, ?_⟩
        · rw [← hx]; exact h0
        · intro h
          apply hn
          simpa using congrArg (insertPair K E 1) h
    have hR1 : Nat.card E = 1 := by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := E), hdim0, pow_zero]
    have hnull : Nat.card (Null (form Q 2)) = 10 := by
      have hh := null_number Q h 1
      rw [hK2, hR1] at hh
      norm_num at hh
      exact hh
    have hsing9 : Nat.card (Singular (form Q 2)) = 9 := by
      have hsc := singular_card (form Q 2)
      rw [hnull] at hsc
      omega
    have hOrbCard : Nat.card (planeOrbit (form Q 1)) = 9 := by
      rw [orbit_card_eq_singular_of_transNull (form Q 1) htrans]
      rw [hsing_eq]
      exact hsing9
    have hStabPos : 0 < Nat.card (planeStab (form Q 1)) := by
      haveI : Nonempty (planeStab (form Q 1)) := ⟨1⟩
      exact Nat.card_pos
    have hΩ9 : 9 ≤ Nat.card (Omega (plane (form Q 1))) := by
      rw [omega_plane_card_eq_orbit_mul_stab (form Q 1)]
      calc 9 = 9 * 1 := (mul_one 9).symm
        _ ≤ 9 * Nat.card (planeStab (form Q 1)) :=
            Nat.mul_le_mul_left 9 (Nat.succ_le_of_lt hStabPos)
        _ = Nat.card (planeOrbit (form Q 1)) * Nat.card (planeStab (form Q 1)) := by
            rw [hOrbCard]
    let e1 := insertPair K E 1
    have hform1 : ∀ x : PlaneSpace K (Space K E 1),
        form Q 2 (e1 x) = plane (form Q 1) x := fun x => insert_eval Q x
    let oe : orth (plane (form Q 1)) ≃* orth (form Q 2) :=
      changeOrth (plane (form Q 1)) (form Q 2) e1 hform1
    have horth_eq : Nat.card (orth (plane (form Q 1))) =
        Nat.card (orth (form Q 2)) := Nat.card_congr oe.toEquiv
    have h72 : Nat.card (orth (form Q 2)) = 72 := by
      have heq := exact_order (Q := Q) h hdim0 (by omega) (fun hh => by omega) 2
      rw [hK2] at heq
      rw [heq]
      norm_num [total, baseSize, volume, factor]
    have hsize := (Omega (plane (form Q 1))).index_mul_card
    have hb := Nat.mul_le_mul_left (Omega (plane (form Q 1))).index hΩ9
    rw [hsize, horth_eq, h72] at hb
    omega
  · have hpush := push_form_one_mem_Omega (Q := Q) h hs hl hc hsex
    have hle := omega_index_plane_le_of_push (form Q 1)
      (form_regular Q (fun x hx _ => h x hx) 1)
      (exists_singular_form Q 0)
      (⊤ : Subgroup (Multiplicative (Space K E 1)))
      (fun x _ => hpush x.toAdd)
    have htop : (⊤ : Subgroup (Multiplicative (Space K E 1))).index = 1 :=
      Subgroup.index_eq_one.mpr rfl
    have hidx1 : (Omega (form Q 1)).index = (Omega (plane Q)).index := by
      let e1 : PlaneSpace K E ≃ₗ[K] Space K E 1 :=
        (planeResEquiv (K := K) (E := E)).trans (insertPair K E 0)
      have hform1 : ∀ x : PlaneSpace K E, form Q 1 (e1 x) = plane Q x :=
        fun x => planeResEquiv_form Q x
      let oe : orth (plane Q) ≃* orth (form Q 1) :=
        changeOrth (plane Q) (form Q 1) e1 hform1
      have hmap : commutator (orth (form Q 1)) =
          (commutator (orth (plane Q))).map oe.toMonoidHom := by
        rw [map_commutator_eq, MonoidHom.range_eq_top.mpr oe.surjective]
        rfl
      rw [show Omega (form Q 1) =
          (commutator (orth (plane Q))).map oe.toMonoidHom from hmap]
      exact Subgroup.index_map_equiv (H := Omega (plane Q)) oe
    calc (Omega (plane (form Q 1))).index
        ≤ (⊤ : Subgroup (Multiplicative (Space K E 1))).index *
            (Omega (form Q 1)).index := hle
      _ = (Omega (form Q 1)).index := by rw [htop, one_mul]
      _ = (Omega (plane Q)).index := hidx1
      _ ≤ 12 := plane_index_le_twelve (Q := Q) h hs hl hc



/-- A finite field with two elements has characteristic two. -/
theorem two_eq_zero_of_card_eq_two {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = 2) : (2 : K) = 0 := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  have hcast : (Nat.card K : K) = 0 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_card_eq_zero K
  rw [hK] at hcast
  simpa using hcast

/-- A finite field with four elements has characteristic two. -/
theorem two_eq_zero_of_card_eq_four {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = 4) : (2 : K) = 0 := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  have hcast : (Nat.card K : K) = 0 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_card_eq_zero K
  rw [hK] at hcast
  have h4 : (4 : K) = 0 := by simpa using hcast
  have hsq : (2 : K) * (2 : K) = 0 := by
    rw [← h4]
    norm_num
  exact (mul_eq_zero.mp hsq).elim id id

/-- Over an odd-characteristic finite field the plane derived index is at
most four for every anisotropic residual form of dimension at most two. -/
theorem plane_index_le_four_of_odd {Q : QuadraticForm K E} (h : Q.Anisotropic) {s : ℕ}
    (hs : Module.finrank K E = s) (hl : s ≤ 2) (hc : s = 1 → (2 : K) ≠ 0)
    (h2 : (2 : K) ≠ 0) :
    (Omega (plane Q)).index ≤ 4 := by
  have hpol : ∀ v : E, v ≠ 0 → ∃ z : E, polar Q v z ≠ 0 :=
    standard_nondeg Q h hs hl hc
  have hr : Regular Q := fun x hx _ => h x hx
  let I := (Omega (plane Q)).index
  let S := Nat.card (Singular (plane Q))
  let R := Nat.card E
  let O := Nat.card (orth Q)
  let IQ := (Omega Q).index
  let M := Nat.card (Omega Q)
  let Sq := Nat.card (squaresSub K)
  let q := Nat.card K
  have hsize : I * Nat.card (Omega (plane Q)) = Nat.card (orth (plane Q)) :=
    (Omega (plane Q)).index_mul_card
  have hplane : Nat.card (orth (plane Q)) = S * (R * O) := plane_size Q hr
  have hM : IQ * M = O := (Omega Q).index_mul_card
  have hΩcard : Nat.card (Omega (plane Q)) =
      Nat.card (planeOrbit Q) * Nat.card (planeStab Q) :=
    omega_plane_card_eq_orbit_mul_stab Q
  have horb : Sq * R ≤ Nat.card (planeOrbit Q) := orbit_card_ge Q h hpol
  have hst : R * M ≤ Nat.card (planeStab Q) := stab_card_ge Q h hpol
  have hsing : S = (q - 1) * (R + 1) := singular_plane_card Q h
  have hsq : q - 1 ≤ 2 * Sq := squares_card_ge
  have hRpos : 0 < R := by
    haveI : Nonempty E := ⟨0⟩
    exact Nat.card_pos
  have hMpos : 0 < M := by
    haveI : Nonempty (Omega Q) := ⟨1⟩
    exact Nat.card_pos
  have hSqpos : 0 < Sq := by
    haveI : Nonempty (squaresSub K) := ⟨1⟩
    exact Nat.card_pos
  have hq3 : 3 ≤ Nat.card K := by
    have h1 : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    by_contra hlt
    have hK2 : Nat.card K = 2 := by omega
    exact h2 (two_eq_zero_of_card_eq_two hK2)
  have hΩge : Sq * R * (R * M) ≤ Nat.card (Omega (plane Q)) := by
    rw [hΩcard]
    have hh := Nat.mul_le_mul horb hst
    simpa [mul_assoc] using hh
  have h1 : I * (Sq * R * (R * M)) ≤ S * R * IQ * M := by
    calc I * (Sq * R * (R * M))
        ≤ I * Nat.card (Omega (plane Q)) := Nat.mul_le_mul_left _ hΩge
      _ = Nat.card (orth (plane Q)) := hsize
      _ = S * (R * O) := hplane
      _ = S * R * IQ * M := by
          rw [show O = IQ * M from hM.symm]
          ring
  have h2' : (I * (Sq * R)) * (R * M) ≤ (S * IQ) * (R * M) := by
    have e1 : I * (Sq * R * (R * M)) = (I * (Sq * R)) * (R * M) := by ring
    have e2 : S * R * IQ * M = (S * IQ) * (R * M) := by ring
    rw [e1, e2] at h1
    exact h1
  have hRMpos : 0 < R * M := Nat.mul_pos hRpos hMpos
  have h3 : I * (Sq * R) ≤ S * IQ := Nat.le_of_mul_le_mul_right h2' hRMpos
  have h4 : I * (Sq * R) ≤ Sq * (2 * (R + 1) * IQ) := by
    calc I * (Sq * R) ≤ S * IQ := h3
      _ = (q - 1) * (R + 1) * IQ := by rw [hsing]
      _ ≤ (2 * Sq) * (R + 1) * IQ :=
          Nat.mul_le_mul (Nat.mul_le_mul hsq le_rfl) le_rfl
      _ = Sq * (2 * (R + 1) * IQ) := by ring
  have h5 : I * R ≤ 2 * (R + 1) * IQ := by
    have e1 : I * (Sq * R) = (I * R) * Sq := by ring
    have e2 : Sq * (2 * (R + 1) * IQ) = (2 * (R + 1) * IQ) * Sq := by ring
    rw [e1, e2] at h4
    exact Nat.le_of_mul_le_mul_right h4 hSqpos
  change I ≤ 4
  interval_cases s
  · have hR1 : R = 1 := by
      dsimp only [R]
      rw [Module.natCard_eq_pow_finrank (K := K) (V := E), hs, pow_zero]
    have hIQ1 : IQ ≤ 1 := omega_index_aniso_of_card_one h hR1
    have hle : I * 1 ≤ 2 * (1 + 1) * IQ := by simpa [hR1] using h5
    have hIQ4 : 2 * (1 + 1) * IQ ≤ 4 := by
      calc 2 * (1 + 1) * IQ = 4 * IQ := by norm_num
        _ ≤ 4 * 1 := Nat.mul_le_mul_left 4 hIQ1
        _ = 4 := by norm_num
    have hfin : I ≤ 4 := by
      calc I = I * 1 := (mul_one I).symm
        _ ≤ 2 * (1 + 1) * IQ := hle
        _ ≤ 4 := hIQ4
    exact hfin
  · have hR : R = q := by
      dsimp only [R, q]
      rw [Module.natCard_eq_pow_finrank (K := K) (V := E), hs, pow_one]
    have hIQ2 : IQ ≤ 2 := by
      have hb := base_size (Q := Q) h (s := 1) hs (by omega) hc
      have hcard2 : Nat.card (orth Q) = 2 := by simpa [baseSize] using hb
      have hmul := (Omega Q).index_mul_card
      rw [hcard2] at hmul
      have hle : IQ ≤ IQ * M := Nat.le_mul_of_pos_right IQ hMpos
      change IQ * M = 2 at hmul
      omega
    have hmul4 : I * R ≤ 4 * R + 4 := by
      calc I * R ≤ 2 * (R + 1) * IQ := h5
        _ ≤ 2 * (R + 1) * 2 := Nat.mul_le_mul_left _ hIQ2
        _ = 4 * R + 4 := by ring
    have hRge : 3 ≤ R := by rw [hR]; exact hq3
    by_cases hR5 : 5 ≤ R
    · by_contra hIgt
      have h5I : 5 ≤ I := by omega
      have hh : 5 * R ≤ 4 * R + 4 :=
        (Nat.mul_le_mul_right R h5I).trans hmul4
      omega
    · have hRle : R ≤ 4 := by omega
      have hRne4 : R ≠ 4 := by
        intro e
        rw [hR] at e
        exact h2 (two_eq_zero_of_card_eq_four e)
      have hR3 : R = 3 := by omega
      have hI5 : I ≤ 5 := by
        have hh : I * 3 ≤ 4 * 3 + 4 := by simpa [hR3] using hmul4
        omega
      have hcard48 : Nat.card (orth (plane Q)) = 48 := by
        rw [hplane, hsing]
        have hq3' : q = 3 := by rw [← hR, hR3]
        have hO2 : O = 2 := by
          have hb := base_size (Q := Q) h (s := 1) hs (by omega) hc
          simpa [O, baseSize, hq3'] using hb
        rw [hq3', hR3, hO2]
      have hdvd : I ∣ 48 := by
        rw [← hcard48]
        exact ⟨Nat.card (Omega (plane Q)), hsize.symm⟩
      by_contra hIgt
      have hI5' : I = 5 := by omega
      rw [hI5'] at hdvd
      norm_num at hdvd
  · have hR2 : R = Nat.card K ^ 2 := by
      dsimp only [R]
      rw [Module.natCard_eq_pow_finrank (K := K) (V := E), hs]
    have horb2 : (q - 1) * R ≤ Nat.card (planeOrbit Q) := by
      have hh := planeOrbit_card_ge_of_finrank_two Q h hs h2
      simpa [q, R] using hh
    have hΩge2 : (q - 1) * R * (R * M) ≤ Nat.card (Omega (plane Q)) := by
      rw [hΩcard]
      exact Nat.mul_le_mul horb2 hst
    have h2b : I * ((q - 1) * R * (R * M)) ≤ S * R * IQ * M := by
      calc I * ((q - 1) * R * (R * M))
          ≤ I * Nat.card (Omega (plane Q)) := Nat.mul_le_mul_left _ hΩge2
        _ = Nat.card (orth (plane Q)) := hsize
        _ = S * (R * O) := hplane
        _ = S * R * IQ * M := by
            rw [show O = IQ * M from hM.symm]
            ring
    have hq1 : 0 < q - 1 := by omega
    have hPpos : 0 < (q - 1) * R * M :=
      Nat.mul_pos (Nat.mul_pos hq1 hRpos) hMpos
    have hEq1 : I * ((q - 1) * R * (R * M)) =
        ((q - 1) * R * M) * (I * R) := by ring
    have hEq2 : S * R * IQ * M = ((q - 1) * R * M) * ((R + 1) * IQ) := by
      rw [hsing]
      ring
    rw [hEq1, hEq2] at h2b
    have hIR : I * R ≤ (R + 1) * IQ := Nat.le_of_mul_le_mul_left h2b hPpos
    have hR9 : 9 ≤ R := by
      rw [hR2]
      calc (9 : ℕ) = 3 ^ 2 := by norm_num
        _ ≤ Nat.card K ^ 2 := Nat.pow_le_pow_left hq3 2
    have hIQ4 : IQ ≤ 4 := omega_index_aniso_le_four (Q := Q) h hs (by omega) hc
    by_contra hIgt
    have h5I : 5 ≤ I := by omega
    have hmul4 : 5 * R ≤ 4 * R + 4 := by
      have hh := (Nat.mul_le_mul_right R h5I).trans hIR
      have hh2 := hh.trans (Nat.mul_le_mul_left (R + 1) hIQ4)
      have he : (R + 1) * 4 = 4 * R + 4 := by ring
      rwa [he] at hh2
    omega

/-- Over an odd-characteristic finite field the two-plane model has derived
index at most four. -/
theorem form_two_index_le_four_of_odd {Q : QuadraticForm K E} (h : Q.Anisotropic) {s : ℕ}
    (hs : Module.finrank K E = s) (hl : s ≤ 2) (hc : s = 1 → (2 : K) ≠ 0)
    (h2 : (2 : K) ≠ 0) :
    (Omega (form Q 2)).index ≤ 4 := by
  rw [form_two_index_eq_plane Q]
  have hnex : ¬(Nat.card K = 2 ∧ Module.finrank K E = 0) := by
    rintro ⟨hK, _⟩
    exact h2 (two_eq_zero_of_card_eq_two hK)
  have hpush := push_form_one_mem_Omega (Q := Q) h hs hl hc hnex
  have hle := omega_index_plane_le_of_push (form Q 1)
      (form_regular Q (fun x hx _ => h x hx) 1)
      (exists_singular_form Q 0)
      (⊤ : Subgroup (Multiplicative (Space K E 1)))
      (fun x _ => hpush x.toAdd)
  have htop : (⊤ : Subgroup (Multiplicative (Space K E 1))).index = 1 :=
    Subgroup.index_eq_one.mpr rfl
  have hidx1 : (Omega (form Q 1)).index = (Omega (plane Q)).index := by
    let e1 : PlaneSpace K E ≃ₗ[K] Space K E 1 :=
      (planeResEquiv (K := K) (E := E)).trans (insertPair K E 0)
    have hform1 : ∀ x : PlaneSpace K E, form Q 1 (e1 x) = plane Q x :=
      fun x => planeResEquiv_form Q x
    let oe : orth (plane Q) ≃* orth (form Q 1) :=
      changeOrth (plane Q) (form Q 1) e1 hform1
    have hmap : commutator (orth (form Q 1)) =
        (commutator (orth (plane Q))).map oe.toMonoidHom := by
      rw [map_commutator_eq, MonoidHom.range_eq_top.mpr oe.surjective]
      rfl
    rw [show Omega (form Q 1) =
        (commutator (orth (plane Q))).map oe.toMonoidHom from hmap]
    exact Subgroup.index_map_equiv (H := Omega (plane Q)) oe
  calc (Omega (plane (form Q 1))).index
      ≤ (⊤ : Subgroup (Multiplicative (Space K E 1))).index *
          (Omega (form Q 1)).index := hle
    _ = (Omega (form Q 1)).index := by rw [htop, one_mul]
    _ = (Omega (plane Q)).index := hidx1
    _ ≤ 4 := plane_index_le_four_of_odd (Q := Q) h hs hl hc h2

/-- Every paired model with at least two planes has derived-orthogonal index
at most four in odd characteristic. -/
theorem omega_index_form_le_four_of_odd {Q : QuadraticForm K E} (h : Q.Anisotropic)
    {s : ℕ} (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2 : K) ≠ 0) (h2 : (2 : K) ≠ 0)
    {d : ℕ} (hd : 2 ≤ d) :
    (Omega (form Q d)).index ≤ 4 := by
  have hb := omega_index_form_le (Q := Q) h (d - 2)
  rw [show d - 2 + 2 = d by omega] at hb
  exact hb.trans (form_two_index_le_four_of_odd (Q := Q) h hs hl hc h2)

/-- In odd characteristic the outer automorphism group is at most eight
times the field automorphism count, outside split dimension eight. -/
theorem outer_card_le_eight_of_odd {Q : QuadraticForm K E} (h : Q.Anisotropic)
    {s d : ℕ} (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2 : K) ≠ 0) (h2 : (2 : K) ≠ 0) (hd : 3 ≤ d)
    (he : ¬(d = 4 ∧ Module.finrank K E = 0)) :
    Nat.card (OuterAut (POmega Q d)) ≤ 8 * Nat.card (K ≃+* K) := by
  have hidx : (Omega (form Q d)).index ≤ 4 :=
    omega_index_form_le_four_of_odd (Q := Q) h hs hl hc h2 (by omega)
  have hfac : ((orthSemiSimHom (form Q d)).range ⊔ scalarsSub (form Q d)).index ≤
      Nat.card (RingAut K) * 2 := index_isom_scalars_le (form Q d)
  have hmain := outer_card_le_of_index_bounds (Q := Q) h hd he hidx hfac
  have hRing : Nat.card (RingAut K) = Nat.card (K ≃+* K) := rfl
  calc Nat.card (OuterAut (POmega Q d)) ≤ 4 * (Nat.card (RingAut K) * 2) := hmain
    _ = 8 * Nat.card (K ≃+* K) := by rw [hRing]; ring

omit [Finite K] in
/-- The determinant of a reflection is minus one. -/
theorem det_reflect (Q : QuadraticForm K E) {v : E} (hv : Q v ≠ 0) :
    LinearMap.det ((reflect Q hv).val : E →ₗ[K] E) = -1 := by
  classical
  let b : Module.Basis (Fin (Module.finrank K E)) K E := Module.finBasis K E
  let f : Module.Dual K E := (Q v)⁻¹ • Q.polarBilin v
  have hf : f v = 2 := by
    rw [show f v = (Q v)⁻¹ * polar Q v v from rfl, polar_self, two_smul, ← two_mul,
      mul_left_comm, inv_mul_cancel₀ hv, mul_one]
  let u : Fin (Module.finrank K E) → K := fun i => b.repr v i
  let φ : Fin (Module.finrank K E) → K := fun j => f (b j)
  let A : Matrix (Fin (Module.finrank K E)) (Fin 1) K := fun i _ => u i
  let B : Matrix (Fin 1) (Fin (Module.finrank K E)) K := fun _ j => φ j
  have hmat : LinearMap.toMatrix b b (((reflect Q hv).val : E →ₗ[K] E)) = 1 - A * B := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    rw [show ((reflect Q hv).val : E →ₗ[K] E) (b j) =
        b j - ((Q v)⁻¹ * polar Q v (b j)) • v from reflect_apply Q hv (b j)]
    rw [map_sub, map_smul]
    rw [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Matrix.sub_apply, Matrix.mul_apply]
    simp [Matrix.one_apply, A, B, u, φ, f,
      Finsupp.single_apply, eq_comm, mul_comm, mul_left_comm]
  have hBA : (B * A) 0 0 = 2 := by
    have hsum : ∑ i, f (b i) * b.repr v i = f v := by
      have hsr := b.sum_repr v
      calc ∑ i, f (b i) * b.repr v i
          = ∑ i, b.repr v i * f (b i) := by
              apply Finset.sum_congr rfl
              intro i _
              ring
        _ = f (∑ i, b.repr v i • b i) := by
              rw [map_sum]
              simp [map_smul, smul_eq_mul]
        _ = f v := by rw [hsr]
    calc (B * A) 0 0 = ∑ i, f (b i) * b.repr v i := by
          rw [Matrix.mul_apply]

      _ = f v := hsum
      _ = 2 := hf
  have hdet : Matrix.det (1 - A * B) = -1 := by
    rw [Matrix.det_one_sub_mul_comm A B, Matrix.det_fin_one]
    have h1 : (1 - B * A : Matrix (Fin 1) (Fin 1) K) 0 0 = -1 := by
      rw [Matrix.sub_apply, Matrix.one_apply_eq, hBA]
      norm_num
    rw [h1]
  rw [← LinearMap.det_toMatrix b (((reflect Q hv).val : E →ₗ[K] E))]
  rw [hmat]
  exact hdet

/-- The determinant as a homomorphism from the orthogonal group to the unit
group. -/
def detOrthHom (Q : QuadraticForm K E) : orth Q →* Kˣ where
  toFun g := LinearEquiv.det g.val
  map_one' := by
    change LinearEquiv.det (1 : E ≃ₗ[K] E) = 1
    simp
  map_mul' g h := by
    change LinearEquiv.det ((g * h).val) = LinearEquiv.det g.val * LinearEquiv.det h.val
    have hval : (g * h).val = g.val * h.val := rfl
    rw [hval, map_mul]

omit [Finite K] [Finite E] in
/-- The determinant homomorphism is trivial on the derived subgroup. -/
theorem detOrthHom_commutator_eq_one (Q : QuadraticForm K E) {g : orth Q}
    (hg : g ∈ commutator (orth Q)) : detOrthHom Q g = 1 := by
  have hle : commutator (orth Q) ≤ (detOrthHom Q).ker := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    change detOrthHom Q ⁅x, y⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  exact hle hg

omit [Finite K] in
/-- In odd characteristic a reflection gives an element of order two in the
quotient of the orthogonal group by its derived subgroup, so the derived
index is even. -/
theorem two_dvd_omega_index_of_odd (Q : QuadraticForm K E) {v : E}
    (hv : Q v ≠ 0) (h2 : (2 : K) ≠ 0) :
    2 ∣ (Omega Q).index := by
  classical
  let R : orth Q := reflect Q hv
  have hRdet : detOrthHom Q R = -1 := by
    apply Units.ext
    simp only [Units.val_neg]
    change (LinearEquiv.det R.val : K) = (-1 : K)
    rw [LinearEquiv.coe_det]
    change LinearMap.det (R.val : E →ₗ[K] E) = -1
    exact det_reflect Q hv
  have hR2 : R * R = 1 := reflect_mul_self Q hv
  have hRnot : R ∉ commutator (orth Q) := by
    intro hmem
    have h1 := detOrthHom_commutator_eq_one Q hmem
    rw [hRdet] at h1
    have hval : (-1 : K) = 1 := by
      simpa using congrArg (fun u : Kˣ => (u : K)) h1
    apply h2
    have hplus : (-1 : K) + 1 = 1 + 1 := congrArg (fun x : K => x + 1) hval
    have hzero : (-1 : K) + 1 = 0 := by ring
    have htwo : (2 : K) = 1 + 1 := by norm_num
    rw [htwo]
    exact hplus.symm.trans hzero
  let N : Subgroup (orth Q) := commutator (orth Q)
  let qR : orth Q ⧸ N := QuotientGroup.mk' N R
  have hq2 : qR * qR = 1 := by
    change QuotientGroup.mk' N (R * R) = 1
    rw [hR2, map_one]
  have hqne : qR ≠ 1 := by
    intro he
    apply hRnot
    have he' : (R : orth Q ⧸ N) = 1 := by
      simpa [qR, QuotientGroup.mk'_apply] using he
    exact (QuotientGroup.eq_one_iff R).mp he'
  have hord : orderOf qR = 2 := orderOf_eq_prime hq2 hqne
  have hdvd : 2 ∣ Nat.card (orth Q ⧸ N) := by
    rw [← hord]
    exact orderOf_dvd_natCard qR
  have hidx : (Omega Q).index = Nat.card (orth Q ⧸ N) := Subgroup.index_eq_card N
  rw [hidx]
  exact hdvd

omit [Finite K] [Finite E] in
/-- A paired model with at least one plane has a nonsingular vector. -/
theorem form_exists_nonsingular (Q : QuadraticForm K E) {d : ℕ} (hd : 1 ≤ d) :
    ∃ v : Space K E d, form Q d v ≠ 0 := by
  classical
  let i0 : Fin d := ⟨0, by omega⟩
  let e : Fin d → K := Pi.single i0 1
  have he : e ⬝ᵥ e = 1 := by
    rw [dotProduct]
    rw [Finset.sum_eq_single i0]
    · simp [e]
    · intro b _ hb
      simp [e, Pi.single_eq_of_ne hb]
    · intro hmem
      exact absurd (Finset.mem_univ i0) hmem
  refine ⟨(e, e, 0), ?_⟩
  rw [form_apply]
  simp [he]

/-- Over an odd-characteristic finite field the paired model has derived
index dividing four. -/
theorem omega_index_form_dvd_four_of_odd {Q : QuadraticForm K E} (h : Q.Anisotropic)
    {s : ℕ} (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2 : K) ≠ 0) (h2 : (2 : K) ≠ 0)
    {d : ℕ} (hd : 2 ≤ d) :
    (Omega (form Q d)).index ∣ 4 := by
  obtain ⟨v, hv⟩ := form_exists_nonsingular (Q := Q) (d := d) (by omega)
  have h2dvd : 2 ∣ (Omega (form Q d)).index :=
    two_dvd_omega_index_of_odd (Q := form Q d) hv h2
  have hle : (Omega (form Q d)).index ≤ 4 :=
    omega_index_form_le_four_of_odd (Q := Q) h hs hl hc h2 hd
  have hIne : (Omega (form Q d)).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  obtain ⟨k, hk⟩ := h2dvd
  have hkpos : 0 < k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    rw [hkz, mul_zero] at hk
    exact hIne hk
  have hkle : k ≤ 2 := by omega
  interval_cases k
  · exact ⟨2, by omega⟩
  · exact ⟨1, by omega⟩

/-- In odd characteristic the outer automorphism group divides eight times
the field automorphism count, outside split dimension eight. -/
theorem outer_card_dvd_of_odd_four {Q : QuadraticForm K E} (h : Q.Anisotropic)
    {s d : ℕ} (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2 : K) ≠ 0) (h2 : (2 : K) ≠ 0) (hd : 3 ≤ d)
    (he : ¬(d = 4 ∧ Module.finrank K E = 0)) :
    Nat.card (OuterAut (POmega Q d)) ∣ 8 * Nat.card (K ≃+* K) :=
  outer_card_dvd_of_odd (Q := Q) h hd he h2
    (omega_index_form_dvd_four_of_odd (Q := Q) h hs hl hc h2 (by omega))

/-- In the binary anisotropic residual plane the plane derived index is at most two. -/
theorem plane_index_le_two_of_card_two {Q : QuadraticForm K E} (h : Q.Anisotropic)
    (hs : Module.finrank K E = 2) (hK : Nat.card K = 2) :
    (Omega (plane Q)).index ≤ 2 := by
  have hpol : ∀ v : E, v ≠ 0 → ∃ z : E, polar Q v z ≠ 0 :=
    standard_nondeg Q h hs (by omega) (fun hh => by omega)
  have hr : Regular Q := fun x hx _ => h x hx
  let I := (Omega (plane Q)).index
  let S := Nat.card (Singular (plane Q))
  let R := Nat.card E
  let O := Nat.card (orth Q)
  let IQ := (Omega Q).index
  let M := Nat.card (Omega Q)
  let Sq := Nat.card (squaresSub K)
  let q := Nat.card K
  have hsize : I * Nat.card (Omega (plane Q)) = Nat.card (orth (plane Q)) :=
    (Omega (plane Q)).index_mul_card
  have hplane : Nat.card (orth (plane Q)) = S * (R * O) := plane_size Q hr
  have hM : IQ * M = O := (Omega Q).index_mul_card
  have hΩcard : Nat.card (Omega (plane Q)) =
      Nat.card (planeOrbit Q) * Nat.card (planeStab Q) :=
    omega_plane_card_eq_orbit_mul_stab Q
  have horb : Sq * R ≤ Nat.card (planeOrbit Q) := orbit_card_ge Q h hpol
  have hst : R * M ≤ Nat.card (planeStab Q) := stab_card_ge Q h hpol
  have hsing : S = (q - 1) * (R + 1) := singular_plane_card Q h
  have hRpos : 0 < R := Nat.card_pos
  have hMpos : 0 < M := Nat.card_pos
  have hΩge : Sq * R * (R * M) ≤ Nat.card (Omega (plane Q)) := by
    rw [hΩcard]
    have hh := Nat.mul_le_mul horb hst
    simpa [mul_assoc] using hh
  have h1 : I * (Sq * R * (R * M)) ≤ S * R * IQ * M := by
    calc I * (Sq * R * (R * M))
        ≤ I * Nat.card (Omega (plane Q)) := Nat.mul_le_mul_left _ hΩge
      _ = Nat.card (orth (plane Q)) := hsize
      _ = S * (R * O) := hplane
      _ = S * R * IQ * M := by
          rw [show O = IQ * M from hM.symm]
          ring
  have h2 : (I * (Sq * R)) * (R * M) ≤ (S * IQ) * (R * M) := by
    have e1 : I * (Sq * R * (R * M)) = (I * (Sq * R)) * (R * M) := by ring
    have e2 : S * R * IQ * M = (S * IQ) * (R * M) := by ring
    rw [e1, e2] at h1
    exact h1
  have hRMpos : 0 < R * M := Nat.mul_pos hRpos hMpos
  have h3 : I * (Sq * R) ≤ S * IQ := Nat.le_of_mul_le_mul_right h2 hRMpos
  have hIQ : IQ ≤ 2 := by
    have hcard2 : Nat.card E = Nat.card K ^ 2 := by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := E), hs]
    exact omega_index_aniso_plane_le_two_of_char_two h hcard2 (two_eq_zero hK)
  have hq : q = 2 := hK
  have hR : R = 4 := by
    change Nat.card E = 4
    rw [Module.natCard_eq_pow_finrank (K := K) (V := E), hs, hK]
    norm_num
  have hSq : Sq = 1 := by
    have hidx1 : (squaresSub K).index = 1 := squaresSub_index_eq_one_of_card_two K hK
    have hcard := Subgroup.index_mul_card (squaresSub K)
    rw [hidx1] at hcard
    have hun : Nat.card Kˣ = Nat.card K - 1 := Nat.card_units K
    have h1 : Nat.card (squaresSub K) = 1 := by
      calc Nat.card (squaresSub K) = 1 * Nat.card (squaresSub K) := (one_mul _).symm
        _ = Nat.card Kˣ := hcard
        _ = Nat.card K - 1 := hun
        _ = 1 := by rw [hK]
    change Nat.card (squaresSub K) = 1
    exact h1
  have hS5 : S = 5 := by
    rw [hsing, hq, hR]
  rw [hSq] at h3
  rw [hS5] at h3
  rw [hR] at h3
  have hIQ5 : 5 * IQ ≤ 10 := by
    have := Nat.mul_le_mul_left 5 hIQ
    simpa using this
  have hI4 : I * 4 ≤ 10 := by
    have hh := h3.trans hIQ5
    simpa using hh
  by_contra hlt
  have hI3 : 3 ≤ I := by omega
  have h12 : 12 ≤ I * 4 := by
    have := Nat.mul_le_mul_right 4 hI3
    simpa using this
  omega

/-- The two-plane model has derived index at most two in the binary anisotropic case. -/
theorem form_two_index_le_two_of_card_two {Q : QuadraticForm K E} (h : Q.Anisotropic)
    (hs : Module.finrank K E = 2) (hK : Nat.card K = 2) :
    (Omega (form Q 2)).index ≤ 2 := by
  rw [form_two_index_eq_plane Q]
  have hnex : ¬(Nat.card K = 2 ∧ Module.finrank K E = 0) := by
    rintro ⟨_, h0⟩
    rw [hs] at h0
    omega
  have hpush := push_form_one_mem_Omega (Q := Q) h hs (by omega) (fun hh => by omega) hnex
  have hle := omega_index_plane_le_of_push (form Q 1)
      (form_regular Q (fun x hx _ => h x hx) 1)
      (exists_singular_form Q 0)
      (⊤ : Subgroup (Multiplicative (Space K E 1)))
      (fun x _ => hpush x.toAdd)
  have htop : (⊤ : Subgroup (Multiplicative (Space K E 1))).index = 1 :=
    Subgroup.index_eq_one.mpr rfl
  have hidx1 : (Omega (form Q 1)).index = (Omega (plane Q)).index := by
    let e1 : PlaneSpace K E ≃ₗ[K] Space K E 1 :=
      (planeResEquiv (K := K) (E := E)).trans (insertPair K E 0)
    have hform1 : ∀ x : PlaneSpace K E, form Q 1 (e1 x) = plane Q x :=
      fun x => planeResEquiv_form Q x
    let oe : orth (plane Q) ≃* orth (form Q 1) :=
      changeOrth (plane Q) (form Q 1) e1 hform1
    have hmap : commutator (orth (form Q 1)) =
        (commutator (orth (plane Q))).map oe.toMonoidHom := by
      rw [map_commutator_eq, MonoidHom.range_eq_top.mpr oe.surjective]
      rfl
    rw [show Omega (form Q 1) =
        (commutator (orth (plane Q))).map oe.toMonoidHom from hmap]
    exact Subgroup.index_map_equiv (H := Omega (plane Q)) oe
  calc (Omega (plane (form Q 1))).index
      ≤ (⊤ : Subgroup (Multiplicative (Space K E 1))).index *
          (Omega (form Q 1)).index := hle
    _ = (Omega (form Q 1)).index := by rw [htop, one_mul]
    _ = (Omega (plane Q)).index := hidx1
    _ ≤ 2 := plane_index_le_two_of_card_two h hs hK

/-- In characteristic two the two-plane model has derived index at most two,
outside the exceptional binary residual-zero parameter. -/
theorem form_two_index_le_two_of_char_two {Q : QuadraticForm K E} (h : Q.Anisotropic)
    {s : ℕ} (hs : Module.finrank K E = s) (hl : s ≤ 2) (hc : s = 1 → (2 : K) ≠ 0)
    (h2 : (2 : K) = 0)
    (hnex : ¬(Nat.card K = 2 ∧ Module.finrank K E = 0)) :
    (Omega (form Q 2)).index ≤ 2 := by
  rw [form_two_index_eq_plane Q]
  have hpush := push_form_one_mem_Omega (Q := Q) h hs hl hc hnex
  have hle := omega_index_plane_le_of_push (form Q 1)
      (form_regular Q (fun x hx _ => h x hx) 1)
      (exists_singular_form Q 0)
      (⊤ : Subgroup (Multiplicative (Space K E 1)))
      (fun x _ => hpush x.toAdd)
  have htop : (⊤ : Subgroup (Multiplicative (Space K E 1))).index = 1 :=
    Subgroup.index_eq_one.mpr rfl
  have hidx1 : (Omega (form Q 1)).index = (Omega (plane Q)).index := by
    let e1 : PlaneSpace K E ≃ₗ[K] Space K E 1 :=
      (planeResEquiv (K := K) (E := E)).trans (insertPair K E 0)
    have hform1 : ∀ x : PlaneSpace K E, form Q 1 (e1 x) = plane Q x :=
      fun x => planeResEquiv_form Q x
    let oe : orth (plane Q) ≃* orth (form Q 1) :=
      changeOrth (plane Q) (form Q 1) e1 hform1
    have hmap : commutator (orth (form Q 1)) =
        (commutator (orth (plane Q))).map oe.toMonoidHom := by
      rw [map_commutator_eq, MonoidHom.range_eq_top.mpr oe.surjective]
      rfl
    rw [show Omega (form Q 1) =
        (commutator (orth (plane Q))).map oe.toMonoidHom from hmap]
    exact Subgroup.index_map_equiv (H := Omega (plane Q)) oe
  calc (Omega (plane (form Q 1))).index
      ≤ (⊤ : Subgroup (Multiplicative (Space K E 1))).index *
          (Omega (form Q 1)).index := hle
    _ = (Omega (form Q 1)).index := by rw [htop, one_mul]
    _ = (Omega (plane Q)).index := hidx1
    _ ≤ 2 := plane_index_le_two_of_char_two h hs hl hc h2

/-- The orthogonal outer order is at most two for binary anisotropic dimension two. -/
theorem outer_card_le_two_of_card_two {Q : QuadraticForm K E} (h : Q.Anisotropic)
    {d : ℕ} (hd : 3 ≤ d) (hs : Module.finrank K E = 2) (hK : Nat.card K = 2) :
    Nat.card (OuterAut (POmega Q d)) ≤ 2 := by
  have he : ¬(d = 4 ∧ Module.finrank K E = 0) := by
    rintro ⟨_, h0⟩
    rw [hs] at h0
    omega
  have hidx : (Omega (form Q d)).index ≤ 2 := by
    have hb := omega_index_form_le (Q := Q) h (d - 2)
    rw [show d - 2 + 2 = d by omega] at hb
    exact hb.trans (form_two_index_le_two_of_card_two h hs hK)
  have hfac : ((orthSemiSimHom (form Q d)).range ⊔ scalarsSub (form Q d)).index ≤ 1 := by
    have h1 := index_isom_scalars_le_of_card_two (form Q d) hK
    have h2 := ringAut_card_le_one_of_card_two (K := K) hK
    exact h1.trans h2
  have hmain := outer_card_le_of_index_bounds (Q := Q) h hd he hidx hfac
  simpa using hmain

#print axioms planeSwapOrth_apply
#print axioms planeDiagSq_apply
#print axioms planeDiagSq_left
#print axioms swapPushOmega_left
#print axioms orbitPoint_left
#print axioms omega_plane_card_eq_orbit_mul_stab
#print axioms stab_card_ge
#print axioms orbit_card_ge
#print axioms singular_plane_card
#print axioms exists_sq_add_one_not_square
#print axioms exists_sq_add_not_square
#print axioms exists_orbit_nonsquare
#print axioms squares_card_ge
#print axioms omega_index_aniso_le_four
#print axioms plane_index_le_twelve
#print axioms exists_perp_pair
#print axioms plane_sum_nonsingular_of_finrank_zero
#print axioms form_one_sum_nonsingular
#print axioms push_form_one_mem_Omega
#print axioms form_two_index_eq_plane
#print axioms orbit_card_eq_singular_of_transNull
#print axioms form_two_index_le_twelve

#print axioms plane_index_le_two_of_char_two
#print axioms form_two_index_le_two_of_char_two
#print axioms plane_index_le_two_of_card_two
#print axioms form_two_index_le_two_of_card_two
#print axioms outer_card_le_two_of_card_two

#print axioms exists_orbit_nonsquare_with
#print axioms swapPushOmega_apply
#print axioms planeOrbit_card_ge_of_finrank_two
#print axioms two_eq_zero_of_card_eq_two
#print axioms two_eq_zero_of_card_eq_four
#print axioms plane_index_le_four_of_odd
#print axioms form_two_index_le_four_of_odd
#print axioms omega_index_form_le_four_of_odd

#print axioms outer_card_le_eight_of_odd

#print axioms det_reflect
#print axioms detOrthHom_commutator_eq_one
#print axioms two_dvd_omega_index_of_odd
#print axioms form_exists_nonsingular
#print axioms omega_index_form_dvd_four_of_odd
#print axioms outer_card_dvd_of_odd_four

omit [Finite K] in
theorem det_sq_eq_smul_of_similitude (Q : QuadraticForm K E) (hnd : Nondeg Q)
    (f : E ≃ₗ[K] E) {c : K} (hc : ∀ x : E, Q (f x) = c * Q x) :
    LinearMap.det ((f : E →ₗ[K] E)) * LinearMap.det ((f : E →ₗ[K] E)) =
      c ^ Module.finrank K E := by
  classical
  let φ : E →ₗ[K] Module.Dual K E := Q.polarBilin
  have hker : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx0
    obtain ⟨y, hy⟩ := hnd x hx0
    have h : φ x y = 0 := by rw [hx]; simp
    exact hy (by simpa [φ] using h)
  have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp hker
  have hfin : Module.finrank K E = Module.finrank K (Module.Dual K E) := by
    rw [Subspace.dual_finrank_eq]
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  let eφ : E ≃ₗ[K] Module.Dual K E := LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
  let b : Module.Basis (Fin (Module.finrank K E)) K E := Module.finBasis K E
  let J : Module.Dual K E ≃ₗ[K] E := b.toDualEquiv.symm
  let F : E ≃ₗ[K] E := eφ.trans J
  let D : E ≃ₗ[K] E := (J.symm.trans (LinearEquiv.dualMap f.symm)).trans J
  have hcomp_pt : ∀ x : E, eφ (f x) = c • ((LinearEquiv.dualMap f.symm) (eφ x)) := by
    intro x
    apply LinearMap.ext
    intro y
    change polar Q (f x) y = c * polar Q x (f.symm y)
    have hp : polar Q (f x) (f (f.symm y)) = c * polar Q x (f.symm y) := by
      have h1 := hc (x + f.symm y)
      have h2 := hc x
      have h3 := hc (f.symm y)
      change Q (f (x + f.symm y)) = c * Q (x + f.symm y) at h1
      rw [map_add] at h1
      simp only [QuadraticMap.polar, h1, h2, h3]
      ring
    have hs : f (f.symm y) = y := f.apply_symm_apply y
    rw [hs] at hp
    exact hp
  have hFg : ((F : E →ₗ[K] E).comp (f : E →ₗ[K] E)) =
      (c • (D : E →ₗ[K] E)).comp (F : E →ₗ[K] E) := by
    ext x
    change F (f x) = c • D (F x)
    change J (eφ (f x)) = c • D (F x)
    rw [hcomp_pt x, map_smul]
    congr 1
    simp [D, F, LinearEquiv.trans_apply]
  have hdual : LinearEquiv.det (LinearEquiv.dualMap f.symm) =
      LinearEquiv.det f.symm := by
    apply Units.ext
    rw [LinearEquiv.coe_det, LinearEquiv.coe_det]
    exact LinearMap.det_dualMap (f.symm : E →ₗ[K] E)
  have hD : LinearEquiv.det D = LinearEquiv.det f.symm := by
    show LinearEquiv.det ((J.symm.trans (LinearEquiv.dualMap f.symm)).trans J) = _
    rw [LinearEquiv.det_conj, hdual]
  have hfsym : LinearMap.det (f : E →ₗ[K] E) * LinearMap.det (f.symm : E →ₗ[K] E) = 1 := by
    have hcomp : (f : E →ₗ[K] E).comp (f.symm : E →ₗ[K] E) = LinearMap.id := by
      ext x; simp
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have hDval : LinearMap.det (D : E →ₗ[K] E) = LinearMap.det (f.symm : E →ₗ[K] E) := by
    rw [← LinearEquiv.coe_det D, hD, LinearEquiv.coe_det]
  have hFne : LinearMap.det (F : E →ₗ[K] E) ≠ 0 := by
    intro h0
    have hcomp : (F : E →ₗ[K] E).comp (F.symm : E →ₗ[K] E) = LinearMap.id := by
      ext x; simp
    have := LinearMap.det_comp (F : E →ₗ[K] E) (F.symm : E →ₗ[K] E)
    rw [hcomp, LinearMap.det_id, h0, zero_mul] at this
    exact one_ne_zero this
  have hd := congrArg LinearMap.det hFg
  simp only [LinearMap.det_comp, LinearMap.det_smul] at hd
  -- hd : det F * det f = c ^ finrank * det D * det F
  have h1 : LinearMap.det (F : E →ₗ[K] E) * LinearMap.det (f : E →ₗ[K] E) =
      LinearMap.det (F : E →ₗ[K] E) *
        (c ^ Module.finrank K E * LinearMap.det (D : E →ₗ[K] E)) := by
    rw [hd]; ring
  have h2 := mul_left_cancel₀ hFne h1
  rw [hDval] at h2
  calc LinearMap.det (f : E →ₗ[K] E) * LinearMap.det (f : E →ₗ[K] E)
      = (c ^ Module.finrank K E * LinearMap.det (f.symm : E →ₗ[K] E)) *
          LinearMap.det (f : E →ₗ[K] E) := by rw [h2]
    _ = c ^ Module.finrank K E *
          (LinearMap.det (f.symm : E →ₗ[K] E) * LinearMap.det (f : E →ₗ[K] E)) := by ring
    _ = c ^ Module.finrank K E * 1 := by
          rw [mul_comm (LinearMap.det (f.symm : E →ₗ[K] E)), hfsym]
    _ = c ^ Module.finrank K E := by ring


omit [Finite K] in
/-- Over a field of odd characteristic every linear similitude of an
odd-dimensional nondegenerate quadratic space has square multiplier, so the
multiplier square-class map is trivial on the linear semilinear similitudes. -/
theorem shiftHom_range_eq_bot_of_odd (Q : QuadraticForm K E) (hnd : Nondeg Q)
    (hodd : Odd (Module.finrank K E)) :
    (shiftHom Q).range = ⊥ := by
  apply eq_bot_iff.mpr
  rintro z ⟨A, rfl⟩
  rw [Subgroup.mem_bot]
  have hσ : A.val.σ = RingEquiv.refl K := sigma_eq_refl A.property
  let fLin : E ≃ₗ[K] E :=
    { toFun := A.val.f
      invFun := A.val.f.symm
      map_add' := A.val.f.map_add
      map_smul' := fun t x => by
        have h := A.val.smul t x
        rw [hσ] at h
        simpa using h
      left_inv := A.val.f.left_inv
      right_inv := A.val.f.right_inv }
  have hc : ∀ x : E, Q (fLin x) = A.val.c * Q x := by
    intro x
    have h := A.val.form x
    rw [hσ] at h
    exact h
  have hdet := det_sq_eq_smul_of_similitude Q hnd fLin hc
  obtain ⟨m, hm⟩ := hodd
  have hpow : A.val.c ^ Module.finrank K E = A.val.c * (A.val.c ^ m) ^ 2 := by
    rw [hm, show 2 * m + 1 = m * 2 + 1 by ring, pow_add, pow_mul, pow_one, pow_two]
    ring
  have hcm : A.val.c ^ m ≠ 0 := pow_ne_zero m A.val.ne
  let d := LinearMap.det (fLin : E →ₗ[K] E)
  have hdne : d ≠ 0 := by
    intro hd0
    have hne : A.val.c * (A.val.c ^ m) ^ 2 ≠ 0 :=
      mul_ne_zero A.val.ne (pow_ne_zero 2 hcm)
    apply hne
    have hd0' : LinearMap.det (fLin : E →ₗ[K] E) = 0 := hd0
    rw [← hpow, ← hdet, hd0', mul_zero]
  let w := d * (A.val.c ^ m)⁻¹
  have hwne : w ≠ 0 := mul_ne_zero hdne (inv_ne_zero hcm)
  have hw2 : w ^ 2 = A.val.c := by
    have h : d * d = A.val.c * (A.val.c ^ m) ^ 2 := by
      rw [hpow] at hdet
      exact hdet
    have hcs : (A.val.c ^ m) ^ 2 ≠ 0 := pow_ne_zero 2 hcm
    calc w ^ 2 = d ^ 2 * ((A.val.c ^ m) ^ 2)⁻¹ := by
          unfold w
          rw [mul_pow, inv_pow]
      _ = (d * d) * ((A.val.c ^ m) ^ 2)⁻¹ := by rw [pow_two d]
      _ = (A.val.c * (A.val.c ^ m) ^ 2) * ((A.val.c ^ m) ^ 2)⁻¹ := by rw [h]
      _ = A.val.c := by rw [mul_assoc, mul_inv_cancel₀ hcs, mul_one]
  change (QuotientGroup.mk' (squaresSub K)) (linMulHom Q A) = 1
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  refine ⟨Units.mk0 w hwne, ?_⟩
  apply Units.ext
  change w ^ 2 = A.val.c
  exact hw2

omit [Finite K] in
theorem index_isom_scalars_dvd_of_odd_dim (Q : QuadraticForm K E) (hnd : Nondeg Q)
    (hodd : Odd (Module.finrank K E)) :
    ((orthSemiSimHom Q).range ⊔ scalarsSub Q).index ∣ Nat.card (RingAut K) := by
  have hle : (orthSemiSimHom Q).range ⊔ scalarsSub Q ≤ (sigmaHom Q).ker :=
    sup_le (isomSub_le_lin Q) (scalars_le_lin Q)
  rw [← Subgroup.relIndex_mul_index hle]
  have hrel : ((orthSemiSimHom Q).range ⊔ scalarsSub Q).relIndex (sigmaHom Q).ker = 1 := by
    have hk := ker_shiftHom Q
    have h1 : ((orthSemiSimHom Q).range ⊔ scalarsSub Q).relIndex (sigmaHom Q).ker
        = (shiftHom Q).ker.index := by
      show (((orthSemiSimHom Q).range ⊔ scalarsSub Q).subgroupOf (sigmaHom Q).ker).index = _
      rw [← hk]
    rw [h1, Subgroup.index_ker, shiftHom_range_eq_bot_of_odd Q hnd hodd]
    simp
  rw [hrel, one_mul, Subgroup.index_ker]
  exact (sigmaHom Q).range.card_subgroup_dvd_card


omit [Finite K] [Finite E] in
/-- The negative identity is an orthogonal map. -/
def negI (Q : QuadraticForm K E) : orth Q :=
  ⟨LinearEquiv.neg K, fun x => Q.map_neg x⟩

omit [Finite K] [Finite E] in
theorem scalarSim_neg_one_eq_orth (Q : QuadraticForm K E) :
    scalarSim Q (-1) = orthSemiSim (negI Q) := by
  apply SemiSim.ext
  · apply AddEquiv.ext
    intro x
    change (((-1 : Kˣ) : K) • x) = -x
    rw [Units.val_neg, Units.val_one, neg_one_smul]
  · rfl
  · change (((-1 : Kˣ) : K) ^ 2) = (1 : K)
    rw [Units.val_neg, Units.val_one]
    norm_num

omit [Finite K] in
theorem det_negI (Q : QuadraticForm K E) (hodd : Odd (Module.finrank K E)) :
    detOrthHom Q (negI Q) = -1 := by
  apply Units.ext
  simp only [Units.val_neg]
  change (LinearEquiv.det (negI Q).val : K) = (-1 : K)
  rw [LinearEquiv.coe_det]
  have hlin : (((negI Q).val : E →ₗ[K] E)) = (-1 : K) • LinearMap.id := by
    ext x
    change -x = (-1 : K) • x
    rw [neg_one_smul]
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one]
  simpa using hodd.neg_pow (1 : K)

omit [Finite K] in
theorem scalarSim_neg_one_not_mem_omegaSub (Q : QuadraticForm K E)
    (hodd : Odd (Module.finrank K E)) (h2 : (2 : K) ≠ 0) :
    scalarSim Q (-1) ∉ omegaSub Q := by
  intro hz
  obtain ⟨g, hg⟩ := hz
  have hval : ((g : orth Q) : E ≃ₗ[K] E) = negI Q := by
    apply LinearEquiv.ext
    intro x
    have hx : (omegaSemiSimHom Q g).f x = (scalarSim Q (-1)).f x :=
      congrArg (fun A : SemiSim Q => A.f x) hg
    change ((g : orth Q).val) x = (((-1 : Kˣ) : K) • x) at hx
    rw [Units.val_neg, Units.val_one, neg_one_smul] at hx
    exact hx
  have hge : (g : orth Q) = negI Q := Subtype.ext hval
  have h1 : detOrthHom Q (g : orth Q) = 1 :=
    detOrthHom_commutator_eq_one Q g.property
  have hneg : detOrthHom Q (g : orth Q) = -1 := by
    rw [hge]
    exact det_negI Q hodd
  have hone : (1 : Kˣ) = -1 := h1.symm.trans hneg
  have hvalK : (1 : K) = -1 := by
    have := congrArg (fun u : Kˣ => (u : K)) hone
    simpa using this
  apply h2
  have hplus : (1 : K) + 1 = (-1 : K) + 1 := congrArg (fun x : K => x + 1) hvalK
  have hzero : (-1 : K) + 1 = 0 := by ring
  have htwo : (2 : K) = (1 : K) + 1 := by norm_num
  rw [htwo]
  exact hplus.trans hzero

theorem omega_sub_relIndex_le_two_of_odd (Q : QuadraticForm K E)
    (h2 : (2 : K) ≠ 0) (hodd : Odd (Module.finrank K E))
    (hidx : (Omega Q).index ≤ 4) :
    (omegaSub Q ⊔ scalarsSub Q).relIndex
      ((orthSemiSimHom Q).range ⊔ scalarsSub Q) ≤ 2 := by
  let T := (orthSemiSimHom Q).range
  let W := omegaSub Q
  let Z := scalarsSub Q
  let z : SemiSim Q := scalarSim Q (-1)
  have hcomm : ∀ t ∈ T, ∀ z' ∈ Z, t * z' = z' * t :=
    fun t ht z' hz' => isomSub_commute_scalars Q ht hz'
  have hzZ : z ∈ Z := scalarSim_mem_scalarsSub (Q := Q) (-1)
  have hzT : z ∈ T := by
    refine ⟨negI Q, ?_⟩
    exact (scalarSim_neg_one_eq_orth Q).symm
  have hzW : z ∉ W := scalarSim_neg_one_not_mem_omegaSub Q hodd h2
  have hz2 : z * z = 1 := by
    have hm := scalarSim_mul (Q := Q) (-1 : Kˣ) (-1 : Kˣ)
    have hmul : (-1 : Kˣ) * (-1 : Kˣ) = 1 := by
      apply Units.ext
      simp
    rw [hmul] at hm
    have h1 : scalarSim Q (1 : Kˣ) = 1 := by
      change unitScalarHom Q 1 = 1
      exact map_one _
    rw [h1] at hm
    exact hm.symm
  have hzinv : z⁻¹ = z := by
    calc z⁻¹ = z⁻¹ * (z * z) := by rw [hz2, mul_one]
      _ = (z⁻¹ * z) * z := by group
      _ = z := by rw [inv_mul_cancel, one_mul]
  let Z2 : Subgroup (SemiSim Q) :=
    { carrier := {x | x = 1 ∨ x = z}
      one_mem' := Or.inl rfl
      mul_mem' := by
        intro a b ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr (by simp)
        · exact Or.inr (by simp)
        · exact Or.inl hz2
      inv_mem' := by
        rintro a (rfl | rfl)
        · exact Or.inl (by simp)
        · exact Or.inr hzinv }
  have hZ2Z : Z2 ≤ Z := by
    intro a ha
    rcases ha with rfl | rfl
    · exact Z.one_mem
    · exact hzZ
  let K := W ⊔ Z2
  have hWK : W ≤ K := le_sup_left
  have hKT : K ≤ T := sup_le (omegaSub_le_isomSub Q) (fun a ha => by
    rcases ha with rfl | rfl
    · exact T.one_mem
    · exact hzT)
  have hKZ : K ≤ W ⊔ Z := sup_le le_sup_left (le_trans hZ2Z le_sup_right)
  have hcommWZ2 : ∀ w ∈ W, ∀ u ∈ Z2, w * u = u * w := by
    intro w hw u hu
    rcases hu with rfl | rfl
    · simp
    · exact hcomm w (omegaSub_le_isomSub Q hw) z hzZ
  have hrelWK : W.relIndex K = 2 := by
    rw [Subgroup.relIndex_eq_two_iff_exists_notMem_and']
    refine ⟨z, Subgroup.mem_sup_right (Or.inr rfl), ?_, ?_⟩
    · intro hmem
      exact hzW hmem
    · intro b hb
      obtain ⟨w, hw, u, hu, rfl⟩ := (mem_sup_of_commute hcommWZ2).mp hb
      rcases hu with rfl | rfl
      · right
        simpa using hw
      · left
        have hcalc : z * (w * z) = w := by
          rw [hcomm w (omegaSub_le_isomSub Q hw) z hzZ]
          calc z * (z * w) = (z * z) * w := by group
            _ = w := by rw [hz2, one_mul]
        rw [hcalc]
        exact hw
  have hmulrel : W.relIndex K * K.relIndex T = W.relIndex T :=
    Subgroup.relIndex_mul_relIndex (H := W) (K := K) (L := T) hWK hKT
  have hidxT : W.relIndex T = (Omega Q).index := isomSub_relIndex Q
  have hIne : (Omega Q).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hKle2 : K.relIndex T ≤ 2 := by
    rw [hrelWK, hidxT] at hmulrel
    omega
  have hKpos : K.relIndex T ≠ 0 := by
    intro h0
    rw [hrelWK, hidxT, h0, mul_zero] at hmulrel
    exact hIne hmulrel.symm
  have hHle : (W ⊔ Z).relIndex T ≤ K.relIndex T :=
    Subgroup.relIndex_le_of_le_left hKZ hKpos
  have hrelEq : (omegaSub Q ⊔ scalarsSub Q).relIndex
      ((orthSemiSimHom Q).range ⊔ scalarsSub Q) = (W ⊔ Z).relIndex T := by
    change (W ⊔ Z).relIndex (T ⊔ Z) = (W ⊔ Z).relIndex T
    exact relIndex_sup_eq_relIndex W T Z hcomm
  rw [hrelEq]
  exact hHle.trans hKle2


theorem outer_card_dvd_of_odd_s_one {Q : QuadraticForm K E}
    (h : Q.Anisotropic) {s d : ℕ} (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2 : K) ≠ 0) (h2 : (2 : K) ≠ 0)
    (hs1 : s = 1) (hd : 3 ≤ d)
    (he : ¬(d = 4 ∧ Module.finrank K E = 0)) :
    Nat.card (OuterAut (POmega Q d)) ∣ 2 * Nat.card (K ≃+* K) := by
  let Qd := form Q d
  have hnd : Nondeg Qd := form_nondeg (Q := Q) h hs hl hc d
  have hodd : Odd (Module.finrank K (Space K E d)) := by
    rw [space_finrank (K := K) (E := E) d, hs, hs1]
    exact ⟨d, by omega⟩
  have hidx : (Omega Qd).index ≤ 4 :=
    omega_index_form_le_four_of_odd (Q := Q) h hs hl hc h2 (by omega)
  haveI : Finite (SemiSim Qd) := semiSim_finite _
  have hsurj : Function.Surjective (simAutHom Qd) :=
    paired_simAut_surjective (Q := Q) h d hd he
  let ψ : SemiSim Qd →* OuterAut (POmega Q d) :=
    (QuotientGroup.mk' (innerAut (POmega Q d))).comp (simAutHom Qd)
  have hψ : Function.Surjective ψ :=
    (QuotientGroup.mk'_surjective (innerAut (POmega Q d))).comp hsurj
  let H : Subgroup (SemiSim Qd) := omegaSub Qd ⊔ scalarsSub Qd
  let A : Subgroup (SemiSim Qd) :=
    (orthSemiSimHom Qd).range ⊔ scalarsSub Qd
  have hHker : H ≤ ψ.ker := by
    apply sup_le
    · intro X hX
      rw [MonoidHom.mem_ker]
      change (QuotientGroup.mk' (innerAut (POmega Q d)))
        (simAutHom Qd X) = 1
      exact (QuotientGroup.eq_one_iff _).mpr (simAutHom_omegaSub_inner Qd hX)
    · intro X hX
      rw [MonoidHom.mem_ker]
      change (QuotientGroup.mk' (innerAut (POmega Q d)))
        (simAutHom Qd X) = 1
      rw [simAutHom_scalarsSub hX, map_one]
  have hHleA : H ≤ A := sup_le
    (le_trans (omegaSub_le_isomSub Qd) le_sup_left) le_sup_right
  have hrelH : H.relIndex A ≤ 2 :=
    omega_sub_relIndex_le_two_of_odd Qd h2 hodd hidx
  have hrelHdvd : H.relIndex A ∣ 2 := by
    have hpos : 0 < H.relIndex A := by
      haveI : Nonempty (A ⧸ H.subgroupOf A) := ⟨QuotientGroup.mk 1⟩
      exact Nat.card_pos
    have hcases : H.relIndex A = 1 ∨ H.relIndex A = 2 := by omega
    rcases hcases with h1 | h2v
    · rw [h1]; exact one_dvd 2
    · rw [h2v]
  have hAindex : A.index ∣ Nat.card (RingAut K) :=
    index_isom_scalars_dvd_of_odd_dim Qd hnd hodd
  have hHindex : H.index ∣ 2 * Nat.card (RingAut K) := by
    have hmul : H.index = H.relIndex A * A.index :=
      (Subgroup.relIndex_mul_index hHleA).symm
    rw [hmul]
    exact Nat.mul_dvd_mul hrelHdvd hAindex
  have houter_dvd : Nat.card (OuterAut (POmega Q d)) ∣ H.index := by
    let e := QuotientGroup.quotientKerEquivOfSurjective ψ hψ
    have hcard : Nat.card (OuterAut (POmega Q d)) =
        Nat.card (SemiSim Qd ⧸ ψ.ker) := (Nat.card_congr e.toEquiv).symm
    rw [hcard]
    change ψ.ker.index ∣ H.index
    exact Subgroup.index_dvd_of_le hHker
  have hRing : Nat.card (RingAut K) = Nat.card (K ≃+* K) := rfl
  have hHindex' : H.index ∣ 2 * Nat.card (K ≃+* K) := by
    simpa [hRing] using hHindex
  exact houter_dvd.trans hHindex'

#print axioms det_sq_eq_smul_of_similitude
#print axioms shiftHom_range_eq_bot_of_odd
#print axioms index_isom_scalars_dvd_of_odd_dim
#print axioms scalarSim_neg_one_eq_orth
#print axioms det_negI
#print axioms scalarSim_neg_one_not_mem_omegaSub
#print axioms omega_sub_relIndex_le_two_of_odd
#print axioms outer_card_dvd_of_odd_s_one

/-- In a paired model with residual dimension at most two (with nonzero `2`
when `s = 1`), the outer automorphism group has order at most `24` times the
field automorphism count outside split dimension eight. -/
theorem outer_card_le_residual {Q : QuadraticForm K E} (h : Q.Anisotropic)
    {s d : ℕ} (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2 : K) ≠ 0) (hd : 3 ≤ d)
    (he : ¬(d = 4 ∧ Module.finrank K E = 0)) :
    Nat.card (OuterAut (POmega Q d)) ≤ 24 * Nat.card (K ≃+* K) :=
  outer_card_le h hd he (form_two_index_le_twelve h hs hl hc)

#print axioms outer_card_le_residual
