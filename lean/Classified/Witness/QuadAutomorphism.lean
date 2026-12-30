module

public import Witness.QuadFormClassify
public import Witness.SocleOuter

@[expose] public section

open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

/-- A semilinear similitude of a quadratic form. -/
structure SemiSim (Q : QuadraticForm K E) where
  f : E ≃+ E
  σ : K ≃+* K
  c : K
  ne : c ≠ 0
  smul : ∀ (t : K) (x : E), f (t • x) = σ t • f x
  form : ∀ x : E, Q (f x) = c * σ (Q x)

namespace SemiSim

variable {Q : QuadraticForm K E}

theorem ext {A B : SemiSim Q} (hf : A.f = B.f) (hσ : A.σ = B.σ) (hc : A.c = B.c) :
    A = B := by
  cases A; cases B
  simp only at hf hσ hc
  subst hf; subst hσ; subst hc
  rfl

def toSimilitude (A : SemiSim Q) : Similitude Q A.f A.σ A.c :=
  ⟨A.ne, A.smul, A.form⟩

def one : SemiSim Q where
  f := AddEquiv.refl E
  σ := RingEquiv.refl K
  c := 1
  ne := one_ne_zero
  smul := fun t x => rfl
  form := fun x => by simp

def mul (A B : SemiSim Q) : SemiSim Q where
  f := B.f.trans A.f
  σ := B.σ.trans A.σ
  c := A.c * A.σ B.c
  ne := mul_ne_zero A.ne (fun h => B.ne (A.σ.injective (h.trans (map_zero A.σ).symm)))
  smul := fun t x => by
    change A.f (B.f (t • x)) = A.σ (B.σ t) • A.f (B.f x)
    rw [B.smul, A.smul]
  form := fun x => by
    change Q (A.f (B.f x)) = (A.c * A.σ B.c) * A.σ (B.σ (Q x))
    rw [A.form, B.form, map_mul, mul_assoc]

def inv (A : SemiSim Q) : SemiSim Q where
  f := A.f.symm
  σ := A.σ.symm
  c := (A.σ.symm A.c)⁻¹
  ne := inv_ne_zero (fun h => A.ne (A.σ.symm.injective (by rw [h, map_zero])))
  smul := fun t x => by
    apply A.f.injective
    rw [A.f.apply_symm_apply, A.smul, A.σ.apply_symm_apply, A.f.apply_symm_apply]
  form := fun x => by
    have h := A.form (A.f.symm x)
    rw [A.f.apply_symm_apply] at h
    have h2 := congrArg A.σ.symm h
    simp only [map_mul] at h2
    rw [A.σ.symm_apply_apply] at h2
    have hc : A.σ.symm A.c ≠ 0 := fun hz => A.ne (A.σ.symm.injective (by rw [hz, map_zero]))
    rw [h2, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

instance : One (SemiSim Q) := ⟨one⟩
instance : Mul (SemiSim Q) := ⟨mul⟩
instance : Inv (SemiSim Q) := ⟨inv⟩

instance : Group (SemiSim Q) where
  mul_assoc A B C := by
    apply ext
    · apply AddEquiv.ext; intro x; rfl
    · apply RingEquiv.ext; intro t; rfl
    · change (A.c * A.σ B.c) * A.σ (B.σ C.c) =
        A.c * A.σ (B.c * B.σ C.c)
      rw [map_mul]; ring
  one_mul A := by
    apply ext
    · apply AddEquiv.ext; intro x; rfl
    · apply RingEquiv.ext; intro t; rfl
    · change 1 * RingEquiv.refl K A.c = A.c; simp
  mul_one A := by
    apply ext
    · apply AddEquiv.ext; intro x; rfl
    · apply RingEquiv.ext; intro t; rfl
    · change A.c * A.σ 1 = A.c; simp
  inv_mul_cancel A := by
    apply ext
    · apply AddEquiv.ext; intro x
      change A.f.symm (A.f x) = x
      exact A.f.symm_apply_apply x
    · apply RingEquiv.ext; intro t
      change A.σ.symm (A.σ t) = t
      exact A.σ.symm_apply_apply t
    · change (A.σ.symm A.c)⁻¹ * A.σ.symm A.c = 1
      exact inv_mul_cancel₀ (fun hz => A.ne (A.σ.symm.injective (by rw [hz, map_zero])))

end SemiSim

theorem simOrth_val_apply {Q : QuadraticForm K E} {L : E ≃+ E} {σ : K ≃+* K} {c : K}
    (hs : Similitude Q L σ c) (g : orth Q) (x : E) :
    (simOrth Q hs g).val x = L (g.val (L.symm x)) := rfl

def simOrthEquiv {Q : QuadraticForm K E} (A : SemiSim Q) : orth Q ≃* orth Q where
  toFun := simOrth Q A.toSimilitude
  invFun := simOrth Q A.inv.toSimilitude
  left_inv g := by
    apply ortho_ext Q
    intro x
    rw [simOrth_val_apply, simOrth_val_apply]
    simp [SemiSim.inv, AddEquiv.symm_apply_apply]
  right_inv g := by
    apply ortho_ext Q
    intro x
    rw [simOrth_val_apply, simOrth_val_apply]
    simp [SemiSim.inv, AddEquiv.apply_symm_apply]
  map_mul' g k := (simOrth Q A.toSimilitude).map_mul g k

theorem simOrthEquiv_mul {Q : QuadraticForm K E} (A B : SemiSim Q) (g : orth Q) :
    simOrthEquiv (A * B) g = simOrthEquiv A (simOrthEquiv B g) := by
  apply ortho_ext Q
  intro x
  change (simOrth Q (A * B).toSimilitude g).val x =
    (simOrth Q A.toSimilitude (simOrth Q B.toSimilitude g)).val x
  rw [simOrth_val_apply, simOrth_val_apply, simOrth_val_apply]
  rfl

theorem simOmega_one {Q : QuadraticForm K E} (g : Omega Q) :
    simOmega Q (SemiSim.one (Q := Q)).toSimilitude g = g := by
  apply Subtype.ext
  apply ortho_ext Q
  intro x
  rfl

theorem simOmega_mul {Q : QuadraticForm K E} (A B : SemiSim Q) (g : Omega Q) :
    simOmega Q (A * B).toSimilitude g =
      simOmega Q A.toSimilitude (simOmega Q B.toSimilitude g) := by
  apply Subtype.ext
  apply ortho_ext Q
  intro x
  change (simOrth Q (A * B).toSimilitude g.val).val x =
    (simOrth Q A.toSimilitude (simOrth Q B.toSimilitude g.val)).val x
  rw [simOrth_val_apply, simOrth_val_apply]
  change A.f (B.f (g.val.val (B.f.symm (A.f.symm x)))) =
    A.f (B.f (g.val.val (B.f.symm (A.f.symm x))))
  rfl

def simAutFun (Q : QuadraticForm K E) (A : SemiSim Q) : MulAut (project (orth Q)) :=
  orthProjectCongr Q Q (simOrthEquiv A)

theorem simAutFun_bar {Q : QuadraticForm K E} (A : SemiSim Q) (g : Omega Q) :
    simAutFun Q A (bar Q g) = bar Q (simOmega Q A.toSimilitude g) := by
  simp only [simAutFun, orthProjectCongr_bar]
  congr 1

theorem simAutFun_one {Q : QuadraticForm K E} :
    simAutFun Q (1 : SemiSim Q) = 1 := by
  apply MulEquiv.ext
  intro z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (Omega Q)) z
  show simAutFun Q (1 : SemiSim Q) (bar Q g) = bar Q g
  rw [simAutFun_bar]
  change bar Q (simOmega Q (SemiSim.one (Q := Q)).toSimilitude g) = bar Q g
  rw [simOmega_one]

theorem simAutFun_mul {Q : QuadraticForm K E} (A B : SemiSim Q) :
    simAutFun Q (A * B) = simAutFun Q A * simAutFun Q B := by
  apply MulEquiv.ext
  intro z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (Omega Q)) z
  rw [simAutFun_bar, MulAut.mul_apply, simAutFun_bar, simAutFun_bar, simOmega_mul]

def simAutHom (Q : QuadraticForm K E) : SemiSim Q →* MulAut (project (orth Q)) where
  toFun := simAutFun Q
  map_one' := simAutFun_one
  map_mul' := simAutFun_mul

theorem paired_simAut_surjective {Q : QuadraticForm K E} (ha : Q.Anisotropic) (k : ℕ)
    [Finite K] [Finite E] (hk : 3 ≤ k)
    (he : ¬(k=4 ∧ Module.finrank K E=0)) :
    Function.Surjective (simAutHom (form Q k)) := by
  intro F
  obtain ⟨L, σ, c, hs, h⟩ := paired_induced_all Q ha k hk he F
  let A : SemiSim (form Q k) :=
    { f := L, σ := σ, c := c, ne := hs.1, smul := hs.2.1, form := hs.2.2 }
  refine ⟨A, ?_⟩
  apply MulEquiv.ext
  intro z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (Omega (form Q k))) z
  show simAutFun (form Q k) A (bar (form Q k) g) = F (bar (form Q k) g)
  rw [simAutFun_bar]
  exact (h g).symm

section Structural

variable {Q : QuadraticForm K E}

/-- Scalar multiplication by a unit as a semilinear similitude. -/
def scalarSim (Q : QuadraticForm K E) (u : Kˣ) : SemiSim Q where
  f :=
    { toFun := fun x => (u : K) • x
      invFun := fun x => ((u⁻¹ : Kˣ) : K) • x
      left_inv := fun x => by
        show ((u⁻¹ : Kˣ) : K) • ((u : K) • x) = x
        rw [smul_smul]
        have h : ((u⁻¹ : Kˣ) : K) * (u : K) = 1 := by
          rw [← Units.val_mul]; simp
        rw [h, one_smul]
      right_inv := fun x => by
        show (u : K) • (((u⁻¹ : Kˣ) : K) • x) = x
        rw [smul_smul]
        have h : (u : K) * ((u⁻¹ : Kˣ) : K) = 1 := by
          rw [← Units.val_mul]; simp
        rw [h, one_smul]
      map_add' := fun x y => smul_add (u : K) x y }
  σ := RingEquiv.refl K
  c := (u : K) ^ 2
  ne := pow_ne_zero 2 (Units.ne_zero u)
  smul := fun t x => by
    show (u : K) • (t • x) = t • ((u : K) • x)
    rw [smul_smul, smul_smul, mul_comm]
  form := fun x => by
    show Q ((u : K) • x) = (u : K) ^ 2 * Q x
    rw [QuadraticMap.map_smul, smul_eq_mul, pow_two]

theorem scalarSim_mul (u v : Kˣ) :
    scalarSim Q (u * v) = scalarSim Q u * scalarSim Q v := by
  apply SemiSim.ext
  · apply AddEquiv.ext
    intro x
    show ((u * v : Kˣ) : K) • x = (u : K) • ((v : K) • x)
    rw [smul_smul]
    simp
  · apply RingEquiv.ext
    intro t
    rfl
  · show ((u * v : Kˣ) : K) ^ 2 = (u : K) ^ 2 * (v : K) ^ 2
    rw [Units.val_mul, mul_pow]

def unitScalarHom (Q : QuadraticForm K E) : Kˣ →* SemiSim Q where
  toFun := scalarSim Q
  map_one' := by
    apply SemiSim.ext
    · apply AddEquiv.ext
      intro x
      show (1 : K) • x = x
      simp
    · apply RingEquiv.ext
      intro t
      rfl
    · show ((1 : Kˣ) : K) ^ 2 = 1
      simp
  map_mul' := scalarSim_mul

def scalarsSub (Q : QuadraticForm K E) : Subgroup (SemiSim Q) := (unitScalarHom Q).range

theorem scalarSim_mem_scalarsSub (u : Kˣ) :
    scalarSim Q u ∈ scalarsSub Q := ⟨u, by rfl⟩

theorem simOmega_scalar (u : Kˣ) (g : Omega Q) :
    simOmega Q (scalarSim Q u).toSimilitude g = g := by
  apply Subtype.ext
  apply ortho_ext
  intro x
  rw [simOmega_val]
  change (u : K) • (g.val.val (((u⁻¹ : Kˣ) : K) • x)) = g.val.val x
  rw [show g.val.val (((u⁻¹ : Kˣ) : K) • x) =
      ((u⁻¹ : Kˣ) : K) • g.val.val x from map_smul g.val.val _ x]
  rw [smul_smul]
  have h : (u : K) * ((u⁻¹ : Kˣ) : K) = 1 := by
    rw [← Units.val_mul]; simp
  rw [h, one_smul]

theorem simAutFun_scalar (u : Kˣ) :
    simAutFun Q (scalarSim Q u) = 1 := by
  apply MulEquiv.ext
  intro z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (Omega Q)) z
  show simAutFun Q (scalarSim Q u) (bar Q g) = bar Q g
  rw [simAutFun_bar]
  change bar Q (simOmega Q (scalarSim Q u).toSimilitude g) = bar Q g
  rw [simOmega_scalar]

theorem simAutHom_scalar (u : Kˣ) :
    simAutHom Q (scalarSim Q u) = 1 := simAutFun_scalar u

/-- An isometry as a semilinear similitude with trivial semilinear part. -/
def orthSemiSim (g : orth Q) : SemiSim Q where
  f := g.val.toAddEquiv
  σ := RingEquiv.refl K
  c := 1
  ne := one_ne_zero
  smul := fun t x => by
    show g.val (t • x) = t • g.val x
    exact map_smul g.val t x
  form := fun x => by
    show Q (g.val x) = 1 * RingEquiv.refl K (Q x)
    rw [RingEquiv.refl_apply, one_mul]
    exact g.property x

theorem orthSemiSim_mul (g h : orth Q) :
    orthSemiSim (g * h) = orthSemiSim g * orthSemiSim h := by
  apply SemiSim.ext
  · apply AddEquiv.ext
    intro x
    rfl
  · apply RingEquiv.ext
    intro t
    rfl
  · show (1 : K) = 1 * RingEquiv.refl K 1
    simp

def orthSemiSimHom (Q : QuadraticForm K E) : orth Q →* SemiSim Q where
  toFun := orthSemiSim
  map_one' := by
    apply SemiSim.ext
    · apply AddEquiv.ext
      intro x
      rfl
    · apply RingEquiv.ext
      intro t
      rfl
    · rfl
  map_mul' := orthSemiSim_mul

def omegaSemiSimHom (Q : QuadraticForm K E) : Omega Q →* SemiSim Q :=
  (orthSemiSimHom Q).comp (commutator (orth Q)).subtype

def omegaSub (Q : QuadraticForm K E) : Subgroup (SemiSim Q) := (omegaSemiSimHom Q).range

theorem simOmega_orthSemiSim (g : orth Q) (h : Omega Q) :
    simOmega Q (orthSemiSim g).toSimilitude h =
      ⟨g * h.val * g⁻¹,
        (inferInstance : (Omega Q).Normal).conj_mem h.val h.property g⟩ := by
  apply Subtype.ext
  apply ortho_ext
  intro x
  rw [simOmega_val]
  change (bySim Q (orthSemiSim g).toSimilitude h.val).val x =
    (g * h.val * g⁻¹ : orth Q).val x
  rw [asSim_apply]
  rfl

theorem simAutFun_omega (h : Omega Q) :
    simAutFun Q (orthSemiSim h.val) = MulAut.conj (bar Q h) := by
  apply MulEquiv.ext
  intro z
  obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (Omega Q)) z
  rw [simAutFun_bar, MulAut.conj_apply]
  have hm : bar Q h * bar Q k * (bar Q h)⁻¹ = bar Q (h * k * h⁻¹) := by
    change centralProjection (Omega Q) h * centralProjection (Omega Q) k *
      (centralProjection (Omega Q) h)⁻¹ = centralProjection (Omega Q) (h * k * h⁻¹)
    rw [← map_inv, ← map_mul, ← map_mul]
  rw [hm]
  have hs := simOmega_orthSemiSim h.val k
  rw [hs]
  rfl

theorem simAutHom_omega (h : Omega Q) :
    simAutHom Q (orthSemiSim h.val) = MulAut.conj (bar Q h) :=
  simAutFun_omega h

theorem simAutHom_scalarsSub {A : SemiSim Q} (h : A ∈ scalarsSub Q) :
    simAutHom Q A = 1 := by
  obtain ⟨u, rfl⟩ := h
  exact simAutHom_scalar u

theorem simAutHom_omegaSub {A : SemiSim Q} (h : A ∈ omegaSub Q) :
    ∃ x : project (orth Q), simAutHom Q A = MulAut.conj x := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨bar Q g, simAutHom_omega g⟩

end Structural

end
end HS.AlmostSimple.Quadratic

#print axioms HS.AlmostSimple.Quadratic.paired_simAut_surjective
