module

public import Witness.QuadNearTravel
public import Witness.QuadFlatStab

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable (Q : QuadraticForm K E)

open QuadraticMap

/-- The lift of an isometry of `Q` fixes the left and right basis vectors. -/
theorem lift_left (g : orth Q) :
    (liftHom Q g).val (left K E) = left K E := (lift Q g).property.1

theorem lift_right (g : orth Q) :
    (liftHom Q g).val (right K E) = right K E := (lift Q g).property.2

/-- The lift of an isometry of `Q` acts on the middle copy as the
original isometry. -/
theorem lift_mid (g : orth Q) (x : E) :
    (liftHom Q g).val (mid K x) = mid K (g.val x) := by
  simp [liftHom, lift, mid]

/-- Conjugation by a lifted isometry sends the translation by `x` to the
translation by `g x`. -/
theorem lift_push_conj (g : orth Q) (x : E) :
    (liftHom Q g) * push Q x * (liftHom Q g)⁻¹ = push Q (g.val x) := by
  have hx : shear (plane Q) (left K E) (mid K x) = push Q x := by
    simpa [mid] using push_remove Q 0 x
  rw [← hx, shear_conj (plane Q) (liftHom Q g) (left_zero Q) (by simp [mid])]
  rw [lift_left, lift_mid]
  rfl

/-- Restriction of the lift to the derived orthogonal group. -/
def liftOmega : Omega Q →* Omega (plane Q) := restriction (liftHom Q)

theorem liftOmega_left (g : Omega Q) :
    (liftOmega Q g).val.val (left K E) = left K E := by
  change (liftHom Q g.val).val (left K E) = left K E
  exact lift_left Q g.val

/-- The image of the lifted derived orthogonal group in the projective
orthogonal group of the plane. -/
def liftSub : Subgroup (project (orth (plane Q))) :=
  ((bar (plane Q)).comp (liftOmega Q)).range

theorem liftSub_mem (g : Omega Q) :
    bar (plane Q) (liftOmega Q g) ∈ liftSub Q := ⟨g, rfl⟩

theorem liftOmega_translation (h : TwoPairs Q) (g : Omega Q) (z : Multiplicative E) :
    liftOmega Q g * translation Q h z * (liftOmega Q g)⁻¹ =
    translation Q h (Multiplicative.ofAdd (g.val.val z.toAdd)) := by
  apply Subtype.ext
  exact lift_push_conj Q g.val z.toAdd

theorem point_conj_translation (h : TwoPairs Q) (g : Omega Q) (z : Multiplicative E) :
    bar (plane Q) (liftOmega Q g) * pointMap Q h z *
      (bar (plane Q) (liftOmega Q g))⁻¹ =
    pointMap Q h (Multiplicative.ofAdd (g.val.val z.toAdd)) := by
  have h0 := congrArg (centralProjection (Omega (plane Q)))
    (liftOmega_translation Q h g z)
  rw [map_mul,map_mul,map_inv] at h0
  exact h0

/-- The lifted derived orthogonal group normalizes the translation
subgroup. -/
theorem liftSub_normalizes_point (h : TwoPairs Q) :
    liftSub Q ≤ Subgroup.normalizer (pointGroup Q h) := by
  rintro x ⟨g, rfl⟩
  change bar (plane Q) (liftOmega Q g) ∈ Subgroup.normalizer (pointGroup Q h)
  rw [Subgroup.mem_normalizer_iff]
  intro u
  constructor
  · intro hu
    obtain ⟨z, rfl⟩ := hu
    rw [point_conj_translation Q h g z]
    exact ⟨Multiplicative.ofAdd (g.val.val z.toAdd), rfl⟩
  · intro hu
    obtain ⟨z, hz⟩ := hu
    have hginv : (bar (plane Q) (liftOmega Q g))⁻¹ =
        bar (plane Q) (liftOmega Q g⁻¹) := by
      rw [← map_inv (bar (plane Q)) (liftOmega Q g)]
      exact congrArg (bar (plane Q)) (map_inv (liftOmega Q) g).symm
    have hzg : pointMap Q h z =
        (bar (plane Q) (liftOmega Q g)) * u * (bar (plane Q) (liftOmega Q g))⁻¹ := hz
    have ht := point_conj_translation Q h (g⁻¹) z
    rw [← hginv, inv_inv] at ht
    have h2 : (bar (plane Q) (liftOmega Q g))⁻¹ *
        ((bar (plane Q) (liftOmega Q g)) * u * (bar (plane Q) (liftOmega Q g))⁻¹) *
        bar (plane Q) (liftOmega Q g) =
        pointMap Q h (Multiplicative.ofAdd ((g⁻¹).val.val z.toAdd)) := by
      rw [← hzg]; exact ht
    have h1 : (bar (plane Q) (liftOmega Q g))⁻¹ *
        ((bar (plane Q) (liftOmega Q g)) * u * (bar (plane Q) (liftOmega Q g))⁻¹) *
        bar (plane Q) (liftOmega Q g) = u := by group
    have heq : u = pointMap Q h (Multiplicative.ofAdd ((g⁻¹).val.val z.toAdd)) :=
      h1.symm.trans h2
    rw [heq]
    exact ⟨Multiplicative.ofAdd ((g⁻¹).val.val z.toAdd), rfl⟩

/-- The translation group is abelian. -/
theorem point_abelian (h : TwoPairs Q) (x y : E) :
    pointMap Q h (Multiplicative.ofAdd x) * pointMap Q h (Multiplicative.ofAdd y) =
    pointMap Q h (Multiplicative.ofAdd y) * pointMap Q h (Multiplicative.ofAdd x) := by
  rw [← (pointMap Q h).map_mul, ← (pointMap Q h).map_mul]
  congr 1
  exact mul_comm _ _

/-- The intersection of the point group and the lifted derived orthogonal
group is trivial. -/
theorem point_inf_liftSub (h : TwoPairs Q) :
    pointGroup Q h ⊓ liftSub Q = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨hxP, hxL⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hxL
  change bar (plane Q) (liftOmega Q g) ∈ (⊥ : Subgroup (project (orth (plane Q))))
  obtain ⟨z, hz⟩ := hxP
  change pointMap Q h z = bar (plane Q) (liftOmega Q g) at hz
  rw [← hz]
  have hcomm : ∀ u ∈ pointGroup Q h, pointMap Q h z * u = u * pointMap Q h z := by
    intro u hu
    obtain ⟨w, rfl⟩ := hu
    exact point_abelian Q h z.toAdd w.toAdd
  have hfix : ∀ y : E, g.val.val y = y := by
    intro y
    have hc := hcomm (pointMap Q h (Multiplicative.ofAdd y))
      ⟨Multiplicative.ofAdd y, rfl⟩
    have hconj := point_conj_translation Q h g (Multiplicative.ofAdd y)
    have hz' : bar (plane Q) (liftOmega Q g) = pointMap Q h z := hz.symm
    rw [hz'] at hconj
    have heq : pointMap Q h (Multiplicative.ofAdd (g.val.val y)) =
        pointMap Q h (Multiplicative.ofAdd y) := by
      calc
        _ = pointMap Q h z * pointMap Q h (Multiplicative.ofAdd y) *
              (pointMap Q h z)⁻¹ := hconj.symm
        _ = pointMap Q h (Multiplicative.ofAdd y) :=
          mul_inv_eq_iff_eq_mul.mpr hc
    exact point_injective Q h heq
  have hg1 : g = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro y
    exact hfix y
  rw [hz, hg1, (liftOmega Q).map_one]
  change ((bar (plane Q)) 1) ∈ (⊥ : Subgroup (project (orth (plane Q))))
  rw [map_one]
  exact Subgroup.one_mem _

#print axioms liftSub_normalizes_point
#print axioms point_inf_liftSub

end
end HS.AlmostSimple.Quadratic
