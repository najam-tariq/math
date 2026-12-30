module

public import Witness.QuadAnisotropic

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
variable {u v w z : E}

section TwoField

variable [Finite K]

/-- In a field with two elements every element is a square root of itself. -/
theorem two_sq_eq_self (hK : Nat.card K = 2) (x : K) : x ^ 2 = x := by
  letI := Fintype.ofFinite K
  have h := FiniteField.pow_card x
  rwa [← Nat.card_eq_fintype_card, hK] at h

theorem two_eq_zero (hK : Nat.card K = 2) : (2 : K) = 0 := by
  have h1 := two_sq_eq_self hK ((1:K) + 1)
  have he : ((1:K) + 1) ^ 2 = ((1:K)+1) + ((1:K)+1) := by ring
  rw [he] at h1
  have h3 : ((1:K)+1) + ((1:K)+1) = ((1:K)+1) + 0 := by
    rw [add_zero]; exact h1
  have h2 : (1:K) + 1 = 0 := add_left_cancel h3
  calc (2:K) = (1:K) + 1 := by norm_num
    _ = 0 := h2

theorem add_self_eq_zero' (hK : Nat.card K = 2) (x : K) : x + x = 0 := by
  rw [← two_mul, two_eq_zero hK, zero_mul]

theorem neg_eq_self' (hK : Nat.card K = 2) (x : K) : -x = x := by
  calc -x = -x + 0 := (add_zero _).symm
    _ = -x + (x + x) := by rw [add_self_eq_zero' hK]
    _ = (-x + x) + x := by rw [add_assoc]
    _ = x := by rw [neg_add_cancel, zero_add]

theorem eq_one_of_ne_zero' (hK : Nat.card K = 2) {x : K} (hx : x ≠ 0) : x = 1 := by
  have h := two_sq_eq_self hK x
  have hm : x * (x - 1) = 0 := by
    have hsub : x ^ 2 - x = 0 := sub_eq_zero.mpr h
    calc x * (x - 1) = x ^ 2 - x := by ring
      _ = 0 := hsub
  have := (mul_eq_zero.mp hm).resolve_left hx
  exact sub_eq_zero.mp this

theorem reflect_apply_two (hK : Nat.card K = 2) (hv : Q v ≠ 0) (x : E) :
    (reflect Q hv).val x = x + polar Q v x • v := by
  rw [reflect_apply]
  have h1 : Q v = 1 := eq_one_of_ne_zero' hK hv
  rw [h1, inv_one, one_mul, sub_eq_add_neg]
  congr 1
  rw [← neg_smul, neg_eq_self' hK]

theorem polar_self_zero (hK : Nat.card K = 2) (hv : Q v ≠ 0) :
    polar Q v v = 0 := by
  rw [polar_self]
  rw [two_nsmul (Q v), add_self_eq_zero' hK]

theorem reflect_sq (hK : Nat.card K = 2) (hv : Q v ≠ 0) :
    reflect Q hv * reflect Q hv = 1 := by
  apply ortho_ext Q
  intro x
  rw [act_mul, reflect_apply_two Q hK hv, reflect_apply_two Q hK hv]
  simp only [polar_add_right, polar_smul_right, polar_self_zero Q hK hv, smul_zero,
    add_zero, mul_zero]
  have hvv : polar Q v x • v + polar Q v x • v = 0 := by
    rw [← add_smul, add_self_eq_zero' hK, zero_smul]
  rw [add_assoc, hvv, add_zero]
  rfl

/-- The action of a product of two reflections in characteristic two. -/
theorem reflect_pair_apply (hK : Nat.card K = 2) (hu : Q u ≠ 0) (hv : Q v ≠ 0)
    (huv : polar Q u v = 1) (x : E) :
    (reflect Q hu * reflect Q hv).val x =
      x + polar Q v x • v + (polar Q u x + polar Q v x) • u := by
  rw [act_mul, reflect_apply_two Q hK hv, reflect_apply_two Q hK hu,
    polar_add_right, polar_smul_right, huv, smul_eq_mul, mul_one]

theorem polar_reflect_pair_u (hK : Nat.card K = 2) (hu : Q u ≠ 0) (hv : Q v ≠ 0)
    (huv : polar Q u v = 1) (x : E) :
    polar Q u ((reflect Q hu * reflect Q hv).val x) =
      polar Q u x + polar Q v x := by
  rw [reflect_pair_apply Q hK hu hv huv x]
  simp only [polar_add_right, polar_smul_right, polar_self_zero Q hK hu, huv,
    smul_eq_mul, mul_one, mul_zero, add_zero]

theorem polar_reflect_pair_v (hK : Nat.card K = 2) (hu : Q u ≠ 0) (hv : Q v ≠ 0)
    (huv : polar Q u v = 1) (x : E) :
    polar Q v ((reflect Q hu * reflect Q hv).val x) = polar Q u x := by
  have hvu : polar Q v u = 1 := by rw [polar_comm, huv]
  rw [reflect_pair_apply Q hK hu hv huv x]
  simp only [polar_add_right, polar_smul_right, polar_self_zero Q hK hv, hvu,
    smul_eq_mul, mul_one, mul_zero, add_zero]
  rw [← add_assoc, add_comm (polar Q v x) (polar Q u x), add_assoc,
    add_self_eq_zero' hK, add_zero]

theorem reflect_pair_sq_apply (hK : Nat.card K = 2) (hu : Q u ≠ 0) (hv : Q v ≠ 0)
    (huv : polar Q u v = 1) (x : E) :
    ((reflect Q hu * reflect Q hv) * (reflect Q hu * reflect Q hv)).val x =
      x + (polar Q u x + polar Q v x) • v + polar Q u x • u := by
  rw [act_mul, reflect_pair_apply Q hK hu hv huv
      (x := (reflect Q hu * reflect Q hv).val x),
    polar_reflect_pair_u Q hK hu hv huv x,
    polar_reflect_pair_v Q hK hu hv huv x]
  have hcoef : polar Q u x + polar Q v x + polar Q u x = polar Q v x := by
    rw [add_right_comm, add_self_eq_zero' hK, zero_add]
  rw [hcoef, reflect_pair_apply Q hK hu hv huv x]
  have hvterm : polar Q v x • v + polar Q u x • v =
      (polar Q u x + polar Q v x) • v := by
    rw [← add_smul, add_comm]
  have huterm : (polar Q u x + polar Q v x) • u + polar Q v x • u =
      polar Q u x • u := by
    rw [← add_smul, show polar Q u x + polar Q v x + polar Q v x = polar Q u x by
      rw [add_assoc, add_self_eq_zero' hK, add_zero]]
  calc x + polar Q v x • v + (polar Q u x + polar Q v x) • u + polar Q u x • v +
        polar Q v x • u
      = x + (polar Q v x • v + polar Q u x • v) +
          ((polar Q u x + polar Q v x) • u + polar Q v x • u) := by abel
    _ = x + (polar Q u x + polar Q v x) • v + polar Q u x • u := by rw [hvterm, huterm]

theorem reflect_pair_cube (hK : Nat.card K = 2) (hu : Q u ≠ 0) (hv : Q v ≠ 0)
    (huv : polar Q u v = 1) :
    (reflect Q hu * reflect Q hv) * (reflect Q hu * reflect Q hv) *
      (reflect Q hu * reflect Q hv) = 1 := by
  apply ortho_ext Q
  intro x
  change ((reflect Q hu * reflect Q hv) * (reflect Q hu * reflect Q hv) *
    (reflect Q hu * reflect Q hv)).val x = x
  rw [act_mul, reflect_pair_sq_apply Q hK hu hv huv
    ((reflect Q hu * reflect Q hv).val x),
    polar_reflect_pair_u Q hK hu hv huv x,
    polar_reflect_pair_v Q hK hu hv huv x,
    reflect_pair_apply Q hK hu hv huv x]
  have h1 : polar Q u x + polar Q v x + polar Q u x = polar Q v x := by
    rw [add_right_comm, add_self_eq_zero' hK, zero_add]
  rw [h1]
  have hz (z : E) : z + z = 0 := by
    rw [← one_smul K z, ← add_smul, add_self_eq_zero' hK, zero_smul]
  calc x + polar Q v x • v + (polar Q u x + polar Q v x) • u + polar Q v x • v +
        (polar Q u x + polar Q v x) • u
      = (x + (polar Q v x • v + (polar Q u x + polar Q v x) • u)) +
          (polar Q v x • v + (polar Q u x + polar Q v x) • u) := by abel
    _ = x := by
      rw [add_assoc, hz, add_zero]

end TwoField

end
end HS.AlmostSimple.Quadratic
