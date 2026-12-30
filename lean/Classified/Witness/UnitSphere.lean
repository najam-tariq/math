module

public import Witness.UnitField

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q : ℕ}

abbrev Vec (K : Type) (n : ℕ) := Fin n → K
def lengthSq (x : Vec K n) := star x ⬝ᵥ x
abbrev Sphere (K : Type) [Field K] [StarRing K] (n : ℕ) :=
  {x : Vec K n // lengthSq x=1}

theorem fixed_len (x : Vec K n) : star (lengthSq x)=lengthSq x := by
  change star (∑ i, norm (x i))=∑ i, norm (x i)
  rw [star_sum]
  simp_rw [norm_fixed]

theorem split_len (x : Vec K (n+1)) :
    lengthSq x = norm (x 0)+lengthSq (Fin.tail x) :=
  Fin.sum_univ_succ (fun i => norm (x i))

private theorem ext_sigma {A C : Type} {P : A → C → Prop}
    {x y : Σ a, {c // P a c}} (h : x.1=y.1) (e : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨x,u,hu⟩
  rcases y with ⟨y,v,hv⟩
  change x=y at h
  change u=v at e
  subst y v
  rfl

def sphereEquiv (K : Type) [Field K] [StarRing K] (n : ℕ) :
    Sphere K (n+1) ≃ Σ x : Vec K n, {a : K // norm a = 1-lengthSq x} where
  toFun x := ⟨Fin.tail x.val,x.val 0, eq_sub_iff_add_eq.mpr ((split_len _).symm.trans x.property)⟩
  invFun y := ⟨Fin.cons y.2.val y.1,by rw [split_len,Fin.tail_cons,Fin.cons_zero,y.2.property,sub_add_cancel]⟩
  left_inv x := Subtype.ext (Fin.cons_self_tail _)
  right_inv := by
    rintro ⟨x,a,ha⟩
    apply ext_sigma <;> simp

theorem sphere_step [Finite K] (h : FieldSize K q) (n : ℕ) :
    Nat.card (Sphere K (n+1)) + q*Nat.card (Sphere K n) = (q+1)*(q^2)^n := by
  classical
  letI := Fintype.ofFinite K
  have hx (x : Vec K n) :
      Nat.card {a : K // norm a=1-lengthSq x} + (if lengthSq x=1 then q else 0) = q+1 := by
    by_cases he : lengthSq x=1
    · simp only [he,sub_self,norm_zero,if_true]
      rw [Nat.card_unique,add_comm]
    rw [if_neg he,add_zero,norm_card h (by rw [star_sub,star_one,fixed_len])
      (sub_ne_zero.mpr (Ne.symm he))]
  have hh : Nat.card (Sphere K n)=(Finset.univ.filter (fun x : Vec K n => lengthSq x=1)).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  rw [Nat.card_congr (sphereEquiv K n),Nat.card_sigma,hh,mul_comm q,←smul_eq_mul,
    ←Finset.sum_const,Finset.sum_filter,←Finset.sum_add_distrib]
  simp_rw [hx]
  rw [Finset.sum_const,smul_eq_mul,Finset.card_univ,←Nat.card_eq_fintype_card,
    Nat.card_fun,Nat.card_fin,h.card,mul_comm]

theorem sphere_card [Finite K] (h : FieldSize K q) (n : ℕ) :
    (Nat.card (Sphere K (n+1)) : ℤ) = (q:ℤ)^n*(q^(n+1)-(-1)^(n+1)) := by
  induction n with
  | zero =>
    haveI : IsEmpty (Sphere K 0) := ⟨by
      rintro ⟨x,hx⟩
      simp [lengthSq,dotProduct] at hx⟩
    have he := sphere_step h 0
    simp at he
    rw [he]
    push_cast
    ring
  | succ n ih =>
    have he := congrArg (Nat.cast : ℕ → ℤ) (sphere_step h (n+1))
    push_cast at he
    rw [ih] at he
    rw [eq_sub_iff_add_eq.mpr he]
    ring

#print axioms sphere_step
#print axioms sphere_card

end
end HS.AlmostSimple.Hermitian
