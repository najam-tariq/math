module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Data.Fintype.Perm

@[expose] public section

open Equiv

namespace HS.AlmostSimple

/-- Tag a nonidentity element by its Sylow subgroup. -/
def SylowNonidentity (G : Type*) [Group G] (p : ℕ) :=
  Σ P : Sylow p G, {x : P // x ≠ 1}

instance {G : Type*} [Group G] [Finite G] (p : ℕ) : Finite (SylowNonidentity G p) := by
  unfold SylowNonidentity
  infer_instance

def sylowValue {G : Type*} [Group G] {p : ℕ} (a : SylowNonidentity G p) : G :=
  a.2.1.1

theorem sylowValue_order {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (hp : ∀ P : Sylow p G, Nat.card P = p) (a : SylowNonidentity G p) :
    orderOf (sylowValue a) = p := by
  rcases a with ⟨P,x,hx⟩
  have he : orderOf ((x:P):G) = orderOf x :=
    orderOf_injective (P : Subgroup G).subtype Subtype.coe_injective x
  change orderOf ((x:P):G) = p
  rw [he]
  apply orderOf_eq_prime _ hx
  have hcard : Nat.card P = p := hp P
  exact (congrArg (fun n : ℕ => x^n) hcard).symm.trans (pow_card_eq_one' (x := x))

theorem sylowValue_injective {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (hp : ∀ P : Sylow p G, Nat.card P = p) : Function.Injective (@sylowValue G _ p) := by
  rintro ⟨P,x,hx⟩ ⟨Q,y,hy⟩ heq
  change (x:G) = (y:G) at heq
  have gen (P : Sylow p G) (z : P) (hz : z ≠ 1) :
      Subgroup.zpowers (z:G) = (P : Subgroup G) := by
    change Subgroup.zpowers ((P : Subgroup G).subtype z) = _
    rw [← MonoidHom.map_zpowers, zpowers_eq_top_of_prime_card (hp P) hz,
      ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hPQ : P = Q := by
    apply Sylow.ext
    rw [← gen P x hx, ← gen Q y hy, heq]
  subst Q
  have hxy : x = y := Subtype.ext heq
  subst y
  rfl

theorem sylowNonidentity_card {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hp : ∀ P : Sylow p G, Nat.card P = p) :
    Nat.card (SylowNonidentity G p) = Nat.card (Sylow p G)*(p-1) := by
  classical
  letI := Fintype.ofFinite (Sylow p G)
  have hcard (P : Sylow p G) : Nat.card {x : P // x ≠ 1} = p-1 := by
    letI := Fintype.ofFinite P
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun x : P => x = 1),
      Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card]
    have hc : Nat.card P = p := hp P
    exact congrArg (fun k : ℕ => k-1) hc
  unfold SylowNonidentity
  rw [Nat.card_sigma]
  simp only [hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, Nat.cast_id]

theorem two_sylow_card_bound {G : Type*} [Group G] [Finite G] {p q : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hp : ∀ P : Sylow p G, Nat.card P = p) (hq : ∀ Q : Sylow q G, Nat.card Q = q) :
    Nat.card (Sylow p G)*(p-1) + Nat.card (Sylow q G)*(q-1) ≤ Nat.card G := by
  let f : SylowNonidentity G p ⊕ SylowNonidentity G q → G :=
    Sum.elim sylowValue sylowValue
  have hf : Function.Injective f := by
    intro x y heq
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (sylowValue_injective hp heq)
      | inr y =>
        exact (hpq ((sylowValue_order hp x).symm.trans
          ((congrArg orderOf heq).trans (sylowValue_order hq y)))).elim
    | inr x =>
      cases y with
      | inl y =>
        exact (hpq ((sylowValue_order hp y).symm.trans
          ((congrArg orderOf heq.symm).trans (sylowValue_order hq x)))).elim
      | inr y => exact congrArg Sum.inr (sylowValue_injective hq heq)
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum, sylowNonidentity_card hp, sylowNonidentity_card hq] at hc
  exact hc

/-- An element of order five acts trivially by conjugation on any normal
subgroup of order three: its permutation order divides both five and 3!. -/
theorem commute_of_normal_three {G : Type*} [Group G] [Finite G]
    (P : Subgroup G) [P.Normal] (hP : Nat.card P = 3)
    (g : G) (hg : orderOf g = 5) (x : P) : Commute g (x:G) := by
  classical
  letI := Fintype.ofFinite P
  let forget : MulAut P →* Perm P :=
    { toFun := MulEquiv.toEquiv, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let f : G →* Perm P := forget.comp MulAut.conjNormal
  have h5 := orderOf_map_dvd f g
  rw [hg] at h5
  have h6 := orderOf_dvd_natCard (f g)
  have hcard : Nat.card (Perm P) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, hP]
    decide
  rw [hcard] at h6
  have hone : orderOf (f g) = 1 := by
    have hh := Nat.dvd_gcd h5 h6
    exact Nat.dvd_one.mp hh
  have he : f g = 1 := orderOf_eq_one_iff.mp hone
  have hx := congrArg (fun a : Perm P => ((a x:P):G)) he
  have hx' : g * (x:G) * g⁻¹ = (x:G) := by
    exact hx
  show g*(x:G) = (x:G)*g
  calc
    _ = (g*(x:G)*g⁻¹)*g := by simp [mul_assoc]
    _ = _ := congrArg (·*g) hx'

#print axioms two_sylow_card_bound
#print axioms commute_of_normal_three

end HS.AlmostSimple
