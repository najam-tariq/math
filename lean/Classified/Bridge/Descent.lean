module

public import Bridge.OrbitDifference

/-! Fixed-point descent for a central root group. If a group of exponent p
and order q^r has q fixed points for an automorphism, the norm for r=2,3
cannot vanish. This includes the case that p divides the twist order. -/
public section
namespace HS.Classified.Descent
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {C : Type} [Group C] [Finite C] {p q : ℕ} (T : C →* C)

def fix : Subgroup C := T.eqLocus (MonoidHom.id _)
@[simp] theorem fix_iff (x : C) : x ∈ fix T ↔ T x = x := Iff.rfl

theorem exponent (hp : p.Prime) (hex : ∀ x : C, x^p=1)
    (hq : 1 < q) (hfix : Nat.card (fix T) = q)
    {r : ℕ} (hr : r.Prime) (h : ∀ x ∈ fix T, x^r = 1) : p=r := by
  letI : Nontrivial (fix T) := Finite.one_lt_card_iff_nontrivial.mp (hfix.symm ▸ hq)
  obtain ⟨x,hx⟩ := exists_ne (1 : fix T)
  letI : Fact r.Prime := ⟨hr⟩
  have he : orderOf (x:C) = r :=
    orderOf_eq_prime (h _ x.property) (fun ht => hx (Subtype.ext ht))
  have hd := orderOf_dvd_of_pow_eq_one (hex x)
  rw [he] at hd
  exact ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd).symm

theorem norm_two (hp : p.Prime) (hex : ∀ x : C, x^p = 1)
    (hq : 1 < q) (hcard : Nat.card C = q^2) (hfix : Nat.card (fix T) = q) :
    ∃ x, x * T x ≠ 1 := by
  by_contra! h
  have he := exponent T hp hex hq hfix Nat.prime_two (fun x hx => by
    simpa only [sq,(fix_iff T x).mp hx] using h x)
  subst p
  have hall : fix T = ⊤ := by
    apply top_unique
    intro x _
    rw [fix_iff]
    exact mul_left_cancel ((h x).trans ((sq x).symm.trans (hex x)).symm)
  rw [hall,Subgroup.card_top,hcard] at hfix
  nlinarith

#print axioms norm_two

theorem norm_three (hp : p.Prime) (hex : ∀ x : C, x^p = 1)
    (hm : ∀ x y : C, x*y=y*x)
    (hq : 1 < q) (hcard : Nat.card C = q^3) (hfix : Nat.card (fix T) = q) :
    ∃ x, x * T x * T (T x) ≠ 1 := by
  by_contra! h
  have he := exponent T hp hex hq hfix Nat.prime_three (fun x hx => by
    simpa only [pow_succ,pow_zero,one_mul,(fix_iff T x).mp hx] using h x)
  subst p
  let δ : C →* C :=
    { toFun := fun x => x⁻¹ * T x
      map_one' := by simp
      map_mul' := by
        intro x y
        rw [mul_inv_rev,map_mul,hm y⁻¹ x⁻¹]
        rw [mul_assoc,←mul_assoc y⁻¹,hm y⁻¹ (T x),mul_assoc, mul_assoc] }
  have ker : δ.ker = fix T := by
    ext x
    change x⁻¹*T x = 1 ↔ T x=x
    rw [inv_mul_eq_one,eq_comm]
  have hr : δ.range ≤ fix T := by
    rintro _ ⟨x,rfl⟩
    change T (x⁻¹ * T x) = x⁻¹ * T x
    have ht : T (T x) = (x * T x)⁻¹ := (inv_eq_of_mul_eq_one_right (h x)).symm
    have hy : (T x)⁻¹ * (T x)⁻¹ = T x := by
      rw [← mul_inv_rev]
      exact inv_eq_of_mul_eq_one_right (by simpa [pow_succ] using hex (T x))
    rw [map_mul,map_inv,ht,mul_inv_rev,←mul_assoc,hy,hm]
  have hc := δ.ker.index_mul_card
  rw [Subgroup.index_ker,ker,hfix,hcard] at hc
  have hb := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hr)
  rw [hfix] at hb
  have ht := (Nat.mul_le_mul_right q hb)
  rw [hc,←sq] at ht
  exact (Nat.pow_lt_pow_right hq (by decide : 2<3)).not_ge ht

#print axioms norm_three


def transfer (l : ℕ) (x : C) := if l=2 then x*T x else x*T x*T (T x)

variable {l : ℕ}

omit [Finite C] in
theorem transfer_fixed {B : Subgroup C}
    (hl : l=2 ∨ l=3) (hT : ∀ x, T^[l] x = x)
    (stable : ∀ x ∈ B, T x ∈ B) (comm : ∀ x ∈ B, ∀ y ∈ B, Commute x y)
    {x : C} (hx : x ∈ B) : transfer T l x ∈ B ⊓ fix T := by
  have hu := stable x hx
  have hv := stable _ hu
  have h := hT x
  rcases hl with rfl|rfl
  · change T (T x) = x at h
    refine ⟨B.mul_mem hx hu,?_⟩
    change T (x*T x)=x*T x
    rw [map_mul,h,(comm _ hu _ hx).eq]
  · change T (T (T x)) = x at h
    refine ⟨B.mul_mem (B.mul_mem hx hu) hv,?_⟩
    change T (x*T x*T (T x))=x*T x*T (T x)
    rw [map_mul,map_mul,h,(comm _ (B.mul_mem hu hv) _ hx).eq,mul_assoc]

omit [Finite C] in
theorem transfer_mul {B : Subgroup C} (l : ℕ)
    (stable : ∀ x ∈ B, T x ∈ B) (comm : ∀ x ∈ B, ∀ y ∈ B, Commute x y)
    {x y : C} (hx : x ∈ B) (hy : y ∈ B) :
    transfer T l (x*y) = transfer T l x * transfer T l y := by
  have h : x*y*T (x*y) = x*T x*(y*T y) := by
    rw [map_mul,(comm _ hy _ (stable _ hx)).mul_mul_mul_comm]
  unfold transfer
  split
  · exact h
  · rw [h,map_mul,map_mul,(comm _ (B.mul_mem hy (stable _ hy)) _ (stable _ (stable _ hx))).mul_mul_mul_comm]

#print axioms transfer_fixed
#print axioms transfer_mul

end HS.Classified.Descent
