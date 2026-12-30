module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

structure FieldSize (K : Type) [Field K] [StarRing K] (q : ℕ) : Prop where
  two : 2≤q
  card : Nat.card K=q^2
  conj : ∀ x : K, star x=x^q

variable {q : ℕ} [Finite K]

def norm (a : K) := star a*a

omit [Finite K] in
theorem units_size (h : FieldSize K q) : Nat.card Kˣ=(q-1)*(q+1) := by
  rw [Nat.card_units,h.card,Nat.sub_mul,one_mul,mul_add,mul_one,pow_two]
  omega

theorem kernel_size (h : FieldSize K q) :
    Nat.card (powMonoidHom (q+1) : Kˣ →* Kˣ).ker=q+1 := by
  rw [IsCyclic.card_powMonoidHom_ker,units_size h,Nat.gcd_eq_right (dvd_mul_left _ _)]

theorem fixed_norm (h : FieldSize K q) {a : K} (ha : star a=a) (hn : a≠0) :
    ∃ b : K, norm b=a := by
  let f := (powMonoidHom (q+1) : Kˣ →* Kˣ)
  let g := (powMonoidHom (q-1) : Kˣ →* Kˣ)
  have he : f.range=g.ker := by
    apply Subgroup.eq_of_le_of_card_ge
    · rintro _ ⟨z,rfl⟩
      rw [MonoidHom.mem_ker]
      change (z^(q+1))^(q-1)=1
      rw [←pow_mul,mul_comm,←units_size h,pow_card_eq_one']
    · unfold f g
      rw [IsCyclic.card_powMonoidHom_range,IsCyclic.card_powMonoidHom_ker,units_size h,
        Nat.gcd_eq_right (dvd_mul_right _ _),Nat.gcd_eq_right (dvd_mul_left _ _),
        Nat.mul_div_cancel _ (by omega)]
  have hm : Units.mk0 a hn ∈ f.range := by
    rw [he,MonoidHom.mem_ker]
    apply Units.ext
    change a^(q-1)=1
    apply mul_right_cancel₀ hn
    have := h.two
    rw [←pow_succ,Nat.sub_add_cancel (by omega),←h.conj,ha,one_mul]
  obtain ⟨z,hz⟩ := hm
  refine ⟨z.val,?_⟩
  rw [norm,h.conj,←pow_succ]
  exact congrArg Units.val hz

omit [Finite K] in
theorem norm_pow (h : FieldSize K q) (x : K) : norm x=x^(q+1) := by
  rw [norm,h.conj,pow_succ]

omit [Finite K] in
theorem norm_ne {x : K} (hx : x≠0) : norm x≠0 :=
  mul_ne_zero (by simpa using hx) hx

theorem norm_card (h : FieldSize K q) {a : K} (ha : star a=a) (hn : a≠0) :
    Nat.card {x : K // norm x=a}=q+1 := by
  obtain ⟨b,hb⟩ := fixed_norm h ha hn
  rw [←hb] at hn ⊢
  have hb0 : b≠0 := by intro e; simp [norm,e] at hn
  let D := (powMonoidHom (q+1) : Kˣ →* Kˣ).ker
  let j : D → {x : K // norm x=norm b} := fun z => ⟨z.val.val*b,by
    have hz : (z.val.val)^(q+1)=1 := congrArg Units.val (show z.val^(q+1)=1 from z.property)
    rw [norm_pow h,norm_pow h,mul_pow,hz,one_mul]⟩
  have hi : Function.Injective j := by
    intro x y e
    exact Subtype.ext (Units.ext (mul_right_cancel₀ hb0 (congrArg Subtype.val e)))
  have hs : Function.Surjective j := by
    rintro ⟨x,hx⟩
    have hx0 : x≠0 := by intro e; apply hn; rw [←hx,e]; simp [norm]
    let z := Units.mk0 (x/b) (div_ne_zero hx0 hb0)
    have hz : z∈D := by
      apply MonoidHom.mem_ker.mpr
      apply Units.ext
      change (x/b)^(q+1)=1
      rw [div_pow,←norm_pow h,←norm_pow h,hx,div_self hn]
    exact ⟨⟨z,hz⟩,Subtype.ext (div_mul_cancel₀ x hb0)⟩
  exact (Nat.card_congr (Equiv.ofBijective j ⟨hi,hs⟩)).symm.trans (kernel_size h)

omit [Finite K] in
theorem norm_zero (x : K) : norm x=0 ↔ x=0 :=
  ⟨fun h => Classical.byContradiction fun hn => norm_ne hn h,fun h => by simp [norm,h]⟩

omit [Finite K] in
theorem norm_fixed (x : K) : star (norm x)=norm x := by simp [norm,mul_comm]

#print axioms norm_card

end
end HS.AlmostSimple.Hermitian
