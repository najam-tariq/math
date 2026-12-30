module

public import Witness.UnitCanonical

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

variable {q : ℕ}

def traceZero (K : Type) [Field K] [StarRing K] : AddSubgroup K where
  carrier := {t | star t = -t}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change star a= -a at ha
    change star b= -b at hb
    change star (a+b)= -(a+b)
    rw [star_add,ha,hb,neg_add]
  neg_mem' := by
    intro a ha
    change star a= -a at ha
    change star (-a)= - -a
    rw [star_neg,ha]

variable [Finite K]

theorem fixed_units (h : FieldSize K q) :
    Nat.card (powMonoidHom (q-1) : Kˣ →* Kˣ).ker=q-1 := by
  rw [IsCyclic.card_powMonoidHom_ker,units_size h,Nat.gcd_eq_right (dvd_mul_right _ _)]

omit [Finite K] in
theorem fixed_iff (h : FieldSize K q) (a : Kˣ) :
    a ∈ (powMonoidHom (q-1) : Kˣ →* Kˣ).ker ↔ star a.val=a.val := by
  have := h.two
  rw [MonoidHom.mem_ker,←Units.val_inj,Units.val_one,powMonoidHom_apply]
  change a.val^(q-1)=1 ↔ _
  rw [←mul_left_inj' a.ne_zero,←pow_succ,Nat.sub_add_cancel (by omega),←h.conj,one_mul]

theorem nonfixed (h : FieldSize K q) : ∃ b : K, star b≠b := by
  by_contra! he
  have ht : (powMonoidHom (q-1) : Kˣ →* Kˣ).ker=⊤ :=
    top_unique fun a _ => (fixed_iff h a).mpr (he _)
  have hc := fixed_units h
  rw [ht,Subgroup.card_top,units_size h] at hc
  have hq := h.two
  have := Nat.mul_lt_mul_of_pos_left (show 1<q+1 by omega) (show 0<q-1 by omega)
  omega

theorem skew_exists (h : FieldSize K q) : ∃ z : K, z≠0 ∧ star z= -z := by
  obtain ⟨a,ha⟩ := nonfixed h
  exact ⟨_,sub_ne_zero.mpr ha,by rw [star_sub,star_star,neg_sub]⟩

theorem trace_card (h : FieldSize K q) : Nat.card (traceZero K)=q := by
  obtain ⟨z,hz,he⟩ := skew_exists h
  let A := (powMonoidHom (q-1) : Kˣ →* Kˣ).ker
  let T := BinarySp.NZ (traceZero K)
  let f : A → T := fun a =>
    ⟨⟨a.val.val*z,by
      change star (_*z)= -_
      rw [star_mul,he,(fixed_iff h a.val).mp a.property,neg_mul,mul_comm]⟩,
      fun e => mul_ne_zero a.val.ne_zero hz (congrArg Subtype.val e)⟩
  have hi : Function.Injective f := by
    intro a b e
    exact Subtype.ext (Units.ext (mul_right_cancel₀ hz (congrArg (fun i : T => i.val.val) e)))
  have hs : Function.Surjective f := by
    rintro ⟨⟨a,ha⟩,hn⟩
    have ha0 : a≠0 := fun e => hn (Subtype.ext e)
    let u := Units.mk0 (a/z) (div_ne_zero ha0 hz)
    have hu : u∈A := (fixed_iff h u).mpr (by
      change star (a/z)=a/z
      rw [star_div₀,show star a= -a from ha,he,neg_div_neg_eq])
    exact ⟨⟨u,hu⟩,Subtype.ext (Subtype.ext (div_mul_cancel₀ a hz))⟩
  have hc : Nat.card (BinarySp.NZ (traceZero K))=q-1 :=
    (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm.trans (fixed_units h)
  rw [BinarySp.nz_card] at hc
  have := h.two
  omega

#print axioms trace_card

end
end HS.AlmostSimple.Hermitian
