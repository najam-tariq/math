module

public import Witness.AlternatingSevenAction

@[expose] public section

namespace HS.AlmostSimple

open Equiv Equiv.Perm Subgroup

/-- In degree at most eight a normalizer of a cyclic subgroup of order
seven is determined by its action on the seven moved points. -/
theorem seven_cycle_normalizer_card_le_of_small_degree {X : Type*} [Fintype X] [DecidableEq X]
    (hX : Nat.card X ≤ 8) (f : Perm X) (hf : orderOf f = 7) :
    Nat.card (normalizer (zpowers f : Set (Perm X))) ≤ 49 := by
  classical
  let K := normalizer (zpowers f : Set (Perm X))
  have hcycle : f.IsCycle := isCycle_of_prime_order (hf.symm ▸ Nat.prime_seven)
    (by rw [hf]; exact f.support.card_le_univ.trans_lt (by
      rw [← Nat.card_eq_fintype_card]; omega))
  have hcard : f.support.card = 7 := hcycle.orderOf.symm.trans hf
  have hcom : (↑f.support : Set X)ᶜ.Subsingleton := by
    apply Set.ncard_le_one_iff_subsingleton.mp
    rw [Set.ncard_compl, Set.ncard_coe_finset,hcard]
    omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (hcard.symm ▸ (by decide : 0 < 7))
  have hex (g : K) : ∃ k : Fin 7, (g : Perm X) * f * (g : Perm X)⁻¹ = f^k.val := by
    have hm := ((mem_normalizer_iff.mp g.2) f).1 (mem_zpowers f)
    rw [mem_zpowers_iff_mem_range_orderOf, hf] at hm
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hm
    exact ⟨⟨k,Finset.mem_range.mp hk⟩,he.symm⟩
  choose exponent hconj using hex
  have heq (g : K) (n : ℕ) : (g : Perm X) * f^n =
      ((f^(exponent g).val)^n) * (g : Perm X) := by
    have h := map_pow (MulAut.conj (g : Perm X)).toMonoidHom f n
    change (g : Perm X) * f^n * (g : Perm X)⁻¹ =
      ((g : Perm X) * f * (g : Perm X)⁻¹)^n at h
    rw [hconj g] at h
    exact mul_inv_eq_iff_eq_mul.mp h
  have hpres (g : K) {x : X} (hx : x ∈ f.support) : (g : Perm X) x ∈ f.support := by
    apply mem_support.mpr
    intro he
    apply mem_support.mp hx
    apply (g : Perm X).injective
    have hs := congrArg (fun p : Perm X => p x) (heq g 1)
    simpa only [pow_one,mul_apply, pow_apply_eq_self_of_apply_eq_self he] using hs
  have hcompl (g : K) {x : X} (hx : x ∉ f.support) : (g : Perm X) x ∉ f.support := by
    intro he
    have h := hpres g⁻¹ he
    exact hx (by simpa only [Subgroup.coe_inv, Perm.inv_def, Equiv.symm_apply_apply] using h)
  let code (g : K) : Fin 7 × f.support := (exponent g, ⟨(g : Perm X) a,hpres g ha⟩)
  have hi : Function.Injective code := by
    intro g h e
    have h₁ : exponent g = exponent h := congrArg Prod.fst e
    have h₂ : (g : Perm X) a = (h : Perm X) a := congrArg (fun c => c.2.val) e
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ f.support
    · obtain ⟨n,rfl⟩ := hcycle.exists_pow_eq (mem_support.mp ha) (mem_support.mp hx)
      have ha' := congrArg (fun σ : Perm X => σ a) (heq g n)
      have hb := congrArg (fun σ : Perm X => σ a) (heq h n)
      simp only [mul_apply, h₁,h₂] at ha'
      simp only [mul_apply] at hb
      exact ha'.trans hb.symm
    · exact hcom (hcompl g hx) (hcompl h hx)
  have hh := Nat.card_le_card_of_injective _ hi
  simpa only [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := ↥f.support),
    Fintype.card_coe, hcard, show (7:ℕ)*7 = 49 by decide] using hh

theorem seven_cycle_normalizer_card_le (f : Perm (Fin 7)) (hf : orderOf f = 7) :
    Nat.card (normalizer (zpowers f : Set (Perm (Fin 7)))) ≤ 49 :=
  seven_cycle_normalizer_card_le_of_small_degree (by rw [Nat.card_fin]; decide) f hf

theorem a7_no_subgroup_orders_70_140 (H : Subgroup A7)
    (hH : Nat.card H = 70 ∨ Nat.card H = 140) : False := by
  letI : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 H := default
  have hP : Nat.card P = 7 := by
    rcases hH with h | h <;> rw [P.card_eq_multiplicity,h] <;> decide +kernel
  have hidx : (P : Subgroup H).index ∣ 20 := by
    have hh := (P : Subgroup H).index_mul_card
    rw [hP] at hh
    rcases hH with h | h
    · rw [show (P : Subgroup H).index = 10 by omega]; decide
    · rw [show (P : Subgroup H).index = 20 by omega]
  have hd := P.card_dvd_index.trans hidx
  have hmod := card_sylow_modEq_one 7 H
  have hOne : Nat.card (Sylow 7 H) = 1 := by
    have h := Nat.le_of_dvd (by decide : 0 < 20) hd
    have hsmall : ∀ m : Fin 21, (m : ℕ) ∣ 20 → (m : ℕ) ≡ 1 [MOD 7] → (m : ℕ) = 1 := by
      decide +kernel
    exact hsmall ⟨_, Nat.lt_succ_of_le h⟩ hd hmod
  letI : Subsingleton (Sylow 7 H) := (Nat.card_eq_one_iff_unique.mp hOne).1
  letI : (P : Subgroup H).Normal := P.normal_of_subsingleton
  let ψ : H →* Perm (Fin 7) := A7.subtype.comp H.subtype
  have hψ : Function.Injective ψ := Subtype.coe_injective.comp Subtype.coe_injective
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hP])
  let f := ψ (u : H)
  have hf : orderOf f = 7 :=
    (orderOf_injective ψ hψ _).trans ((orderOf_injective (P : Subgroup H).subtype
      Subtype.coe_injective u).trans hu)
  have hzp : zpowers f = (P : Subgroup H).map ψ := by
    have htop : zpowers u = ⊤ := zpowers_eq_top_of_prime_card hP (by
      intro he
      rw [he, orderOf_one] at hu
      omega)
    let j := (P : Subgroup H).subtype
    change zpowers (ψ (j u)) = _
    rw [← MonoidHom.map_zpowers ψ, ← MonoidHom.map_zpowers j, htop,
      ← MonoidHom.range_eq_map]
    have hj : j.range = (P : Subgroup H) := Subgroup.range_subtype _
    rw [hj]
  let F : H → normalizer (zpowers f : Set (Perm (Fin 7))) := fun h => ⟨ψ h,by
    rw [mem_normalizer_iff, hzp]
    intro k
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨h*x*h⁻¹, (inferInstance : (P : Subgroup H).Normal).conj_mem x hx h, ?_⟩
      simp only [map_mul,map_inv]
    · rintro ⟨x,hx,he⟩
      refine ⟨h⁻¹*x*h, ?_, ?_⟩
      · change _ ∈ (P : Subgroup H)
        simpa using (inferInstance : (P : Subgroup H).Normal).conj_mem x hx h⁻¹
      · rw [map_mul,map_mul,map_inv,he]
        group⟩
  have hF : Function.Injective F := fun a b eq =>
    hψ (congrArg (fun v : normalizer (zpowers f : Set (Perm (Fin 7))) => v.val) eq)
  have h := (Nat.card_le_card_of_injective F hF).trans (seven_cycle_normalizer_card_le f hf)
  omega

#print axioms seven_cycle_normalizer_card_le
#print axioms a7_no_subgroup_orders_70_140

end HS.AlmostSimple
