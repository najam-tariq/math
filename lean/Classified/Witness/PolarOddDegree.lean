module

public import Witness.PolarOrbitAction

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable {α : Type} [MulAction (sp B) α] {v u : V}

theorem shear_exchange (w z : perp B v u) :
    shear B v w.val * shear B v z.val =
      tr B v (2 * B.pair w.val z.val) * (shear B v z.val * shear B v w.val) := by
  rw [shear_mul B (perp_left B w) (perp_left B z),shear_mul B (perp_left B z) (perp_left B w),
    ←mul_assoc,←tr_add,skew B z.val w.val,add_comm z.val,two_mul,add_neg_cancel_right]

theorem orbit_nontrivial (h : B.pair v u=1) (h2 : (2:K)≠0)
    [Nontrivial (perp B v u)] {c : K} (a : Moving B v c α) :
    ∃ x, rho B α v u c x≠1 := by
  by_contra! ht
  obtain ⟨w,hw⟩ := exists_ne (0:perp B v u)
  obtain ⟨z,hz⟩ := partner (residual B h) hw
  let t : perp B v u := (c/2) • z
  have he : 2 * B.pair w.val t.val=c := by
    change 2 * (residual B h).pair w ((c/2) • z)=c
    rw [map_smul,smul_eq_mul,hz,mul_one,mul_div_cancel₀ _ h2]
  obtain ⟨r,hr⟩ := stays B ht a w
  obtain ⟨s,hs⟩ := stays B ht a t
  have eq : (shear B v w.val * shear B v t.val) • a.val =
      (shear B v t.val * shear B v w.val) • a.val := by
    rw [mul_smul,mul_smul,hs,hr,←mul_smul,←mul_smul,
      (vec_fix_comm B (shear_fix B (perp_left B w)) s).eq,
      (vec_fix_comm B (shear_fix B (perp_left B t)) r).eq,
      mul_smul,mul_smul,hr,hs,←mul_smul,←mul_smul,←tr_add,←tr_add,add_comm]
  have hfix : (shear B v t.val * shear B v w.val).val v=v := by
    rw [act_mul,shear_fix B (perp_left B w),shear_fix B (perp_left B t)]
  rw [shear_exchange,he,←(vec_fix_comm B hfix c).eq,mul_smul] at eq
  exact a.property (MulAction.injective _ eq)

variable [Finite V] [Finite α] [Finite K]

theorem moved_degree (p : ℕ) [Fact p.Prime] [CharP K p] (h2 : (2:K)≠0)
    {d : ℕ} (hd : 2≤d) (hv : Nat.card V=Nat.card K^(2*d))
    {c : K} {a : α} (ha : tr B v c • a≠a) :
    Nat.card K^(2*d-2)*p ≤ Nat.card α := by
  have hn : v≠0 := by
    intro he
    have ht : tr B v c=1 := sp_ext B fun x => by rw [he]; simp [tr_apply]
    exact ha (by rw [ht,one_smul])
  obtain ⟨u,hu⟩ := partner B hn
  have he : Nat.card (perp B v u)=Nat.card K^(2*d-2) := by
    have ht := (perp_exact B hu).symm.trans hv
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.card_pos (α:=K)) (Nat.card_pos (α:=K)))
    rw [ht,←pow_two,←pow_add,Nat.add_sub_of_le (by omega : 2≤2*d)]
  haveI : Nontrivial (perp B v u) := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [he]; exact one_lt_pow₀ (Finite.one_lt_card_iff_nontrivial.mpr inferInstance) (by omega))
  rw [←he]
  exact orbit_degree B hu p c (orbit_nontrivial B hu h2 ⟨a,ha⟩)

theorem proper_index (p : ℕ) [Fact p.Prime] [CharP K p] (h2 : (2:K)≠0)
    {d : ℕ} (hd : 2≤d) (hv : Nat.card V=Nat.card K^(2*d))
    (H : Subgroup (sp B)) (hH : H≠⊤) : Nat.card K^(2*d-2)*p ≤ H.index := by
  obtain ⟨w,c,h⟩ : ∃ w c, tr B w c∉H := by
    by_contra! he
    exact hH (generate B d hv H he)
  let a : sp B ⧸ H := QuotientGroup.mk 1
  have ha : tr B w c • a≠a := by
    intro he
    change (QuotientGroup.mk (tr B w c*1) : sp B ⧸ H)=QuotientGroup.mk 1 at he
    exact h (by simpa using QuotientGroup.eq.mp he.symm)
  exact moved_degree B p h2 hd hv ha

#print axioms proper_index
#print axioms orbit_nontrivial
#print axioms moved_degree

end
end HS.AlmostSimple.Polar
