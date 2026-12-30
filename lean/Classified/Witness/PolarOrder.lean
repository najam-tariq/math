module

public import Witness.PolarStabilizer

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable {x y : V}

theorem tr_mem (z : perp B x y) (a : K) : tr B z.val a∈stabilizer B x y := by
  exact ⟨by rw [tr_apply,skew B z.val x,perp_left B z,neg_zero,mul_zero,zero_smul,add_zero],
    by rw [tr_apply,skew B z.val y,perp_right B z,neg_zero,mul_zero,zero_smul,add_zero]⟩

theorem perp_pow [Finite K] (hxy : B.pair x y=1) (d : ℕ)
    (hv : Nat.card V=Nat.card K^(2*d+2)) : Nat.card (perp B x y)=Nat.card K^(2*d) := by
  have he := perp_exact B hxy
  rw [hv,pow_add,pow_two,mul_comm] at he
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos Nat.card_pos Nat.card_pos) he.symm

theorem generate [Finite K] [Finite V] (d : ℕ) (hV : Nat.card V=Nat.card K^(2*d))
    (H : Subgroup (sp B)) (ht : ∀ v a, tr B v a∈H) : H=⊤ := by
  induction d generalizing V with
  | zero =>
    haveI : Subsingleton V := (Nat.card_eq_one_iff_unique.mp (by simpa using hV)).1
    apply top_unique
    intro g _
    rw [show g=1 from sp_ext B fun _ => Subsingleton.elim _ _]
    exact H.one_mem
  | succ d ih =>
    rw [show 2*(d+1)=2*d+2 by ring] at hV
    have hn : 1<Nat.card V := by rw [hV]; exact one_lt_pow₀ (Finite.one_lt_card_iff_nontrivial.mpr inferInstance) (by omega)
    obtain ⟨x,y,hxy⟩ := plane B hn
    have hw := perp_pow B hxy d hV
    let T := stabilizer B x y
    let R := restrictHom B hxy
    let J := H.comap T.subtype
    have hj : J.map R=⊤ := by
      apply ih (residual B hxy) hw
      intro z a
      exact ⟨⟨_,tr_mem B z a⟩,ht _ _,sp_ext _ (fun _ => Subtype.ext rfl)⟩
    have hT : T ≤ H := by
      intro t ht'
      have hk : R ⟨t,ht'⟩ ∈ J.map R := by rw [hj]; exact Subgroup.mem_top _
      obtain ⟨z,hz,he⟩ := hk
      have hE : z=⟨t,ht'⟩ := restrict_injective B hxy he
      subst z
      exact hz
    apply top_unique
    intro g _
    obtain ⟨u,hu,hx,hy⟩ := frames_in B H ht hxy ((g.property x y).trans hxy)
    have hm : u⁻¹*g∈T := by
      exact ⟨by rw [act_mul,←hx,act_inv],by rw [act_mul,←hy,act_inv]⟩
    exact (H.mul_mem_cancel_left (H.inv_mem hu)).mp (hT hm)


theorem restrict_bijective [Finite K] [Finite V] (hxy : B.pair x y=1) (d : ℕ)
    (hv : Nat.card V=Nat.card K^(2*d+2)) : Function.Bijective (restrictHom B hxy) := by
  refine ⟨restrict_injective B hxy,?_⟩
  apply MonoidHom.range_eq_top.mp
  apply generate _ d (perp_pow B hxy d hv)
  intro z a
  exact ⟨⟨_,tr_mem B z a⟩,sp_ext _ (fun _ => Subtype.ext rfl)⟩

def size (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => (q^(2*d+2)-1)*q^(2*d+1)*size q d

theorem card_sp [Finite K] [Finite V] (d : ℕ) (hv : Nat.card V=Nat.card K^(2*d)) :
    Nat.card (sp B)=size (Nat.card K) d := by
  induction d generalizing V with
  | zero =>
    haveI : Subsingleton V := (Nat.card_eq_one_iff_unique.mp (by simpa using hv)).1
    haveI : Subsingleton (sp B) := ⟨fun g k => sp_ext B fun _ => Subsingleton.elim _ _⟩
    rw [Nat.card_unique,size]
  | succ d ih =>
    rw [show 2*(d+1)=2*d+2 by ring] at hv
    have hn : 1<Nat.card V := by
      rw [hv]; exact one_lt_pow₀ (Finite.one_lt_card_iff_nontrivial.mpr inferInstance) (by omega)
    obtain ⟨x,y,hxy⟩ := plane B hn
    rw [frame_count B hxy,Nat.card_congr (Equiv.ofBijective _ (restrict_bijective B hxy d hv)),
      ih (residual B hxy) (perp_pow B hxy d hv),hv,size]
    rw [show Nat.card K^(2*d+2)/Nat.card K=Nat.card K^(2*d+1) by
      rw [pow_succ _ (2*d+1),Nat.mul_div_cancel _ Nat.card_pos]]

#print axioms generate
#print axioms card_sp

end
end HS.AlmostSimple.Polar
