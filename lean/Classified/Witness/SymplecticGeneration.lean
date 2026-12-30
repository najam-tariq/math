module

public import Witness.SymplecticStabilizer

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

theorem generate [Finite V] (d : ℕ) (hV : Nat.card V=2^(2*d))
    (H : Subgroup (sp B)) (ht : ∀ v, tr B v∈H) : H=⊤ := by
  induction d generalizing V with
  | zero =>
    haveI : Subsingleton V := (Nat.card_eq_one_iff_unique.mp (by simpa using hV)).1
    apply top_unique
    intro g _
    rw [show g=1 from sp_ext B fun _ => Subsingleton.elim _ _]
    exact H.one_mem
  | succ d ih =>
    rw [show 2*(d+1)=2*d+2 by ring] at hV
    have hn : 1<Nat.card V := by rw [hV]; exact one_lt_pow₀ (by decide) (by omega)
    obtain ⟨x,y,hxy⟩ := plane B hn
    have hw : Nat.card (perp B x y)=2^(2*d) := by
      have hh := perp_exact B hxy
      rw [hV,pow_add] at hh
      omega
    let T := stabilizer B x y
    let R := restrictHom B hxy
    let J := H.comap T.subtype
    have hj : J.map R=⊤ := by
      apply ih (residual B hxy) hw
      intro z
      have hz : tr B z.val∈T := by
        exact ⟨by rw [tr_apply,sym B z.val x,perp_left B z,zero_smul,add_zero],
          by rw [tr_apply,sym B z.val y,perp_right B z,zero_smul,add_zero]⟩
      exact ⟨⟨_,hz⟩,ht _,sp_ext _ (fun _ => Subtype.ext rfl)⟩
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

#print axioms generate

end
end HS.AlmostSimple.BinarySp
