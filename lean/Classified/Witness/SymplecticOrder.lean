module

public import Witness.SymplecticStabilizer
public import Witness.BinaryMassAll

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

def bound : ℕ → ℕ
  | 0 => 1
  | m+1 => (2^(2*m+2)-1)*2^(2*m+1)*bound m

theorem bound_pos (m : ℕ) : 0 < bound m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [bound]
    exact Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega)))
      (by positivity)) ih

theorem card_dvd [Finite V] (m : ℕ) (h : Nat.card V=2^(2*m)) :
    Nat.card (sp B) ∣ bound m := by
  induction m generalizing V with
  | zero =>
    haveI : Subsingleton V := (Nat.card_eq_one_iff_unique.mp (by simpa using h)).1
    haveI : Subsingleton (sp B) := ⟨fun g k => sp_ext B fun _ => Subsingleton.elim _ _⟩
    rw [Nat.card_unique]
    exact one_dvd _
  | succ m ih =>
    rw [show 2*(m+1)=2*m+2 by ring] at h
    have hn : 1 < Nat.card V := h.symm ▸ (one_lt_pow₀ (by decide) (by omega))
    obtain ⟨x,y,hxy⟩ := plane B hn
    have hw : Nat.card (perp B x y)=2^(2*m) := by
      have hh := perp_exact B hxy
      rw [h,pow_add] at hh
      omega
    have hd := (Subgroup.card_dvd_of_injective _ (restrict_injective B hxy)).trans
      (ih (residual B hxy) hw)
    rw [frame_count B hxy,h,bound,show (2:ℕ)^(2*m+2)/2=2^(2*m+1) by
      rw [pow_succ _ (2*m+1),Nat.mul_div_cancel _ (by decide : 0<2)]]
    exact Nat.mul_dvd_mul_left _ hd

open BinaryMass

theorem bound_dvd_size (m : ℕ) : bound m ∣ size (2*m) := by
  induction m with
  | zero => rw [bound]; exact one_dvd _
  | succ m ih =>
    rw [bound,show 2*(m+1)=2*m+2 by ring,size_eq,Finset.sum_range_succ,
      Finset.sum_range_succ,pow_add _ _ (2*m+1),pow_add _ _ (2*m),oddPart,part,part]
    rw [size_eq] at ih
    refine dvd_trans (Nat.mul_dvd_mul_left _ ih) ?_
    refine ⟨2^(2*m)*(2^(2*m+1)-1),?_⟩
    unfold oddPart
    ring

#print axioms card_dvd
#print axioms bound_dvd_size

end
end HS.AlmostSimple.BinarySp
