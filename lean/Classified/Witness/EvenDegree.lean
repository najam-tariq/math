module

public import Witness.EvenFour

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable {v u : V} {α : Type} [MulAction (sp B) α] {c : K}

variable [Finite V] [Finite K] [CharP K 2] [Finite α]

theorem move_bound (h : B.pair v u=1) (a : Moving B v c α) (hq : 4≤Nat.card K)
    (hs : 4≤Nat.card (perp B v u)) :
    4*(Nat.card (perp B v u)+2) ≤ 3*Nat.card α := by
  by_cases hm : ∃ x, rho B α v u c x ≠ 1
  · letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have he := orbit_degree B h 2 c hm
    omega
  push Not at hm
  have hl := reached_count B a h (stays B hm a) hq
  have hu := four_images B a u hq
  omega

theorem ev_index (hq : 4≤Nat.card K) {d : ℕ} (hd : 2≤d) (hv : Nat.card V=Nat.card K^(2*d))
    (H : Subgroup (sp B)) (hH : H≠⊤) :
    4*(Nat.card K^(2*d-2)+2) ≤ 3*H.index := by
  obtain ⟨w,t,h⟩ : ∃ w t, tr B w t∉H := by
    by_contra! he
    exact hH (generate B d hv H he)
  have hw : w≠0 := by
    intro e
    exact h ((show tr B w t=1 from sp_ext B fun x => by simp [e,tr_apply]).symm ▸ H.one_mem)
  obtain ⟨z,hz⟩ := partner B hw
  let a : sp B ⧸ H := QuotientGroup.mk 1
  have ha : tr B w t • a≠a := by
    intro he
    change (QuotientGroup.mk (tr B w t*1) : sp B ⧸ H)=QuotientGroup.mk 1 at he
    exact h (by simpa using QuotientGroup.eq.mp he.symm)
  have hp := perp_pow B hz (d-1) (by rw [show 2*(d-1)+2=2*d by omega]; exact hv)
  rw [Nat.mul_sub,mul_one] at hp
  have hl : 4 ≤ Nat.card (perp B w z) := by rw [hp]; exact hq.trans (Nat.le_self_pow (by omega) _)
  rw [←hp]
  exact move_bound B hz ⟨a,ha⟩ hq hl

#print axioms ev_index

end
end HS.AlmostSimple.Polar
