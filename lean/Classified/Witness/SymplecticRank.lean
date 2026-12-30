module

public import Witness.SymplecticPairCount

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

private theorem binary_rank {N k : ℕ} (hN : 64≤N) (hs : k*k≤N)
    (hdiv : N/2-2 ∣ (k-1)*(k-2)) (hp : ∃ r : ℕ, k=2^r) (hq : ∃ d : ℕ, N=2^d) :
    k≤2 := by
  by_contra! hk
  have hpos : 0 < (k-1)*(k-2) := Nat.mul_pos (by omega) (by omega)
  have hlo := Nat.le_of_dvd hpos hdiv
  have h1 : k-1+1=k := by omega
  have h2 : k-2+2=k := by omega
  have he : (k-1)*(k-2)+3*k=k*k+2 := by
    nlinarith [congrArg₂ Nat.mul h1 h2]
  have hge : N<2*(k*k) := by omega
  have hx : N=k*k := by
    obtain ⟨r,rfl⟩ := hp
    obtain ⟨d,rfl⟩ := hq
    rw [←pow_add] at hs ⊢
    rw [←pow_add,←pow_succ'] at hge
    have := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp hs
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp hge
    congr 1
    omega
  obtain ⟨l,hl⟩ := hdiv
  have hl2 : l < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left (N/2-2) h
    omega
  have hk8 : 8 ≤ k := by nlinarith
  have hl1 : l=1 := by
    by_contra! h
    rw [show l=0 by omega,mul_zero] at hl
    omega
  rw [hl1,mul_one] at hl
  nlinarith [show 2*(N/2-2)≤N by omega]

theorem rank_bound [Finite V] (hn : 64≤Nat.card V) (f : MulAut (sp B)) (v : NZ V) :
    Nat.card (space B (f (tr B v.val)))≤2 := by
  apply binary_rank hn (space_le B _ (by rw [←map_mul,tr_sq,map_one])) (pair_divisibility B f v)
  · exact ⟨_,by rw [Module.natCard_eq_pow_finrank (K:=F),Nat.card_zmod]⟩
  · exact ⟨_,by rw [Module.natCard_eq_pow_finrank (K:=F),Nat.card_zmod]⟩

#print axioms rank_bound

end
end HS.AlmostSimple.BinarySp
