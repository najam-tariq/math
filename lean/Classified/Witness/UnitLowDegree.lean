module

public import Witness.UnitTiny

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]


variable {n q d : ℕ} [Finite K]

def extra (n q : ℕ) : Prop :=
  n=3 ∧ (q=3 ∨ q=4 ∨ q=5) ∨ n=4 ∧ (q=2 ∨ q=3) ∨ n=5 ∧ q=2

instance (n q : ℕ) : Decidable (extra n q) := by unfold extra; infer_instance

def lowMin (n q : ℕ) := if extra n q then 2*q^(n-1) else q^(n-1)

theorem all_break (h : FieldSize K q) (he : extra (d+2) q)
    {r : K} (hr : norm r= -1) : Breaker (frame hr d) := by
  rcases he with ⟨hd,hq|hq|hq⟩|⟨hd,hq|hq⟩|⟨hd,hq⟩
  · exact phase_break h (l:=1) (by rw [hd,hq]) hr
  · exact phase_break h (l:=3) (by rw [hd,hq]; decide) hr
  · obtain rfl : d=1 := by omega
    subst q
    exact five_break h hr
  · exact phase_break h (l:=2) (by rw [hd,hq]; decide) hr
  · obtain rfl : d=2 := by omega
    subst q
    obtain ⟨p,hp,hc,hd⟩ := char_dvd h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
    have h2 : (2:K)≠0 := by
      intro e
      exact (by decide : ¬3∣2) ((CharP.cast_eq_zero_iff K 3 2).mp (by simpa using e))
    exact odd_break h Nat.prime_three h2 _
  exact phase_break h (l:=1) (by rw [hd,hq]; decide) hr

theorem low_degree (h : FieldSize K q) (hn : 3≤n)
    (α : Type) [Finite α] [MulAction (PSU K n) α] [FaithfulSMul (PSU K n) α] :
    lowMin n q ≤ Nat.card α := by
  unfold lowMin
  split
  · rename_i he
    obtain ⟨d,rfl⟩ : ∃ d, n=d+2 := ⟨n-2,by omega⟩
    obtain ⟨r,hr⟩ := fixed_norm h (a:= -1) (by simp) (by simp)
    obtain ⟨x,t,ht⟩ := window_moved h hn (frame hr d) α
    letI : MulAction (SU K (d+2)) α := MulAction.compHom α (π K (d+2))
    exact double_lower (frame hr d) h (by omega) (all_break h he hr) (frame_scale hr (by omega))
      (x:=x) (t:=t) ht
  exact all_degree h hn α

#print axioms low_degree

end
end HS.AlmostSimple.Hermitian
