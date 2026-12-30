module

public import Witness.UnitLowTable

set_option backward.privateInPublic true

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

namespace Low
variable {n q p f : ℕ}

def cut (n : ℕ) := if n=3 then 4431 else if n=4 then 201 else 67

set_option synthInstance.maxSize 4096
set_option maxRecDepth 30000
set_option maxHeartbeats 22000000

private theorem primes : ∀ a : Fin 33, ∀ b : Fin 32, (32*a.val+b.val).Prime →
    ∀ i : Fin 3, 32*a.val+b.val<1025 → 32*a.val+b.val<cut (i.val+3) → (i.val+3=3 → 32*a.val+b.val≠2) →
      (i.val+3,32*a.val+b.val,1)∈residualRows.map Row.key := by decide +kernel

private theorem powers : ∀ a : Fin 67, a.val.Prime →
    ∀ j : Fin 13, 2 ≤ j.val → ∀ i : Fin 3, a.val^j.val<cut (i.val+3) →
      (i.val+3,a.val^j.val,j.val)∈residualRows.map Row.key := by decide +kernel

theorem exhaustive (hn : 3≤n) (hn' : n≤5) (hp : p.Prime) (he : q=p^f)
    (hf : 0<f) (hc : q<cut n) (hx : n=3 → q≠2)
    (h1 : n=3 → f=1 → q<1025) : (n,q,f)∈residualRows.map Row.key := by
  let i : Fin 3 := ⟨n-3,by omega⟩
  have hi : i.val+3=n := Nat.sub_add_cancel hn
  by_cases hf' : f=1
  · subst f
    rw [pow_one] at he
    subst q
    have ha : p<1025 := by
      by_cases h : n=3
      · exact h1 h rfl
      unfold cut at hc; split_ifs at hc <;> omega
    rw [←hi]
    have hh : 32*(p/32)+p%32=p := by omega
    have hx' := primes ⟨p/32,by omega⟩ ⟨p%32,by omega⟩ (by dsimp; rwa [hh]) i
    try dsimp only at hx'
    rw [hh,hi] at hx'
    rw [hi]
    exact hx' ha hc hx
  have htop : p^f<4431 := by rw [←he]; unfold cut at hc; split_ifs at hc <;> omega
  have ha : p<67 := by
    by_contra! hh
    have := (Nat.pow_le_pow_left hh 2).trans (Nat.pow_le_pow_right hp.pos (by omega : 2≤f))
    omega
  have hf'' : f<13 := by
    by_contra! hh
    have := (Nat.pow_le_pow_left hp.two_le 13).trans (Nat.pow_le_pow_right hp.pos hh)
    omega
  rw [←hi,he]
  exact powers ⟨p,ha⟩ hp ⟨f,hf''⟩ (show 2≤f by omega) i (by rw [hi]; exact he ▸ hc)

#print axioms exhaustive
end Low

end
end HS.AlmostSimple.Hermitian
