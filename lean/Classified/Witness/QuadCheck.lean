module

public import Witness.QuadTable

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {n q p f s d : ℕ}

def candidate (p : ℕ) : Bool :=
  if p≤41 then decide p.Prime else decide (p.gcd (Nat.factorial 41)=1)

theorem candidate_prime (hp : p.Prime) : candidate p=true := by
  unfold candidate
  split
  · exact decide_eq_true hp
  exact decide_eq_true (show p.gcd _=1 from hp.coprime_factorial_of_lt (by omega))

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

private theorem residual : ∀ i : Fin 13, ∀ j : Fin 3,
    ∀ p : Fin (cutoff (2*(i.val+3)+j.val)), candidate p.val=true →
    ∀ k : Fin 11, 0<k.val → p.val^k.val < cutoff (2*(i.val+3)+j.val) →
    (j.val=1 → p.val≠2) → (i.val+3=3 → j.val=0 → p.val^k.val≠2) →
    (i.val+3,p.val^k.val,j.val)∈residualRows.map Row.key := by decide +kernel

private theorem ceiling : ∀ n : Fin 103, cutoff n.val ≤ 1603 ∧
    (31≤n.val → cutoff n.val=2) := by decide +kernel

theorem cover (hd : 3≤d) (hs : s≤2) (hu : 2*d+s≤102)
    (hp : p.Prime) (he : q=p^f) (hf : 0<f) (hc : q<cutoff (2*d+s))
    (ho : s=1 → p≠2) (hex : d=3 → s=0 → q≠2) :
    (d,q,s)∈residualRows.map Row.key := by
  have hn := ceiling ⟨2*d+s,by omega⟩
  change cutoff (2*d+s) ≤ 1603 ∧ (31≤2*d+s → cutoff (2*d+s)=2) at hn
  have hle : p≤q := by rw [he]; exact Nat.le_self_pow hf.ne' _
  have h2 := hp.two_le
  have hd' : d<16 := by omega
  have hf' : f<11 := by
    by_contra! ht
    have := (Nat.pow_le_pow_left h2 11).trans (Nat.pow_le_pow_right hp.pos ht)
    omega
  let i : Fin 13 := ⟨d-3,by omega⟩
  have hi : i.val+3=d := Nat.sub_add_cancel hd
  have ha := residual i ⟨s,by omega⟩ ⟨p,by dsimp; rw [hi]; exact hle.trans_lt hc⟩
    (candidate_prime hp) ⟨f,hf'⟩ hf
  try dsimp only at ha
  rw [←he,hi] at ha
  exact ha hc ho hex

#print axioms cover

end
end HS.AlmostSimple.Quadratic
