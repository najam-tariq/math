module

public import Witness.QuadExtTable
public import Witness.QuadCheck

set_option backward.privateInPublic true

@[expose] public section

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.whnf.reducibleClassField false
set_option backward.defeqAttrib.useBackward true
set_option backward.dsimp.useDefEqAttr false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {n q p f s d : ℕ}

/-- The four residual triples whose tail score still exceeds one with the
admissible outer multiple. -/
def extExceptions : List (ℕ × ℕ × ℕ) := [(3,3,0),(3,4,0),(3,2,2),(4,2,0)]

theorem extResidualRows_tpos (r : ExtRow) (hr : r ∈ extResidualRows) :
    0 < r.t := by
  have h : extResidualRows.all (fun r => decide (0 < r.t)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

private theorem extResidual : ∀ i : Fin 13, ∀ j : Fin 3,
    ∀ p : Fin (cutoff (2*(i.val+3)+j.val)), candidate p.val=true →
    ∀ k : Fin 11, 0<k.val → p.val^k.val < cutoff (2*(i.val+3)+j.val) →
    (j.val=1 → p.val≠2) → (i.val+3=3 → j.val=0 → p.val^k.val≠2) →
    (i.val+3,p.val^k.val,j.val)∈extResidualRows.map ExtRow.key ∨
      (i.val+3,p.val^k.val,j.val)∈extExceptions := by decide +kernel

theorem extCover (hd : 3≤d) (hs : s≤2) (hu : 2*d+s≤102)
    (hp : p.Prime) (he : q=p^f) (hf : 0<f) (hc : q<cutoff (2*d+s))
    (ho : s=1 → p≠2) (hex : d=3 → s=0 → q≠2) :
    (d,q,s)∈extResidualRows.map ExtRow.key ∨ (d,q,s)∈extExceptions := by
  have hn := (by decide +kernel : ∀ n : Fin 103, cutoff n.val ≤ 1603 ∧
    (31≤n.val → cutoff n.val=2)) ⟨2*d+s,by omega⟩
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
  have ha := extResidual i ⟨s,by omega⟩ ⟨p,by dsimp; rw [hi]; exact hle.trans_lt hc⟩
    (candidate_prime hp) ⟨f,hf'⟩ hf
  try dsimp only at ha
  rw [←he,hi] at ha
  exact ha hc ho hex

#print axioms extResidualRows_tpos
#print axioms extCover

end
end HS.AlmostSimple.Quadratic
