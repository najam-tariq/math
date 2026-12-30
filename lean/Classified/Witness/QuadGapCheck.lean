module

public import Witness.QuadGapTable
public import Witness.QuadExtCheck
public import Witness.QuadWeight

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {n q p f s d : Nat}

def quadRows : List ExtRow := extResidualRows ++ gapRows

theorem quadRows_valid (r : ExtRow) (hr : r ∈ quadRows) : r.Accepted := by
  simp only [quadRows, List.mem_append] at hr
  rcases hr with h | h
  · exact extResidualRows_valid r h
  · exact gapRows_valid r h

theorem wcutoff_le (n : Nat) (hn : 7 ≤ n) (hu : n ≤ 102) : wcutoff n ≤ 793 := by
  have h : wcutoff (n - 7 + 7) ≤ 793 :=
    (by decide +kernel : ∀ i : Fin 96, wcutoff (i.val + 7) ≤ 793) ⟨n - 7, by omega⟩
  simpa [Nat.sub_add_cancel hn] using h

theorem wcutoff_large (n : Nat) (hn : 43 ≤ n) (hu : n ≤ 102) : wcutoff n = 2 := by
  have h : wcutoff (n - 43 + 43) = 2 :=
    (by decide +kernel : ∀ i : Fin 60, wcutoff (i.val + 43) = 2) ⟨n - 43, by omega⟩
  simpa [Nat.sub_add_cancel hn] using h

set_option maxHeartbeats 18000000
set_option maxRecDepth 18000

private theorem quadResidual : ∀ i : Fin 19, ∀ j : Fin 3,
    ∀ p : Fin (wcutoff (2*(i.val+3)+j.val)), candidate p.val = true →
    ∀ k : Fin 11, 0 < k.val → p.val^k.val < wcutoff (2*(i.val+3)+j.val) →
    (j.val = 1 → p.val ≠ 2) →
    (i.val+3, p.val^k.val, j.val) ∈ quadRows.map ExtRow.key ∨
      (i.val+3, p.val^k.val, j.val) ∈ extExceptions := by
  decide +kernel

theorem quadCover (hd : 3 ≤ d) (hs : s ≤ 2) (hu : 2*d+s ≤ 102)
    (hp : p.Prime) (he : q = p^f) (hf : 0 < f) (hc : q < wcutoff (2*d+s))
    (ho : s = 1 → p ≠ 2) :
    (d,q,s) ∈ quadRows.map ExtRow.key ∨ (d,q,s) ∈ extExceptions := by
  have hq2 : 2 ≤ q := by
    rw [he]
    exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)
  have hn7 : 7 ≤ 2*d+s := by
    by_contra hlt
    have h6 : 2*d+s = 6 := by omega
    rw [h6] at hc
    simp [wcutoff] at hc
    omega
  have hdlt : d < 22 := by
    by_contra hge
    have h43 : 43 ≤ 2*d+s := by omega
    have hw2 := wcutoff_large (2*d+s) h43 hu
    omega
  have hf11 : f < 11 := by
    by_contra hge
    have hp2 : 2^11 ≤ p^11 := Nat.pow_le_pow_left hp.two_le 11
    have hp3 : p^11 ≤ p^f := Nat.pow_le_pow_right hp.pos (by omega)
    have hqbig : 2^11 ≤ q := by rw [he]; exact hp2.trans hp3
    have hwle := wcutoff_le (2*d+s) hn7 hu
    omega
  have hle : p ≤ q := by
    rw [he]
    exact Nat.le_self_pow hf.ne' p
  let i : Fin 19 := ⟨d - 3, by omega⟩
  have hi : i.val + 3 = d := Nat.sub_add_cancel hd
  have hpbound : p < wcutoff (2*(i.val+3)+(⟨s, by omega⟩ : Fin 3).val) := by
    dsimp only
    rw [hi]
    exact hle.trans_lt hc
  have hpk : p^f < wcutoff (2*(i.val+3)+(⟨s, by omega⟩ : Fin 3).val) := by
    dsimp only
    rw [hi, ← he]
    exact hc
  have ha := quadResidual i ⟨s, by omega⟩ ⟨p, hpbound⟩ (candidate_prime hp)
    ⟨f, by omega⟩ hf hpk ho
  try dsimp only at ha
  rw [← he, hi] at ha
  exact ha

#print axioms quadCover
#print axioms quadRows_valid
#print axioms wcutoff_le
#print axioms wcutoff_large

end
end HS.AlmostSimple.Quadratic
