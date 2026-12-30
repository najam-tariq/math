module

public import Witness.PolarEnvelope
public import Witness.PolarData

set_option backward.privateInPublic true

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.whnf.reducibleClassField false
set_option backward.defeqAttrib.useBackward true
set_option backward.dsimp.useDefEqAttr false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

open BinaryMass FieldGeometry
variable {d p f q : ℕ}

set_option synthInstance.maxSize 4096
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

private theorem small_check : ∀ a : Fin 11, ∀ i : Fin (min 240 (cutoff (a.val+2))),
    ∀ j : Fin 14, 3 ≤ i.val → keep 0 i.val=true → 0 < j.val →
    i.val^j.val < cutoff (a.val+2) →
    (a.val+2,i.val,j.val)∈residualRows.map Row.key := by
  decide +kernel

private theorem cutoff_le : ∀ a : Fin 11, cutoff (a.val+2) ≤ 15000 := by decide +kernel
private theorem cutoff_le' : ∀ a : Fin 10, cutoff (a.val+3) ≤ 240 := by decide +kernel

theorem cover (hd : 2≤d) (hp : p.Prime) (hp3 : 3≤p) (hq : q=p^f) (hf : 0<f)
    (hc : q<cutoff d) (he : d=2 → f=1 → p<240) :
    (d,p,f)∈residualRows.map Row.key := by
  have hle : p≤q := by rw [hq]; exact Nat.le_self_pow hf.ne' _
  have hd' : d<13 := by
    by_contra! hh
    have : cutoff d=3 := by unfold cutoff; split <;> omega
    omega
  have hb : cutoff d ≤ 15000 := by
    have h := cutoff_le ⟨d-2,by omega⟩
    simpa only [Nat.sub_add_cancel hd] using h
  have hp' : p<240 := by
    by_cases h2 : d=2
    · by_cases h1 : f=1
      · exact he h2 h1
      by_contra! h
      have hu := (Nat.pow_le_pow_left h 2).trans (Nat.pow_le_pow_right hp.pos (by omega : 2≤f))
      omega
    have h := cutoff_le' ⟨d-3,by omega⟩
    have hh : cutoff d ≤ 240 := by simpa only [Nat.sub_add_cancel (by omega : 3≤d)] using h
    omega
  have hf' : f<14 := by
    by_contra! h
    have hu := (Nat.pow_le_pow_left hp.two_le 14).trans (Nat.pow_le_pow_right hp.pos h)
    omega
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, d=a+2 := ⟨d-2,by omega⟩
  have ht := (Finset.mem_filter.mp (in_pool hp (by omega) (dvd_zero p))).2
  exact small_check ⟨a,by omega⟩ ⟨p,by dsimp; omega⟩ ⟨f,hf'⟩ hp3 ht hf (hq ▸ hc)

#print axioms cover

end
end HS.AlmostSimple.Polar
