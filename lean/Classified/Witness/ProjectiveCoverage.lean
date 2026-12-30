module

public import Witness.ProjectiveCutoffs
public import Witness.ProjectiveResidualData

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

def Covered (n q f : ℕ) : Prop :=
  (n=3 ∧ q=3) ∨ (n=3 ∧ q=4) ∨ (n=4 ∧ q=3) ∨
    (n,q) ∈ tailParameters ∨ (n,q,f) ∈ residualRows.map Row.key

instance (n q f : ℕ) : Decidable (Covered n q f) := by
  unfold Covered
  infer_instance

set_option maxHeartbeats 16000000
set_option maxRecDepth 10000

private theorem three_prime : ∀ i : Fin 780,
    3 ≤ i.val → BinaryMass.keep 0 i.val=true → Covered 3 i.val 1 := by decide +kernel

private theorem three_power : ∀ i : Fin 57, ∀ j : Fin 12, 2 ≤ j.val →
    BinaryMass.keep 0 i.val=true → 3 ≤ i.val^j.val → i.val^j.val < 3200 →
    Covered 3 (i.val^j.val) j.val := by decide +kernel

private theorem other : ∀ a : Fin 19, ∀ i : Fin (floorQ (a.val+4)), ∀ j : Fin 8,
    BinaryMass.keep 0 i.val=true → 3 ≤ i.val^j.val → i.val^j.val < floorQ (a.val+4) →
    Covered (a.val+4) (i.val^j.val) j.val := by decide +kernel

private theorem cap_floor : ∀ a : Fin 19, floorQ (a.val+4) ≤ 240 := by decide +kernel

theorem below_cut {q p f : ℕ} (hn : 3≤n) (hp : p.Prime)
    (hq : q=p^f) (hf : 0<f) (hsmall : q < floorQ n) (hfield : 3≤q)
    (hprime : n=3 → f=1 → q<780) : Covered n q f := by
  have hk (h : p<1024) := (Finset.mem_filter.mp (BinaryMass.in_pool hp h (dvd_zero p))).2
  have hpq : p≤q := by
    rw [hq]; exact Nat.le_self_pow hf.ne' _
  have hr : 2^f ≤ q := by rw [hq]; exact Nat.pow_le_pow_left hp.two_le _
  by_cases h3 : n=3
  · subst n
    change q<3200 at hsmall
    by_cases h1 : f=1
    · subst f
      rw [pow_one] at hq
      subst q
      exact three_prime ⟨p,hprime rfl rfl⟩ hfield (hk (by omega))
    have h2 : 2≤f := by omega
    have hx : p<57 := by
      by_contra! h
      have hl := (Nat.pow_le_pow_left h 2).trans (Nat.pow_le_pow_right hp.pos h2)
      omega
    have hy : f<12 := by
      by_contra! h
      have hl := Nat.pow_le_pow_right (by decide : 0<2) h
      omega
    subst q
    exact three_power ⟨p,hx⟩ ⟨f,hy⟩ h2 (hk (by omega)) hfield hsmall
  have h23 : n<23 := by
    by_contra! h
    have he : floorQ n=3 := by
      unfold floorQ
      split <;> first | omega | (split <;> omega)
    omega
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, n=a+4 := ⟨n-4,by omega⟩
  have ha : a<19 := by omega
  have hcap : floorQ (a+4) ≤ 240 := cap_floor ⟨a,ha⟩
  have hy : f<8 := by
    by_contra! h
    have hl := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  subst q
  exact other ⟨a,ha⟩ ⟨p,by dsimp; omega⟩ ⟨f,hy⟩ (hk (by omega)) hfield hsmall

#print axioms below_cut

end HS.AlmostSimple.FieldGeometry
