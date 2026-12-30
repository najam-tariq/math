module

public import Witness.UnitTable
public import Witness.UnitMinimum

set_option backward.privateInPublic true

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.whnf.reducibleClassField false
set_option backward.defeqAttrib.useBackward true
set_option backward.dsimp.useDefEqAttr false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

variable {n q p f : ℕ}

set_option synthInstance.maxSize 4096
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private theorem finite_cover : ∀ i : Fin 102, 6 ≤ i.val → ∀ a : Fin (cutoff i.val),
    a.val.Prime → ∀ j : Fin 8, 0<j.val → a.val^j.val < cutoff i.val →
      (i.val,a.val^j.val,j.val)∈residualRows.map Row.key := by decide +kernel

private theorem cap_cut : ∀ i : Fin 102, cutoff i.val ≤ 130 := by decide +kernel

theorem cover (hn : 6≤n) (hn' : n<102) (hp : p.Prime) (hq : q=p^f) (hf : 0<f)
    (hc : q<cutoff n) : (n,q,f)∈residualRows.map Row.key := by
  have ha : p < cutoff n := (Nat.le_self_pow hf.ne' p).trans_lt (hq ▸ hc)
  have hf' : f<8 := by
    by_contra! h
    have he : 2^8 ≤ p^f := (Nat.pow_le_pow_left hp.two_le 8).trans (Nat.pow_le_pow_right hp.pos h)
    have hh : cutoff n ≤ 130 := cap_cut ⟨n,hn'⟩
    omega
  subst q
  exact finite_cover ⟨n,hn'⟩ hn ⟨p,ha⟩ hp ⟨f,hf'⟩ hf hc

theorem mass [Finite K] {X : Type} [Group X] [Finite X] [IsSimpleGroup X]
    (h : FieldSize K q) (hn : 6≤n) (e : X ≃* PSU K n) (hp : p.Prime)
    (hq : q=p^f) (hf : 0<f) (hm : bits q n < 100) :
    kernelMass X * quotientMassBound (weight n q f) < 1 := by
  have hn' : n<102 := by by_contra! he; exact hm.not_ge (high_bits h.two he)
  have ho := Nat.card_congr e.toEquiv
  rcases le_or_gt (cutoff n) q with hc|hc
  · refine middle_mass h hp hq hf hn hm hc ho ?_
    letI : IsSimpleGroup (PSU K n) := e.symm.isSimpleGroup
    intro H hH
    let L := H.map e.toMonoidHom
    have hl : L≠⊤ := fun he =>
      hH (Subgroup.index_eq_one.mp ((H.index_map_equiv e).symm.trans (Subgroup.index_eq_one.mpr he)))
    letI : FaithfulSMul (PSU K n) (PSU K n ⧸ L) :=
      ⟨fun he => cosetAction_injective_of_simple L hl (Equiv.ext he)⟩
    exact (rows_degree h (by omega : 3≤n/2) (by omega : 2*(n/2)≤n) (PSU K n ⧸ L)).trans_eq (H.index_map_equiv e)
  obtain ⟨r,hr,he⟩ := List.mem_map.mp (cover hn hn' hp hq hf hc)
  exact Row.apply h hn ho (minimum_index h hn e) _ (residualRows_valid r hr) he

#print axioms cover
#print axioms mass

end
end HS.AlmostSimple.Hermitian
