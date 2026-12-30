module

public import Witness.UnitThreeScale

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n d q p : ℕ} {v w z : Vec K n}

theorem ninth [Finite K] (h : FieldSize K 5) :
    ∃ c : K, c≠0 ∧ star (star c*(star c/c))≠star c*(star c/c) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=Kˣ)
  let c := g.val
  have hc : c≠0 := g.ne_zero
  have hh : star c*(star c/c)=c^9 := by
    rw [h.conj]; field_simp
  refine ⟨c,hc,?_⟩
  rw [hh,h.conj,←pow_mul]
  intro he
  have hp : c^36=1 := mul_right_cancel₀ (pow_ne_zero 9 hc)
    (by rw [←pow_add,one_mul]; exact he)
  have hd := orderOf_dvd_of_pow_eq_one (x:=g) (show g^36=1 from Units.ext hp)
  rw [orderOf_eq_card_of_forall_mem_zpowers hg,units_size h] at hd
  absurd hd
  decide

theorem five_break [Finite K] (h : FieldSize K 5) {r : K} (hr : norm r= -1) :
    Breaker (frame hr 1) := by
  intro M hm a ha
  obtain ⟨c,hc,hc'⟩ := ninth h
  obtain ⟨g,hg,he⟩ := stretch_three h hr hc a
  have hM := trivial_stab h (by decide) M hm
  let b := star c*(star c/c)
  refine ⟨g,c,b • a,hg,he,Or.inr hM,?_⟩
  rw [hM,AddSubgroup.mem_bot]
  intro e
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  have hz : phaseAt i b a=b • a := by
    funext j
    simp [phaseAt,Subsingleton.elim j i]
  rw [←hz] at e
  exact mul_ne_zero (sub_ne_zero.mpr hc') (norm_ne (show a i≠0 from hi))
    ((phase_val i b a).symm.trans (congrArg Subtype.val e))

#print axioms five_break

end
end HS.AlmostSimple.Hermitian
