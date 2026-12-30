module

public import Witness.UnitPhaseAt

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n d q p : ℕ} {v w z : Vec K n}

theorem trivial_stab [Finite K] (h : FieldSize K q) (hp : q.Prime)
    (M : AddSubgroup (traceZero K)) (hm : M≠⊤) : M=⊥ := by
  have hd : Nat.card M ∣ Nat.card (traceZero K) := dvd_of_mul_left_eq _ M.index_mul_card
  rw [trace_card h] at hd
  rcases (Nat.dvd_prime hp).mp hd with e|e
  · exact M.eq_bot_of_card_eq e
  have he := M.index_mul_card
  rw [trace_card h,e] at he
  exact (hm (AddSubgroup.index_eq_one.mp (Nat.eq_of_mul_eq_mul_right hp.pos
    (he.trans (one_mul q).symm)))).elim

theorem null_probe [Finite K] (h : FieldSize K q) {a : Vec K 2} (ha : a≠0) :
    ∃ z, lengthSq z=0 ∧ pair z a≠0 := by
  obtain ⟨r,hr⟩ := fixed_norm h (a:= -1) (by simp) (by simp)
  let W := frame hr 0
  obtain ⟨u,hu⟩ := chart_partner h W.null W.ne
  by_contra! he
  apply ha
  apply chart_ext h W.null hu
  · rw [←flip,he _ W.null,star_zero,left_zero]
  intro z hz
  rw [←flip,he _ hz.1,star_zero,left_zero]

theorem odd_break [Finite K] (h : FieldSize K q) (hp : q.Prime) (h2 : (2:K)≠0)
    (W : Window K n 2) : Breaker W := by
  intro M hm a ha
  obtain ⟨z,hz,hza⟩ := null_probe h ha
  obtain ⟨t,ht,he⟩ := skew_exists h
  let u : traceZero K := ⟨t,he⟩
  have hv : lengthSq (W.L z)=0 := (W.iso z z).trans hz
  let g := transvection hv u
  let b := a+(t*pair z a) • z
  refine ⟨g,1,b,?_,?_,Or.inl (by simp [norm]),?_⟩
  · unfold g
    rw [tr_apply,←flip W.v,W.perp,star_zero,mul_zero,zero_smul,add_zero,one_smul]
  · unfold g b
    rw [star_one,one_smul,tr_apply,W.iso,map_add,map_smul]
  rw [trivial_stab h hp M hm,AddSubgroup.mem_bot]
  intro e
  have hh : pair b a-pair a b=0 := congrArg Subtype.val e
  unfold b at hh
  rw [left_add,left_smul,right_add,right_smul,StarMul.star_mul,flip,he] at hh
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero h2 ht) hza) (show pair a z≠0 by rw [←flip]; simpa using hza)
  linear_combination -hh

#print axioms odd_break

end
end HS.AlmostSimple.Hermitian
