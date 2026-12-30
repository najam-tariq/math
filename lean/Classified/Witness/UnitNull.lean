module

public import Witness.UnitFixed

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

theorem fixed_null [Finite K] [Fact p.Prime] (h : FieldSize K q) (hn : 3≤n)
    (hd : p ∣ q) (S : Sylow p (SU K n)) :
    ∃ x : Vec K n, lengthSq x=0 ∧ x≠0 ∧ ∀ g∈S, g.val *ᵥ x=x := by
  have hp : p ∣ Nat.card K := by rw [h.card,pow_two]; exact dvd_mul_of_dvd_left hd _
  obtain ⟨v,_,hv,hfix⟩ := fixed_subspace S ⊤ (by
    rw [Nat.card_congr (Submodule.topEquiv (R:=K) (M:=Vec K n)).toEquiv,Nat.card_fun,Nat.card_fin]
    exact hp.trans (dvd_pow_self _ (by omega))) (fun _ _ _ _ => trivial)
  by_cases h0 : pair v v=0
  · exact ⟨v,h0,hv,hfix⟩
  obtain ⟨w,hw,hw0,hwfix⟩ := fixed_subspace S (orth v) (by
    rw [orth_size hv]; exact hp.trans (dvd_pow_self _ (by omega))) (by
      intro g hg x hx
      change pair v _=0
      have he := preserve g v x
      rw [hfix g hg] at he
      exact he.trans hx)
  change pair v w=0 at hw
  by_cases h1 : pair w w=0
  · exact ⟨w,h1,hw0,hwfix⟩
  obtain ⟨c,hc⟩ := fixed_norm h (a:= -pair v v/pair w w)
    (by rw [star_div₀,star_neg,flip,flip]) (div_ne_zero (neg_ne_zero.mpr h0) h1)
  refine ⟨v+c • w,?_,?_,fun g hg => by rw [mulVec_add,mulVec_smul,hfix g hg,hwfix g hg]⟩
  · have hw' : pair w v=0 := by rw [←flip,hw,star_zero]
    change pair _ _=0
    simp only [left_add,right_add,left_smul,right_smul,hw,hw',mul_zero,zero_add,add_zero]
    rw [←mul_assoc,mul_comm c (star c),show star c*c=_ from hc,div_mul_cancel₀ _ h1,add_neg_cancel]
  · intro he
    exact h0 (by simpa [hw] using congrArg (pair v) he)

#print axioms fixed_null

end
end HS.AlmostSimple.Hermitian
