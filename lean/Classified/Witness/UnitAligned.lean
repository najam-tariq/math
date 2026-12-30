module

public import Witness.UnitTest

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

variable {F : MulAut (PSU K n)}

structure Aligned (F : MulAut (PSU K n)) (x y : Vec K n) : Prop where
  source : lengthSq x=0
  target : lengthSq y=0
  param : ∀ a : Parameter K, F (root source a)=root target a

variable [Finite K]

theorem par_exists (h : FieldSize K q) : ∃ a : Parameter K, a≠1 := by
  have ht : Nat.card (Parameter K)=q := trace_card h
  letI : Nontrivial (Parameter K) := Finite.one_lt_card_iff_nontrivial.mp (ht.symm ▸ h.two)
  exact exists_ne _

theorem Aligned.norm_eq (h : FieldSize K q) (hn : 3≤n)
    (hx : Aligned F x y) (hv : Aligned F v w) :
    norm (pair y w)=norm (pair x v) := by
  obtain ⟨a,ha⟩ := par_exists h
  by_cases e : pair x v=0
  · have hc := ((root_comm h hn hx.source hv.source ha ha).mpr e).map F
    rw [hx.param,hv.param,root_comm h hn hx.target hv.target ha ha] at hc
    rw [hc,e]
  obtain ⟨b,hb,ht⟩ := matching ha (norm_fixed _) (norm_ne e)
  have hh := ((test_iff h hn hx.source hv.source ha hb).mpr ht).map F
  rw [hx.param,hv.param,test_iff h hn hx.target hv.target ha hb] at hh
  exact mul_left_cancel₀ (mul_ne_zero (par_ne ha) (par_ne hb)) (add_left_cancel (hh.trans ht.symm))

#print axioms Aligned.norm_eq

end
end HS.AlmostSimple.Hermitian
