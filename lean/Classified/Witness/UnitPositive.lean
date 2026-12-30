module

public import Witness.UnitConj

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

variable [Finite K] {F : MulAut (PSU K n)}

theorem select_view (h : FieldSize K q) (hn : 3≤n) (hv : Aligned F v u) :
    ∃ f : Vec K n → Vec K n, ∀ x, On v x → View F v u x (f x) := by
  classical
  have ht (x : Vec K n) : ∃ y, On v x → View F v u x y := by
    by_cases he : On v x
    · obtain ⟨y,hy,he'⟩ := aligned_chart h hn hv he.1 he.2
      exact ⟨y,fun _ => ⟨hy,he.2,he'⟩⟩
    exact ⟨0,fun e => (he e).elim⟩
  exact Classical.axiomOfChoice ht

theorem unitary_of_chart [IsSimpleGroup (PSU K n)] (h : FieldSize K q) (hn : 3≤n)
    (hv : lengthSq v=0) (hne : v≠0) (hu : lengthSq u=0)
    (f : Vec K n → Vec K n) (hf : ∀ x, On v x → View F v u x (f x))
    (he : ∀ x y, On v x → On v y → pair (f x) (f y)=pair x y) :
    F∈(unitAction K n).range := by
  obtain ⟨g,_,hg⟩ := extend h hv hne hu f
    (fun x hx => ⟨(hf x hx).linked.target,(hf x hx).right⟩) he
  refine ⟨g,aut_ext h hn hv hne _ _ ?_⟩
  intro x hx h1 a
  have hx' : On v x := ⟨hx,h1⟩
  have hy := (hf x hx').linked
  exact (unit_root g hx hy.target (hg x hx') a).trans (hy.param a).symm

#print axioms unitary_of_chart

end
end HS.AlmostSimple.Hermitian
