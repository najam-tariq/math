module

public import Witness.UnitTwist

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

variable [Finite K] {F : MulAut (PSU K n)}

omit [Finite K] in
theorem pair_star (h : FieldSize K q) (x y : Vec K n) :
    pair (star x) (star y)=star (pair x y) := push_pair h starRingAut x y

theorem matched [IsSimpleGroup (PSU K n)] (h : FieldSize K q) (hn : 3≤n)
    (hv : Aligned F v u) (hne : v≠0) :
    ∃ σ : RingAut K, twist h n σ * F∈(unitAction K n).range := by
  obtain ⟨f,hf⟩ := select_view h hn hv
  rcases global_rule h hn hv with he|he
  · refine ⟨1,?_⟩
    rw [map_one,one_mul]
    exact unitary_of_chart h hn hv.source hne hv.target f hf
      (fun x y hx hy => he _ _ _ _ (hf _ hx) (hf _ hy))
  obtain ⟨c,hc⟩ := fixed_norm h (a:= -1) (by simp) (by simp)
  have hu : lengthSq (-c • star u)=0 :=
    null_smul (push_null h starRingAut hv.target) (-c)
  refine ⟨starRingAut,unitary_of_chart h hn hv.source hne hu (fun x => c • star (f x)) ?_ ?_⟩
  · intro x hx
    refine ⟨star_align h (hf x hx).linked hc,hx.2,?_⟩
    rw [left_smul,right_smul,pair_star h,(hf x hx).right,star_one,mul_one,star_neg,
      neg_mul,show star c*c= -1 from hc,neg_neg]
  intro x y hx hy
  try dsimp only
  rw [left_smul,right_smul,pair_star h,he _ _ _ _ (hf _ hx) (hf _ hy),
    ←mul_assoc,show star c*c= -1 from hc,star_neg,star_star,neg_one_mul,neg_neg]

#print axioms matched

end
end HS.AlmostSimple.Hermitian
