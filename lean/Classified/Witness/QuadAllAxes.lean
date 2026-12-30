module

public import Witness.QuadChart

@[expose] public section

open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000


variable [Finite K] {F : MulAut (AxisGroup Q)}
    {L : PlaneSpace K E ≃+ PlaneSpace K E} {σ : K ≃+* K} {c : K}

theorem from_chart (h : TwoPairs Q) (hr : Regular Q) (hf : Stable Q h F)
    (hs : Similitude (plane Q) L σ c) (hl : ∀ v, (L v).2.1=σ v.2.1)
    (hm : ChartMatch Q F L) (g k : Omega (plane Q)) (ha : Match Q F g k) :
    ∃ a : K, axis Q k=a • L (axis Q g) := by
  by_cases he : (axis Q g).2.1=0
  · refine boundary_test Q hr ?_ ?_ (axis_null Q k) ?_ ((match_height Q h hf ha).mp he) ?_
    · rw [hs.2.2,axis_null,map_zero,mul_zero]
    · exact L.map_ne_zero_iff.mpr (axis_ne Q g)
    · rw [hl,he,map_zero]
    intro t
    obtain ⟨x,hx⟩ := hm.2 t
    obtain ⟨i,j,hij,hi,b,hb,hj⟩ := hm.1 x
    have ht := match_perp Q h hf ha hij
    rw [hi,hj,polar_smul_right,smul_eq_mul,mul_eq_zero,or_iff_right hb] at ht
    rw [←hx,sim_perp _ hs]
    exact ht
  obtain ⟨x,hx⟩ := to_chart Q g he
  obtain ⟨i,j,hij,hi,b,_,hj⟩ := hm.1 x
  obtain ⟨r,hr'⟩ := match_axis Q h hr hf hij ha (axis Q g).2.1 (by rw [hi]; exact hx)
  have hn : σ (axis Q g).2.1≠0 := σ.map_ne_zero_iff.mpr he
  refine ⟨r*b/σ (axis Q g).2.1,?_⟩
  conv_rhs => arg 2; rw [hx,hs.2.1]
  rw [hr',hj,smul_smul,smul_smul,div_mul_cancel₀ _ hn]

def Follows (F : MulAut (AxisGroup Q)) (L : PlaneSpace K E ≃+ PlaneSpace K E) :=
  ∀ g k : Omega (plane Q), Match Q F g k →
    ∀ x, plane Q x=0 → ∃ a : K, k.val.val (L x)=a • L (g.val.val x)

omit [Finite K] in
theorem follow_axes (ht : TransNull (plane Q))
    (he : ∀ g k, Match Q F g k → ∃ a : K, axis Q k=a • L (axis Q g)) :
    Follows Q F L := by
  intro g k hg x hx
  by_cases h0 : x=0
  · exact ⟨0,by simp [h0]⟩
  obtain ⟨i,hi⟩ := ht ⟨left K E,left_zero _,fun e => one_ne_zero (α:=K) (congrArg Prod.fst e)⟩
    ⟨x,hx,h0⟩
  change axis Q i=x at hi
  obtain ⟨j,hj⟩ := (show Function.Surjective (bar (plane Q)) from QuotientGroup.mk'_surjective _)
    (F (bar _ i))
  have hij : Match Q F i j := hj.symm
  obtain ⟨a,ha⟩ := he i j hij
  obtain ⟨b,hb⟩ := he _ _ (match_mul Q hg hij)
  have hn : a≠0 := fun e => axis_ne Q j (ha.trans (by rw [e,zero_smul]))
  change k.val.val (axis Q j)=b • L (g.val.val (axis Q i)) at hb
  rw [ha,map_smul,hi] at hb
  exact ⟨a⁻¹*b,by rw [mul_smul,←hb,inv_smul_smul₀ hn]⟩

#print axioms from_chart
#print axioms follow_axes

end
end HS.AlmostSimple.Quadratic
