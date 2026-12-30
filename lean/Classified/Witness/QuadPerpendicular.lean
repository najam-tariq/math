module

public import Witness.QuadIntersect

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000


theorem tr_nonzero (h : TwoPairs Q) {x : E} (hn : x≠0) : tr Q h x≠1 := by
  intro he
  exact hn (Multiplicative.ofAdd.injective (point_injective Q h
    (show pointMap Q h (Multiplicative.ofAdd x)=pointMap Q h (Multiplicative.ofAdd 0)
      from he.trans (map_one (pointMap Q h)).symm)))

theorem line_back (g : orth (plane Q)) (c : K)
    (hc : (g⁻¹).val (left K E)=c • left K E) :
    ∃ d : K, g.val (left K E)=d • left K E := by
  have ht : c≠0 := by
    intro hz
    have he := (g⁻¹).val.map_eq_zero_iff.mp (hc.trans (by rw [hz,zero_smul]))
    exact one_ne_zero (α:=K) (congrArg Prod.fst he)
  have he := g.val.symm_apply_eq.mp hc
  rw [map_smul] at he
  exact ⟨c⁻¹,(inv_smul_smul₀ ht _).symm.trans (congrArg (c⁻¹ • ·) he.symm)⟩

variable [Finite K]

theorem hits_iff (h : TwoPairs Q) (g : Omega (plane Q)) :
    Hits (pointGroup Q h) (bar _ g) ↔ (g.val.val (left K E)).2.1=0 := by
  constructor
  · rintro ⟨_,⟨x,rfl⟩,hne,y,hy⟩
    have ht := (conjugate_tr Q h g x.toAdd y.toAdd).mp hy.symm
    rw [mul_inv_eq_iff_eq_mul] at ht
    have he := congrArg (fun k : orth (plane Q) => k.val (left K E)) ht
    try dsimp only at he
    rw [act_mul,push_left,act_mul,push_eval] at he
    have hz : (g.val.val (left K E)).2.1 • y.toAdd=0 := by
      have hh := congrArg (fun v => v.2.2) he
      exact add_left_cancel (hh.symm.trans (add_zero _).symm)
    refine (smul_eq_zero.mp hz).resolve_right (fun e => ?_)
    have hy0 : y=1 := Multiplicative.toAdd.injective e
    rw [hy0,map_one] at hy
    have hc := mul_inv_eq_one.mp hy.symm
    exact hne (mul_left_cancel (hc.trans (mul_one _).symm))
  intro hg
  obtain ⟨hp,ht⟩ := perp_push Q g.val hg
  let y := (g.val⁻¹).val (left K E)
  by_cases he : y.2.2=0
  · have hh := line_back Q g.val y.1 (by
      change y=y.1 • left K E
      change y.2.1=0 at hp
      ext <;> simp [left,he,hp])
    have h' := h
    obtain ⟨u,b,_,_,_,_,hub,_⟩ := h'
    have hn : u≠0 := by intro e; simp [e] at hub
    have hm : tr Q h u∈pointGroup Q h := ⟨_,rfl⟩
    exact ⟨_,hm,tr_nonzero Q _ hn,point_line Q h g hh _ hm⟩
  exact ⟨tr Q h y.2.2,⟨_,rfl⟩,tr_nonzero Q _ he,
    ⟨Multiplicative.ofAdd (-(g.val.val (left K E)).2.2),((conjugate_tr Q h g _ _).mpr ht).symm⟩⟩

#print axioms hits_iff

end
end HS.AlmostSimple.Quadratic
