module

public import Witness.QuadDisplacement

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


def Shared {G : Type} [Group G] (U : Subgroup G) (a : G) :=
  ∃ g : G, g*a*g⁻¹∈U ∧ ∃ b∈U, g*b*g⁻¹∉U

theorem shared_map {G : Type} [Group G] {U : Subgroup G} {a : G} (F : MulAut G)
    (hf : ∀ b, F b∈U ↔ b∈U) (ha : Shared U a) : Shared U (F a) := by
  obtain ⟨g,hg,b,hb,hn⟩ := ha
  refine ⟨F g,?_,F b,(hf _).mpr hb,?_⟩
  · rwa [←map_inv,←map_mul,←map_mul,hf]
  rwa [←map_inv,←map_mul,←map_mul,hf]

theorem conjugate_tr (h : TwoPairs Q) (g : Omega (plane Q)) (x y : E) [Finite K] :
    bar _ g * tr Q h x * (bar _ g)⁻¹=tr Q h y ↔
      g.val * push Q x * g.val⁻¹=push Q y := by
  let a := translation Q h (Multiplicative.ofAdd x)
  let b := translation Q h (Multiplicative.ofAdd y)
  change bar _ g * bar _ a * (bar _ g)⁻¹=bar _ b ↔ _
  rw [←map_inv,←map_mul,←map_mul]
  constructor
  · intro he
    haveI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
    have ht : (g*a*g⁻¹)^(ringChar K)=1 := by
      rw [conj_pow,show a^(ringChar K)=1 from translation_pow Q h _ _,mul_one,mul_inv_cancel]
    exact congrArg Subtype.val (primary_equal Q h _ ht (translation_pow Q h _ _) he)
  exact fun he => congrArg (bar _) (Subtype.ext he)

theorem conjugate_axis [Finite K] (h : TwoPairs Q) (hr : Regular Q)
    (g : Omega (plane Q)) {x : E} (hx : Q x≠0)
    (hm : bar _ g*tr Q h x*(bar _ g)⁻¹∈pointGroup Q h) :
    ∃ c : K, g.val.val (left K E)=c • left K E := by
  obtain ⟨y,hy⟩ := hm
  exact push_rigid Q hr hx g.val ((conjugate_tr Q h g x y.toAdd).mp hy.symm)

theorem normal_axis [Finite K] (h : TwoPairs Q) (hr : Regular Q) (g : Omega (plane Q)) :
    (∀ a∈pointGroup Q h, bar _ g*a*(bar _ g)⁻¹∈pointGroup Q h) ↔
    ∃ c : K, g.val.val (left K E)=c • left K E := by
  refine ⟨fun ht => ?_,point_line Q h g⟩
  obtain ⟨x,y,_,_,hx,hy,hp,_⟩ := h
  have hu : Q (x+y)≠0 := by rw [QuadraticMap.map_add Q,hx,hy,hp,zero_add,zero_add]; exact one_ne_zero
  exact conjugate_axis Q _ hr g hu (ht _ ⟨Multiplicative.ofAdd (x+y),rfl⟩)

#print axioms normal_axis

end
end HS.AlmostSimple.Quadratic
