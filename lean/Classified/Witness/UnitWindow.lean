module

public import Witness.UnitExchange

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n d : ℕ}

structure Window (K : Type) [Field K] [StarRing K] (n d : ℕ) where
  v : Vec K n
  L : Vec K d →ₗ[K] Vec K n
  null : lengthSq v=0
  ne : v≠0
  perp : ∀ x, pair v (L x)=0
  iso : ∀ x y, pair (L x) (L y)=pair x y

def skip (K : Type) [Field K] (d : ℕ) : Vec K d →ₗ[K] Vec K (d+1) where
  toFun x := Fin.cons 0 x
  map_add' x y := by
    funext i
    cases i using Fin.cases <;> simp
  map_smul' c x := by
    funext i
    cases i using Fin.cases <;> simp

theorem pair_cons (a b : K) (x y : Vec K d) :
    pair (Fin.cons a x) (Fin.cons b y)=star a*b+pair x y := by
  simp [pair,dotProduct,Fin.sum_univ_succ]

def standardWindow (K : Type) [Field K] [StarRing K] [CharP K 2] (d : ℕ) :
    Window K (d+2) d where
  v := Fin.cons 1 (Fin.cons 1 0)
  L := (skip K (d+1)).comp (skip K d)
  null := by
    change pair (Fin.cons (1:K) (Fin.cons 1 (0:Vec K d))) _=0
    simp [pair_cons,CharTwo.add_self_eq_zero]
  ne := by intro he; simpa using congrFun he 0
  perp x := by simp [skip,pair_cons]
  iso x y := by simp [skip,pair_cons]

variable (W : Window K n d) {α : Type} [MulAction (SU K n) α]
def held (x : α) (z : Vec K d) : Prop :=
  ∃ g, step W.v (W.L z) g ∧ g • x=x

def layer (x : α) : Set α := {y | ∃ z g, step W.v (W.L z) g ∧ g • x=y}

theorem cross_lift (x y : Vec K d) : cross (W.L x) (W.L y)=cross x y := by
  rw [cross,W.iso,W.iso]; rfl

theorem held_ortho [CharP K 2] (h : FieldSize K 2) {x : α} (hx : toggle W.null • x≠x)
    {a b : Vec K d} (ha : held W x a) (hb : held W x b) : cross a b=0 := by
  obtain ⟨g,hg,he⟩ := ha
  obtain ⟨k,hk,hf⟩ := hb
  refine (cross_bit h a b).resolve_right (fun e => hx ?_)
  have ht := hg.exchange hk W.null (W.perp _) (W.perp _) ((cross_lift W a b).trans e)
  have hh := congrArg (fun l : SU K n => l • x) ht
  simpa only [SemigroupAction.mul_smul,he,hf] using hh.symm

theorem held_count [Finite K] [CharP K 2] (h : FieldSize K 2) {x : α}
    (hx : toggle W.null • x≠x) : Nat.card {z // held W x z} ≤ 2^d := by
  classical
  let L := {z | held W x z}
  letI := Fintype.ofFinite L
  have he := orth_count h L.toFinset (by
    intro a ha b hb
    rw [Set.mem_toFinset] at ha hb
    exact held_ortho W h hx ha hb)
  rw [Set.toFinset_card,←Nat.card_eq_fintype_card] at he
  exact he

#print axioms held_ortho
#print axioms held_count

end
end HS.AlmostSimple.Hermitian
