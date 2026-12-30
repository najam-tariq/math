module

public import Witness.QuadTravel

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


def Adj (x y : E) : Prop :=
  Q y=0 ∧ polar Q x y=0 ∧ ¬∃ c : K, y=c • x

abbrev Near (x : E) := {y : E // Adj Q x y}

theorem adj_map (g : orth Q) (x y : E) :
    Adj Q (g.val x) (g.val y) ↔ Adj Q x y := by
  unfold Adj
  rw [g.property,preserve]
  simp only [←map_smul,g.val.injective.eq_iff]

theorem adj_left (y : PlaneSpace K E) :
    Adj (plane Q) (left K E) y ↔ y.2.1=0 ∧ Q y.2.2=0 ∧ y.2.2≠0 := by
  rw [Adj,left_pair,plane_eval]
  constructor
  · rintro ⟨hq,he,hn⟩
    rw [he,mul_zero,zero_add] at hq
    exact ⟨he,hq,fun h => hn ⟨y.1,by ext <;> simp [left,he,h]⟩⟩
  rintro ⟨he,hq,hn⟩
  refine ⟨by rw [he,mul_zero,zero_add,hq],he,?_⟩
  rintro ⟨c,rfl⟩
  exact hn (smul_zero c)

def left_neighbors : Near (plane Q) (left K E) ≃ K × Singular Q where
  toFun y := (y.val.1,⟨y.val.2.2,((adj_left Q _).mp y.property).2⟩)
  invFun y := ⟨(y.1,0,y.2.val),(adj_left Q _).mpr ⟨rfl,y.2.property⟩⟩
  left_inv y := Subtype.ext (Prod.ext rfl (Prod.ext ((adj_left Q _).mp y.property).1.symm rfl))
  right_inv _ := rfl

def TransNull (Q : QuadraticForm K E) : Prop :=
  ∀ x y : Singular Q, ∃ g : Omega Q, g.val.val x.val=y.val

theorem plane_trans (hr : Regular Q) (hs : Nonempty (Singular Q)) :
    TransNull (plane Q) := fun x y =>
  derived_transitive Q hr hs x.property.1 x.property.2 y.property.1 y.property.2

theorem near_count [Finite K] [Finite E] (hr : Regular Q) (x : Singular (plane Q)) :
    Nat.card (Near (plane Q) x.val)=Nat.card K * Nat.card (Singular Q) := by
  obtain ⟨g,hg⟩ := transitive _ (plane_regular _ hr) (left_zero Q)
    (fun e => one_ne_zero (α:=K) (congrArg Prod.fst e)) x.property.1 x.property.2
  let j : Near (plane Q) (left K E) ≃ Near (plane Q) x.val :=
    g.val.toEquiv.subtypeEquiv (fun y => by
      change Adj _ _ _ ↔ Adj _ _ (g.val y)
      rw [←hg,adj_map])
  rw [←Nat.card_congr j,Nat.card_congr (left_neighbors Q),Nat.card_prod]

#print axioms near_count

end
end HS.AlmostSimple.Quadratic
