module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public import Mathlib.GroupTheory.Index
import Bridge.Largest
import CFSG.HardMathSupport.Solomon.Coordinator.SporOrders

public section
namespace HS.Classified
open TauCeti
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

@[expose] noncomputable def outCard (S : Type) [Group S] : ℕ :=
  (MulAut.conj : S →* MulAut S).range.index

@[expose] def size : SporadicName → ℕ
  | .M11 => 7920
  | .M12 => 95040
  | .M22 => 443520
  | .M23 => 10200960
  | .M24 => 244823040
  | .J1 => 175560
  | .J2 => 604800
  | .HS => 44352000
  | .J3 => 50232960
  | .McL => 898128000
  | .He => 4030387200
  | .Ru => 145926144000
  | .Suz => 448345497600
  | .ONan => 460815505920
  | .Co3 => 495766656000
  | .Co2 => 42305421312000
  | .Fi22 => 64561751654400
  | .HN => 273030912000000
  | .Ly => 51765179004000000
  | .Th => 90745943887872000
  | .Fi23 => 4089470473293004800
  | .Co1 => 4157776806543360000
  | .J4 => 86775571046077562880
  | .Fi24Prime => 1255205709190661721292800
  | .B => 4154781481226426191177580544000000
  | .M => 808017424794512875886459904961710757005754368000000000

theorem listed_sizes (s : SporadicName) : Nat.card s.Group = size s := by
  apply (CFSG.HardMathSupport.Solomon.Coordinator.sporadicOrdersTable_holds s).trans
  cases s <;> rfl

variable {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
theorem b_bound (e : S ≃* SporadicName.B.Group) :
    outCard S = 1 ∧ ∀ H : Subgroup S, H ≠ ⊤ → 4096 ≤ H.index :=
  (baby_data e).2
theorem m_bound (e : S ≃* SporadicName.M.Group) :
    outCard S = 1 ∧ ∀ H : Subgroup S, H ≠ ⊤ → 8192 ≤ H.index :=
  (monster_data e).2

#print axioms listed_sizes
#print axioms b_bound
#print axioms m_bound
end HS.Classified
