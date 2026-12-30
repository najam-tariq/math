module
public import Bridge.OrbitDifference
public import Bridge.Power
public import CFSG.LieType.Ree.SmallReeFrattini
public import CFSG.LieType.Ree.SmallReeModelSchreier

public section
namespace HS.Classified.Ree
open CFSG.Blueprint CFSG.LieType.Ree CFSG.LieType.Ree.ReeTag
open HS.AlmostSimple HS.AlmostSimple.Weighted HS.Classified.OrbitDifference
open CFSG.Blueprint.Chevalley
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
noncomputable section
variable {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K G2.prime] (hK : Nat.card K = 3^(2*a+1))

def c (x y z : K) : G2.reeGamma K a :=
  ⟨smallReeCoord a K x y z, (smallReeCoord_mem_reeFixedPosUnipotent hK x y z).2⟩

theorem c_mul (t b u s d v : K) :
    c hK t b u * c hK s d v = c hK (t+s) (b+d+smallReeSigma a t*s)
      (u+v-b*s+smallReeSigma a t*s^2) :=
  Subtype.ext (smallReeCoord_mul hK t b u s d v)

theorem c_add (b u d v : K) :
    c hK 0 b u * c hK 0 d v = c hK 0 (b+d) (u+v) := by simp [c_mul]

theorem c_zero : c hK 0 0 0 = 1 := Subtype.ext smallReeCoord_zero

theorem c_injective {x y z x' y' z' : K}
    (h : c hK x y z = c hK x' y' z') : x=x' ∧ y=y' ∧ z=z' :=
  smallReeCoordU_injective (hK:=hK) (Subtype.ext (congrArg (fun g : G2.reeGamma K a => g.val) h))

def middle : Multiplicative K →* G2.reeGamma K a where
  toFun b := c hK 0 b.toAdd 0
  map_one' := c_zero hK
  map_mul' x y := by rw [c_add,add_zero];rfl

def last : Multiplicative K →* G2.reeGamma K a where
  toFun z := c hK 0 0 z.toAdd
  map_one' := c_zero hK
  map_mul' x y := by rw [c_add,add_zero];rfl

def slice : Slice (Multiplicative K) (Multiplicative K) (G2.reeGamma K a) where
  u := middle hK
  v := last hK
  mix b d := by
    change c hK 0 b.toAdd 0 * c hK 0 0 d.toAdd = c hK 0 0 d.toAdd * c hK 0 b.toAdd 0
    simp [c_add]
  shift b hb d := by
    have h : b.toAdd ≠ 0 := fun h => hb (Multiplicative.toAdd.injective h)
    refine isConj_iff.mpr ⟨c hK (d.toAdd / b.toAdd) 0 0,?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    change _ * c hK 0 b.toAdd 0 = c hK 0 b.toAdd 0 * c hK 0 0 d.toAdd * _
    simp [c_mul,smallReeSigma_zero,mul_div_cancel₀ _ h]

include hK in
theorem field_twist (b : K) : (b ^ 3^(a+1)) ^ 3^a = b := by
  letI := Fintype.ofFinite K
  rw [← pow_mul,← pow_add,show a+1+a=2*a+1 by omega,←hK,Nat.card_eq_fintype_card]
  exact FiniteField.pow_card _

#print axioms c_injective
#print axioms slice

theorem transitive_center (z w : Multiplicative K) (hz : z ≠ 1) (hw : w ≠ 1) :
    IsConj ((slice hK).v z) ((slice hK).v w) := by
  have hz0 : z.toAdd ≠ 0 := fun h => hz (Multiplicative.toAdd.injective h)
  have hw0 : w.toAdd ≠ 0 := fun h => hw (Multiplicative.toAdd.injective h)
  let u := Units.mk0 ((w.toAdd / z.toAdd) ^ 3^(a+1))
    (pow_ne_zero _ (div_ne_zero hw0 hz0))
  let g : G2.reeGamma K a := ⟨smallReeTorusElt a K u, (smallReeTorusElt_mem hK u).2⟩
  refine isConj_iff.mpr ⟨g,Subtype.ext ?_⟩
  change smallReeTorusElt a K u * smallReeCoord a K 0 0 z.toAdd * (smallReeTorusElt a K u)⁻¹ =
    smallReeCoord a K 0 0 w.toAdd
  have hu : (u:K) ^ 3^a = w.toAdd / z.toAdd := field_twist hK _
  rw [smallReeTorusElt_conj_smallReeCoord hK, mul_zero, mul_zero, hu, div_mul_cancel₀ _ hz0]

include hK in
theorem size_bound (X : Type) [Finite X] [MulAction (G2.reeGamma K a) X]
    [FaithfulSMul (G2.reeGamma K a) X] :
    (Nat.card K)^2 ≤ Nat.card X := by
  have hne : ∃ z, (slice hK).v z ≠ 1 := by
    refine ⟨Multiplicative.ofAdd 1, fun he => ?_⟩
    change c hK 0 0 1 = 1 at he
    exact one_ne_zero (c_injective hK (he.trans (c_zero hK).symm)).2.2
  have ht : Nat.card (Multiplicative K) = Nat.card K :=
    Nat.card_congr Multiplicative.toAdd
  have hi : Nat.Coprime (Nat.card (Multiplicative K) * Nat.card (Multiplicative K))
      (Nat.card (Multiplicative K)-1) := by
    have hp : 1 ≤ Nat.card (Multiplicative K) := Nat.card_pos
    have hh := (Nat.coprime_self_sub_right hp).mpr (Nat.coprime_one_right _)
    exact hh.mul_left hh
  letI := Fintype.ofFinite (Multiplicative K)
  have hm := uniform X (slice hK) hne hi (transitive_center hK)
  rwa [ht,← sq] at hm

#print axioms transitive_center
#print axioms size_bound
end
end HS.Classified.Ree
