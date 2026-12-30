module

public import Bridge.LargeRays
public import Bridge.Power
public import Bridge.Directions
import all Bridge.Directions

public noncomputable section
namespace HS.Classified.Large
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LieType.Ree CFSG.LieType.Ree.ReeTag CFSG.LieType.Ree.LargeReeCover
open CFSG.LieType.Chevalley.RootOps
open CFSG.LieType.Ree.LargeReeInvolution
open scoped commutatorElement

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

variable {K : Type} [Field K] [Finite K] [CharP K F4.prime] {a : ℕ}
variable (hK : Nat.card K = 2 ^ (2 * a + 1))

open OrbitDifference HS.AlmostSimple

@[expose] def two : Directions (Fin 2) (Multiplicative K) (Multiplicative K) (F4.reeGamma K a) where
  u i := ray hK (A i) (A_ok i)
  v := ray hK Z Z_ok
  commute := by
    intro i j hij x y
    have e : Commute (curve a (A i) x.toAdd) (curve a (A j) y.toAdd) := by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact sep a AA _ _
      · exact (sep a AA _ _).symm
      · exact (hij rfl).elim
    exact Subtype.ext e.eq
  mix i x z := Subtype.ext (sep a (AZ i) x.toAdd z.toAdd).eq
  shear i x hx z := by
    have hx0 : x.toAdd ≠ 0 := fun h => hx (Multiplicative.toAdd.injective h)
    let s : K := z.toAdd / x.toAdd
    refine ⟨ray hK (B i) (B_ok i) (Multiplicative.ofAdd s),Subtype.ext ?_,?_⟩
    · change curve a (B i) s * curve a (A i) x.toAdd * (curve a (B i) s)⁻¹ =
        curve a (A i) x.toAdd * curve a Z z.toAdd
      rw [conjugate,show s * x.toAdd = z.toAdd from div_mul_cancel₀ _ hx0]
    · intro j hji b
      have he : Sep (B i) (A j) := by
        fin_cases i <;> fin_cases j
        · exact (hji rfl).elim
        · exact BA0
        · exact BA1
        · exact (hji rfl).elim
      exact Subtype.ext (sep a he s b.toAdd).eq

include hK in
theorem degree (X : Type) [Finite X] [MulAction (F4.reeGamma K a) X]
    [FaithfulSMul (F4.reeGamma K a) X] : (Nat.card K)^3 ≤ Nat.card X := by
  classical
  letI := Fintype.ofFinite (Multiplicative K)
  let s := (two hK).slice
  have hv : s.v = ray hK Z Z_ok := rfl
  have ht : ∃ z, s.v z ≠ 1 := by rw [hv]; exact nontrivial hK
  have hn : Nat.card (Multiplicative K) = Nat.card K := Nat.card_congr Multiplicative.toAdd
  have hm : Nat.card (Fin 2 → Multiplicative K) * Nat.card (Multiplicative K) =
      (Nat.card K)^3 := by rw [Nat.card_fun,Nat.card_fin,hn,pow_succ (Nat.card K) 2]
  rw [←hm]
  apply uniform X s ht
  · rw [hm,hn]
    have hc := (Nat.coprime_self_sub_right (show 1 ≤ Nat.card K from Nat.card_pos)).mpr
      (Nat.coprime_one_right _)
    exact hc.pow_left _
  · rw [hv]
    exact central_conj hK

include hK in
theorem index {S : Type} [Group S] [IsSimpleGroup S] [Finite S]
    (e : S ≃* F4.reeGamma K a) (H : Subgroup S) (hne : H ≠ ⊤) :
    (Nat.card K)^3 ≤ H.index := by
  letI : MulAction (F4.reeGamma K a) (S ⧸ H) := MulAction.compHom _ e.symm.toMonoidHom
  letI : FaithfulSMul (F4.reeGamma K a) (S ⧸ H) :=
    ⟨fun hv => e.symm.injective (cosetAction_injective_of_simple H hne (Equiv.ext hv))⟩
  exact degree hK (S ⧸ H)

#print axioms two
#print axioms degree
#print axioms index
end HS.Classified.Large
