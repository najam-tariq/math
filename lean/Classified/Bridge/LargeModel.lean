module

public import Bridge.LargeDegree
public import Bridge.PrimeTail
public import CFSG.LieType.Chevalley.OrdinaryExceptionalOuterTwoPart
public import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogLargeReeModel

public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted CFSG.Blueprint CFSG.LieType.Ree
open CFSG.LieType.Chevalley CFSG.LocalAnalysis.ComponentInitial
open CFSG.ComponentClassification.UnbalancedCatalog
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {S : Type} [Group S] [Finite S] [IsSimpleGroup S] {f : ℕ}

theorem large_index (h : ReeTitsModel S .twistedF4 2 f) (H : Subgroup S) (hh : H ≠ ⊤) :
    (2^f)^3 ≤ H.index := by
  obtain ⟨_,_,_,_,_,_,he⟩ := large_Ree_model_field_outer_group_and_inner_involutions S 2 f h
  obtain ⟨ha,a,hf,K,_,_,hK,hw⟩ := h
  letI : CharP K ReeTag.F4.prime :=
    finite_field_prime_power_characteristic Nat.prime_two ha.2.1 hK
  obtain ⟨u⟩ := (he a K hf hK hw).1
  have hK' : Nat.card K = 2^(2*a+1) := hK.trans (congrArg (2^·) hf)
  have ht := Large.index hK' u H hh
  rwa [hK] at ht

@[expose] def large_cofactor (q : ℕ) := (q^6+1)*(q^4-1)*(q^3+1)*(q-1)

theorem large_cofactor_le {q : ℕ} (hq : 2 ≤ q) : large_cofactor q ≤ q^16 := by
  have b (n : ℕ) : q^n+1 ≤ q^(n+1) := by
    rw [pow_succ]
    have hp : 0 < q^n := pow_pos (by omega) _
    exact (show q^n+1 ≤ q^n*2 by omega).trans (Nat.mul_le_mul_left _ hq)
  calc
    _ ≤ q^7 * q^4 * q^4 * q :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (b 6) (Nat.sub_le _ _)) (b 3))
        (Nat.sub_le _ _)
    _ = _ := by ring

#print axioms large_index
#print axioms large_cofactor_le

end HS.Classified
