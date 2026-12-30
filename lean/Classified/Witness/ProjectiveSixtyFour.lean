module

public import Witness.ProjectiveResidualExtensions
public import Witness.ProjectiveRankTwoBorel

set_option backward.privateInPublic true

@[expose] public section

open scoped MatrixGroups

namespace HS.AlmostSimple.RankTwo

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem impossible_sixtyFour_small_index :
    ∀ i : Fin 64, (i:ℕ) ∣ 262080 → 2 ∣ (i:ℕ) →
      2 ∣ 262080/(i:ℕ) ∧
        ∀ s ∈ (64:ℕ).divisors, 1 < s →
          ∀ k ∈ (63:ℕ).divisors, k ∣ (s-1) →
            ¬ (s*k ∣ 262080/(i:ℕ) ∧ 262080/(i:ℕ) ≤ (s*k)*65) := by
  decide +kernel

/-- The characteristic-two point-stabilizer bound excludes every proper
index below 64 in the literal projective group over a field of size 64. -/
theorem pslSixtyFour_index_ge {K : Type*} [Field K] [Finite K] [CharP K 2]
    (hK : Nat.card K = 64) (H : Subgroup (PSL(2,K))) (hH : H ≠ ⊤) : 64 ≤ H.index := by
  by_contra! hlt
  have he : 2 ∣ H.index := by
    by_contra hn
    have h := index_ge_projective_line_of_coprime (p:=2) H hH hn
    rw [hK] at h
    omega
  have hG := pslTwo_card_of_card_pow (p:=2) (f:=6) hK
  rw [hK] at hG
  norm_num at hG
  have hd := H.index_dvd_card
  rw [hG] at hd
  obtain ⟨hEven,hNo⟩ := impossible_sixtyFour_small_index ⟨H.index,hlt⟩ hd he
  have hprod := H.card_mul_index
  rw [hG] at hprod
  have hcard : Nat.card H = 262080/H.index := by
    rw [← hprod,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)]
  have hHp : 2 ∣ Nat.card H := hcard.symm ▸ hEven
  obtain ⟨s,k,t,hs,hsd,hkd,hks,ht,heq⟩ := subgroup_order_constraints (p:=2) H hHp
  rw [hK] at hsd hkd ht
  apply hNo s (Nat.mem_divisors.mpr ⟨hsd,by decide⟩) hs
    k (Nat.mem_divisors.mpr ⟨hkd,by decide⟩) hks
  change s*k ∣ 262080/H.index ∧ 262080/H.index ≤ s*k*65
  rw [← hcard,heq]
  exact ⟨⟨t,rfl⟩,Nat.mul_le_mul_left _ ht⟩

private def rowSixtyFour : ProjectivePowerRow :=
  ⟨2,6,64,[(2,6),(3,2),(5,1),(7,1),(13,1)]⟩

private theorem rowSixtyFour_checked : rowSixtyFour.EnvelopeCheck := by decide +kernel

private theorem rowSixtyFour_score : rowSixtyFour.score = 48017/65520 := by decide +kernel

theorem pslSixtyFour_extension
    {K : Type} [Field K] [Finite K] [CharP K 2] (hK : Nat.card K = 64)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,K))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1) : CosetIndexRepetition G := by
  apply rowSixtyFour.extension_of_index_bound rowSixtyFour_checked hK N e hC
  · intro H hH
    let H' := H.map e.toMonoidHom
    have hI : H'.index = H.index := Subgroup.index_map_equiv H e
    have hH' : H' ≠ ⊤ := fun hh => hH (Subgroup.index_eq_one.mp (hI.symm.trans (Subgroup.index_eq_one.mpr hh)))
    exact hI ▸ pslSixtyFour_index_ge hK H' hH'
  · intro _ _
    rfl

#print axioms rowSixtyFour_score
#print axioms pslSixtyFour_index_ge
#print axioms pslSixtyFour_extension

end HS.AlmostSimple.RankTwo
