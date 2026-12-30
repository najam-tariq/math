module

public import Witness.ProjectivePrimePowerCoverage
public import Witness.ProjectiveRankTwoTorus
public import Witness.ProjectiveRankTwoSylowIndex
public import Witness.PermutationDegreeCheck

set_option backward.privateInPublic true

@[expose] public section

open scoped MatrixGroups BigOperators

namespace HS.AlmostSimple.RankTwo

namespace ProjectivePowerRow

def nonsplitOrder (r : ProjectivePowerRow) : ℕ :=
  (r.fieldOrder+1)/(2:ℕ).gcd (r.fieldOrder-1)

def keepCoprimeIndex (r : ProjectivePowerRow) (i : ℕ) : Bool :=
  decide (r.prime ∣ i ∨ r.fieldOrder + 1 ≤ i)

def ResidualCheck (r : ProjectivePowerRow) : Prop :=
  r.EnvelopeCheck r.keepCoprimeIndex ∧
    (PermutationDegreeCheck r.nonsplitOrder r.indexLower ∨ ¬ r.size ∣ (r.indexLower-1).factorial)

instance (r : ProjectivePowerRow) : Decidable r.ResidualCheck := by
  unfold ResidualCheck
  infer_instance

theorem extension_of_residual_check (r : ProjectivePowerRow) (hr : r.ResidualCheck)
    {K : Type} [Field K] [Finite K] [CharP K r.prime] (hK : Nat.card K = r.fieldOrder)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,K))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1) :
    CosetIndexRepetition G := by
  letI : Fact r.prime.Prime := ⟨hr.1.2.1⟩
  letI := pslTwo_isSimpleGroup_of_card_gt_three (K:=K) (hK.symm ▸ hr.1.1)
  letI := e.isSimpleGroup
  apply r.extension_of_index_bound hr.1 hK N e hC
  · rcases hr.2 with ht | hf
    · obtain ⟨x,ho⟩ := exists_psl_order_nonsplit (p:=r.prime) (f:=r.exponent) hK
      rw [hK] at ho
      have hX : orderOf (e.symm x) = r.nonsplitOrder :=
        (orderOf_injective e.symm.toMonoidHom e.symm.injective x).trans ho
      exact index_ge_of_order_degree_check (e.symm x) hX ht
    · intro H hH
      by_contra! hlt
      have hD := (card_dvd_index_factorial_of_simple H hH).trans
        (Nat.factorial_dvd_factorial (show H.index ≤ r.indexLower-1 by omega))
      have hCard := pslTwo_card_of_card_pow (p:=r.prime) (f:=r.exponent) hK
      rw [hK] at hCard
      rw [(Nat.card_congr e.toEquiv).trans (show Nat.card (PSL(2,K)) = r.size from hCard)] at hD
      exact hf hD
  · intro H hH
    unfold keepCoprimeIndex
    apply decide_eq_true
    by_cases hD : r.prime ∣ H.index
    · exact .inl hD
    · right
      let H' := H.map e.toMonoidHom
      have he : H'.index = H.index := Subgroup.index_map_equiv H e
      have hp : H' ≠ ⊤ := by
        intro h
        exact hH (Subgroup.index_eq_one.mp (he.symm.trans (Subgroup.index_eq_one.mpr h)))
      have hi := index_ge_projective_line_of_coprime (p:=r.prime) H' hp (he.symm ▸ hD)
      rwa [hK,he] at hi

end ProjectivePowerRow

/-- Six more nonprime field orders. The order-eight, order-forty-nine and
order-1331 rows use the element from the quadratic extension. The
remaining rows use factorial divisibility and the characteristic filter. -/
def checkedProjectiveResidualRows : List ProjectivePowerRow := [
  ⟨2,3,9,[(2,3),(3,2),(7,1)]⟩,
  ⟨5,2,13,[(2,3),(3,1),(5,2),(13,1)]⟩,
  ⟨3,3,13,[(2,2),(3,3),(7,1),(13,1)]⟩,
  ⟨7,2,25,[(2,4),(3,1),(5,2),(7,2)]⟩,
  ⟨13,2,26,[(2,3),(3,1),(5,1),(7,1),(13,2),(17,1)]⟩,
  ⟨11,3,48,[(2,2),(3,2),(5,1),(7,1),(11,3),(19,1),(37,1)]⟩
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem projectiveResidualRows_checked :
    ∀ r ∈ checkedProjectiveResidualRows, r.ResidualCheck := by
  decide +kernel

theorem projectiveResidualRows_extension
    (r : ProjectivePowerRow) (hr : r ∈ checkedProjectiveResidualRows)
    {K : Type} [Field K] [Finite K] [CharP K r.prime] (hK : Nat.card K = r.fieldOrder)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,K))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1) : CosetIndexRepetition G :=
  r.extension_of_residual_check (projectiveResidualRows_checked r hr) hK N e hC

/-- Only 64 remains between these two tests and the separate cases 4 and 9. -/
def combinedPrimePowerResidualOrders : Finset ℕ := {4,9,64}

private theorem finite_residual_partition :
    ∀ p : Fin 64, ∀ f : Fin 12,
      Nat.Prime p → 2 ≤ (f:ℕ) → (p:ℕ)^(f:ℕ) ∈ primePowerResidualOrders →
      (∃ r ∈ checkedProjectiveResidualRows, r.prime = (p:ℕ) ∧ r.exponent = (f:ℕ)) ∨
      (p:ℕ)^(f:ℕ) ∈ combinedPrimePowerResidualOrders := by
  decide +kernel

theorem primePowerCombinedScope_below4096 {p f : ℕ} (hp : p.Prime) (hf : 2 ≤ f)
    (h : p^f < 4096) :
    (∃ r ∈ checkedProjectivePowerRows ++ checkedProjectiveResidualRows,
      r.prime = p ∧ r.exponent = f) ∨ p^f ∈ combinedPrimePowerResidualOrders := by
  rcases primePowerScope_below4096 hp hf h with ⟨r,hr,he⟩ | hleft
  · exact .inl ⟨r,List.mem_append_left _ hr,he⟩
  have hp64 : p < 64 := by
    by_contra! hlarge
    have hleft := Nat.pow_le_pow_left hlarge 2
    have hright := Nat.pow_le_pow_right hp.pos hf
    norm_num at hleft
    omega
  have hf12 : f < 12 := by
    by_contra! hlarge
    have hleft := Nat.pow_le_pow_right (by decide : 0 < 2) hlarge
    have hright := Nat.pow_le_pow_left hp.two_le f
    norm_num at hleft
    omega
  rcases finite_residual_partition ⟨p,hp64⟩ ⟨f,hf12⟩ hp hf hleft with ⟨r,hr,he⟩ | hrest
  · exact .inl ⟨r,List.mem_append_right _ hr,he⟩
  · exact .inr hrest

#print axioms projectiveResidualRows_checked
#print axioms projectiveResidualRows_extension
#print axioms primePowerCombinedScope_below4096

end HS.AlmostSimple.RankTwo
