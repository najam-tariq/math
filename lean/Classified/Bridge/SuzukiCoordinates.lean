module

public import Bridge.Residual
public import CFSG.LieType.SuzukiSubgroups.Main
public import CFSG.LieType.Ree.SuzukiCoord

public section
namespace HS.Classified.Suzuki
open CFSG.Blueprint CFSG.Open CFSG.LieType.Ree CFSG.LieType.SuzukiSubgroups
open HS.AlmostSimple HS.AlmostSimple.Weighted
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {a : ℕ} {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2 ^ (2*a+1))
include hK

theorem square_parameter : Function.Injective (fun u : K => u ^ 2^(a+1) * u) := by
  let d := 2 ^ (a+1)
  have h (x : K) : (x^d*x)^d = x^d*x*x := by
    rw [mul_pow, (suzuki_frob_data a hK).2.2 x]; ring
  intro x y hxy
  change x^d*x = y^d*y at hxy
  by_cases hx : x=0
  · subst x
    simp only [mul_zero] at hxy
    rcases mul_eq_zero.mp hxy.symm with h0|h0
    · exact (eq_zero_of_pow_eq_zero h0).symm
    · exact h0.symm
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero d hx) hx)
  rw [← h x,hxy,h y]

theorem same_square {x y : suzukiGroup a K} (hx : x ∈ suzukiU a K)
    (hy : y ∈ suzukiU a K) (he : x^2 = y^2) : x*y⁻¹ ∈ suzukiZ0 a K := by
  obtain ⟨u,v,rfl⟩ := (mem_suzukiU_iff hK).mp hx
  obtain ⟨s,t,rfl⟩ := (mem_suzukiU_iff hK).mp hy
  have h2 (z : K) : z+z=0 := by rw [←two_mul,(suzuki_frob_data a hK).1,zero_mul]
  rw [sq,sq,suzukiSElt_mul hK,suzukiSElt_mul hK,suzukiSElt_inj,h2 v,h2 t] at he
  obtain rfl := square_parameter hK (add_left_cancel he.2)
  rw [suzukiSElt_inv hK,suzukiSElt_mul hK,h2,mem_suzukiZ0_iff hK]
  exact ⟨_,rfl⟩

#print axioms same_square

theorem meet_bound (H : Subgroup (suzukiGroup a K)) :
    Nat.card (H ⊓ suzukiU a K : Subgroup (suzukiGroup a K)) ≤
      Nat.card (H ⊓ suzukiZ0 a K : Subgroup (suzukiGroup a K)) ^ 2 := by
  let U := H ⊓ suzukiU a K
  let Z := H ⊓ suzukiZ0 a K
  let sqr : U → Z := fun x =>
    ⟨x.val^2,H.pow_mem x.property.1 2,sq_mem_suzukiZ0 hK x.property.2⟩
  have sec (y : Z) : ∃ x : U, y ∈ Set.range sqr → sqr x = y := by
    by_cases hy : y ∈ Set.range sqr
    · obtain ⟨z,hz⟩ := hy
      exact ⟨z,fun _ => hz⟩
    · exact ⟨1, fun ht => (hy ht).elim⟩
  choose r hr using sec
  let f : U → Z × Z := fun x =>
    (sqr x,⟨x.val * (r (sqr x)).val⁻¹,
      H.mul_mem x.property.1 (H.inv_mem (r (sqr x)).property.1),
      same_square hK x.property.2 (r (sqr x)).property.2
        (congrArg Subtype.val (hr (sqr x) ⟨x,rfl⟩).symm)⟩)
  have hi : Function.Injective f := by
    intro x y he
    have he₁ : sqr x = sqr y := congrArg Prod.fst he
    have he₂ : x.val * (r (sqr x)).val⁻¹ = y.val * (r (sqr y)).val⁻¹ :=
      congrArg (fun t => t.2.val) he
    rw [he₁] at he₂
    exact Subtype.ext (mul_right_cancel he₂)
  have hb := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod] at hb
  rw [sq]
  exact hb

theorem elementary_center (H : Subgroup (suzukiGroup a K)) (hz : H ≤ suzukiZ0 a K) :
    IsElemAbelian 2 H := by
  have hcomm := (suzuki_unipotent_structure hK).2.2.2.2.1
  refine ⟨⟨⟨fun x y => Subtype.ext (hcomm _ (hz x.property) _ (hz y.property))⟩⟩,?_⟩
  intro x hx
  obtain ⟨v,rfl⟩ := (mem_suzukiZ0_iff hK).mp (hz hx)
  rw [sq,suzukiSElt_mul hK,← suzukiSElt_zero_zero hK,suzukiSElt_inj]
  simp [←two_mul,(suzuki_frob_data a hK).1]

#print axioms meet_bound
#print axioms elementary_center



theorem four_or_bound (H : Subgroup (suzukiGroup a K)) :
    (∃ E : Subgroup (suzukiGroup a K), E ≤ H ∧ IsElemAbelian 2 E ∧ Nat.card E = 4) ∨
      (2^(2*a+1))^2 ≤ H.index * 4 := by
  let Z := H ⊓ suzukiZ0 a K
  have ht : IsPGroup 2 Z := by
    intro z
    exact ⟨1,Subtype.ext ((elementary_center hK Z inf_le_right).2 _ z.property)⟩
  obtain ⟨n,hn⟩ := ht.exists_card_eq
  by_cases h2 : 2 ≤ n
  · obtain ⟨E,he,hE⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_two Z
      (show 2^2 ∣ Nat.card Z by rw [hn]; exact pow_dvd_pow 2 h2)
    exact .inl ⟨E,hE.trans inf_le_left,elementary_center hK E (hE.trans inf_le_right),he⟩
  right
  have hcard : Nat.card Z ≤ 2 := by rw [hn]; exact Nat.pow_le_pow_right (by decide) (by omega : n ≤ 1)
  have hi : H.relIndex (suzukiU a K) ≤ H.index := by
    rw [←H.relIndex_top_right]
    exact Subgroup.relIndex_le_of_le_right le_top
      (by rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite)
  rw [← (suzuki_unipotent_structure hK).2.1,← H.relIndex_mul_card (suzukiU a K)]
  exact Nat.mul_le_mul hi ((meet_bound hK H).trans (Nat.pow_le_pow_left hcard _))
#print axioms four_or_bound


end HS.Classified.Suzuki
