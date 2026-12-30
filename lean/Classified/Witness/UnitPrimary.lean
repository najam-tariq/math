module

public import Witness.UnitFlag
public import Mathlib.LinearAlgebra.Matrix.CharP

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

abbrev π (K : Type) [Field K] [StarRing K] (n : ℕ) := QuotientGroup.mk' (Subgroup.center (SU K n))


theorem flag_pow (p : ℕ) [Fact p.Prime] [CharP K p] (hn : 3≤n)
    {g : SU K n} (hg : g∈flag v) : g^(p^2)=1 := by
  letI : NeZero n := ⟨by omega⟩
  have hp := (Fact.out : p.Prime).two_le
  have he := pow_eq_zero_of_le (by nlinarith : 3≤p^2) (cube_zero hg)
  rw [sub_pow_char_pow_of_commute p 2 (Commute.one_right _),one_pow,sub_eq_zero] at he
  exact Subtype.ext ((map_pow (SU K n).subtype g (p^2)).trans he)

theorem flag_group (p : ℕ) [Fact p.Prime] [CharP K p] (hn : 3≤n)
    (v : Vec K n) : IsPGroup p (flag v) :=
  fun g => ⟨2,Subtype.ext (by rw [Subgroup.coe_pow]; exact flag_pow p hn g.property)⟩

theorem lift_unique [Fact p.Prime] [Finite K] (h : FieldSize K q) (hn : 3≤n) (hd : p ∣ q)
    {g k : SU K n} (hg : g^(p^2)=1) (hk : k^(p^2)=1)
    (he : π K n g=π K n k) : g=k := by
  let z := g*k⁻¹
  have hz : z∈Subgroup.center (SU K n) := (QuotientGroup.eq_one_iff z).mp (by
    change π K n (g*k⁻¹)=1
    rw [map_mul,map_inv,he,mul_inv_cancel])
  have hc : Commute z k := (Subgroup.mem_center_iff.mp hz k).symm
  have ht : z*k=g := inv_mul_cancel_right g k
  rw [←ht,hc.mul_pow,hk,mul_one] at hg
  let a : Subgroup.center (SU K n) := ⟨z,hz⟩
  have h1 : orderOf a ∣ p^2 := orderOf_dvd_of_pow_eq_one (Subtype.ext hg)
  have h2 : orderOf a ∣ q+1 := by
    have hh := orderOf_dvd_natCard a
    rw [center_card h hn] at hh
    exact hh.trans (Nat.gcd_dvd_left _ _)
  have h3 : Nat.Coprime p (q+1) := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (by
    intro e
    exact (Fact.out : p.Prime).not_dvd_one ((Nat.dvd_add_right hd).mp e))
  have h4 := Nat.dvd_gcd h1 h2
  rw [(h3.pow_left 2).gcd_eq_one] at h4
  have h5 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one h4)
  exact mul_inv_eq_one.mp (congrArg Subtype.val h5)

#print axioms flag_group
#print axioms lift_unique

end
end HS.AlmostSimple.Hermitian
