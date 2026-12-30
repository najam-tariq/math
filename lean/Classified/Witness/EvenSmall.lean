module

public import Witness.EvenFixedPoints
public import Witness.PolarRow

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section


open BinaryGeometry Finset
variable {X : Type} [Group X] [Finite X]

theorem excluded_mass (fs : List (ℕ × ℕ)) (D : Finset ℕ) (f : ℕ)
    (hp : ∀ pe∈fs, pe.1.Prime) (hs : Nat.card X = factorValue fs)
    (hd : ∀ i∈D, i ∣ factorValue fs)
    (hi : ∀ H : Subgroup X, H≠⊤ → H.index ∉ D)
    (hc : ((fastSigma fs - (D.image (fun i => factorValue fs/i)).sum id : ℕ) : ℚ) /
      factorValue fs * quotientMassBound (2*f) < 1) :
    kernelMass X * quotientMassBound (2*f) < 1 := by
  let s := factorValue fs
  let E := D.image (fun i => s/i)
  have hn : s≠0 := (factorValue_pos hp).ne'
  have he : E ⊆ s.divisors := by
    intro a ha
    obtain ⟨i,h,rfl⟩ := mem_image.mp ha
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hd i h),hn⟩
  have hb := factorDivisors_sum_le fs
  rw [factorDivisors_correct hp,sigma_eq hp] at hb
  have hu : (s.divisors \ E).sum id ≤ fastSigma fs - E.sum id :=
    Nat.le_sub_of_add_le ((sum_sdiff he).trans_le hb)
  have hm := kernelMass_le_order_sum (X:=X) (s.divisors \ E) (by
    intro H hH
    refine mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨H.card_subgroup_dvd_card.trans (dvd_of_eq hs),hn⟩,?_⟩
    intro ha
    obtain ⟨i,h,heq⟩ := mem_image.mp ha
    have h' : s/i=s/H.index := heq.trans (by unfold s; rw [←hs,order_of_index])
    have h'' := congrArg (fun n => s/n) h'
    dsimp [s] at h''
    rw [Nat.div_div_self (hd i h) hn,Nat.div_div_self (H.index_dvd_card.trans (dvd_of_eq hs)) hn] at h''
    exact hi H hH (h'' ▸ h))
  rw [hs,←Nat.cast_sum] at hm
  exact (mul_le_mul_of_nonneg_right (hm.trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hu) (Nat.cast_nonneg _))) (quotientMass_nonneg _)).trans_lt hc

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem small_four [IsSimpleGroup X] (hs : Nat.card X=979200)
    (hi : ∀ H : Subgroup X, H≠⊤ → 24 ≤ H.index) :
    kernelMass X * quotientMassBound (2*2) < 1 := by
  apply excluded_mass [(2,8),(3,2),(5,2),(17,1)]
    (insert 30 ((range 25).filter (fun i => i ∣ 979200))) 2 (by decide +kernel) hs
  · decide +kernel
  · intro H hH h
    rcases mem_insert.mp h with e|e
    · exact not_thirty hs H hH e
    have := mem_range.mp (mem_filter.mp e).1
    exact not_twentyfour hs H hH (by have := hi H hH; omega)
  · decide +kernel

theorem small_eight (hs : Nat.card X=1056706560)
    (hi : ∀ H : Subgroup X, H≠⊤ → 88 ≤ H.index) :
    kernelMass X * quotientMassBound (2*3) < 1 := by
  apply excluded_mass [(2,12),(3,4),(5,1),(7,2),(13,1)]
    ((range 88).filter (fun i => i ∣ 1056706560)) 3 (by decide +kernel) hs
  · decide +kernel
  · exact fun H hH h => (hi H hH).not_gt (mem_range.mp (mem_filter.mp h).1)
  · decide +kernel

#print axioms small_four
#print axioms small_eight

end
end HS.AlmostSimple.Polar
