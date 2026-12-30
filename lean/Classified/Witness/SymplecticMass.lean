module

public import Witness.SymplecticOrder

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

open BinaryMass BinaryGeometry Finset

theorem mass_of_multiple {X : Type} [Group X] [Finite X] {s m : ℕ}
    (hs : 0 < s) (hd : Nat.card X ∣ s)
    (hi : ∀ H : Subgroup X, H≠⊤ → m ≤ H.index) :
    kernelMass X * (s:ℚ) ≤ ((s.divisors.filter (fun a => a*m ≤ s)).sum id : ℕ) := by
  classical
  let f (d : ℕ) := s/d
  have hv (i) (h : i∈properIndices X) : i ∣ s ∧ m ≤ i := by
    obtain ⟨hl,H,rfl⟩ := (mem_properIndices X i).mp h
    exact ⟨H.index_dvd_card.trans hd,hi H (fun he => hl.ne' (Subgroup.index_eq_one.mpr he))⟩
  have him : (properIndices X).image f ⊆ s.divisors.filter (fun a => a*m ≤ s) := by
    intro a ha
    obtain ⟨i,h,rfl⟩ := mem_image.mp ha
    obtain ⟨hd,hl⟩ := hv i h
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,hs.ne'⟩,
      (Nat.mul_le_mul_left _ hl).trans_eq (Nat.div_mul_cancel hd)⟩
  have hin : Set.InjOn f (↑(properIndices X) : Set ℕ) := by
    intro i hi j hj he
    have h := congrArg (fun z => s/z) he
    change s/(s/i)=s/(s/j) at h
    rwa [Nat.div_div_self (hv i hi).1 hs.ne',Nat.div_div_self (hv j hj).1 hs.ne'] at h
  have he : kernelMass X*(s:ℚ) = (((properIndices X).image f).sum id : ℕ) := by
    rw [kernelMass,sum_mul,sum_image hin,Nat.cast_sum]
    apply sum_congr rfl
    intro i h
    obtain ⟨hi,_⟩ := hv i h
    have hp := Nat.pos_of_dvd_of_pos hi hs
    rw [div_mul_eq_mul_div,one_mul,div_eq_iff (by positivity)]
    exact_mod_cast (Nat.div_mul_cancel hi).symm
  rw [he]
  exact_mod_cast Finset.sum_le_sum_of_subset (f:=id) him

def Pass (d k : ℕ) (fs : List (ℕ × ℕ)) : Prop :=
  fs.all (fun pe => fastPrime pe.1)=true ∧
    factorValue fs=bound d ∧ 4*2^k ≤ 2^(2*d) ∧
    fastSigma fs < bound d + prefixSum (bound d) k 0

instance (d k : ℕ) (fs : List (ℕ × ℕ)) : Decidable (Pass d k fs) := by
  unfold Pass
  infer_instance

theorem short {X : Type} [Group X] [Finite X] {d k : ℕ} {fs : List (ℕ × ℕ)}
    (h : Pass d k fs) (hd : Nat.card X ∣ bound d)
    (hi : ∀ H : Subgroup X, H≠⊤ → 2^(2*d) ≤ 4*H.index) :
    kernelMass X < 1 := by
  obtain ⟨hp,he,hk,ht⟩ := h
  have hprime : ∀ pe∈fs, pe.1.Prime := fun pe h => fastPrime_sound _ (List.all_eq_true.mp hp pe h)
  have hu := factorDivisors_sum_le fs
  rw [factorDivisors_correct hprime,he,sigma_eq hprime] at hu
  have hs := bound_pos d
  have hb := complement_le _ _ k hs (le_refl _)
  have hm := mass_of_multiple (X:=X) (m:=2^k) hs hd
    (fun H hH => Nat.le_of_mul_le_mul_left (hk.trans (hi H hH)) (by decide))
  apply lt_of_mul_lt_mul_right _ (by exact_mod_cast hs.le : (0:ℚ)≤bound d)
  rw [one_mul]
  exact hm.trans_lt (by exact_mod_cast (show ((bound d).divisors.filter
    (fun a => a*2^k ≤ bound d)).sum id < bound d by omega))

#print axioms mass_of_multiple
#print axioms short

end
end HS.AlmostSimple.BinarySp
