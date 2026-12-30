module

public import Witness.SymplecticOrder

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

open BinaryMass Finset Real

theorem large_mass {X : Type} [Group X] [Finite X] {d : ℕ}
    (hn : 17 ≤ d) (hd : Nat.card X ∣ bound d)
    (hi : ∀ H : Subgroup X, H≠⊤ → 2^(2*d) ≤ 4*H.index) :
    kernelMass X < 1 := by
  let k := 2*d-2
  have hk : 4*2^k = 2^(2*d) := by
    rw [show (4:ℕ)=2^2 from rfl,←pow_add,show 2+k=2*d by unfold k; omega]
  have hb := kernel_bound (X:=X) (2^k)
    (fun H h => Nat.le_of_mul_le_mul_left (hk.le.trans (hi H h)) (by decide))
  have hpos : 0 < size (2*d) := by
    rw [size_eq]
    exact Nat.mul_pos (by positivity) (part_pos (by decide) _)
  have hsub := Nat.primeFactors_mono (hd.trans (bound_dvd_size d)) hpos.ne'
  have hu := Finset.prod_le_prod_of_subset_of_one_le₀ (f:=factor) hsub
    (fun p hp => zero_le_one.trans (one_le_factor (Nat.mem_primeFactors.mp hp).1.two_le))
    (fun p hp _ => one_le_factor (Nat.mem_primeFactors.mp hp).1.two_le)
  have hh := strict_product (2*d) (by omega)
  have hs : √((2:ℝ)^(2*d-1)) ≤ 2*√(((2^k:ℕ):ℝ)) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity),Nat.cast_pow,Nat.cast_ofNat,
      show 2*d-1=k+1 by unfold k; omega,pow_succ]
    nlinarith [show (0:ℝ) < 2^k by positivity]
  have hprod : (kernelMass X:ℝ)*√(((2^k:ℕ):ℝ))*2 < 2*√(((2^k:ℕ):ℝ)) :=
    ((mul_le_mul_of_nonneg_right (hb.trans hu) (by norm_num : (0:ℝ)≤2)).trans_lt hh).trans_le hs
  have he : (kernelMass X:ℝ)<1 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ √(((2^k:ℕ):ℝ))*2)
    rw [one_mul,←mul_assoc]
    linarith
  exact_mod_cast he

#print axioms large_mass

end
end HS.AlmostSimple.BinarySp
