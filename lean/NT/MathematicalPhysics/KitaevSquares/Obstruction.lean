import NT.MathematicalPhysics.KitaevSquares.Tails
import NT.MathematicalPhysics.KitaevSquares.Hamiltonian

namespace LocalSquares

open Finset

noncomputable section

theorem signedTest_hasSum {m : ℕ} {ι : Type*} {f : ι→Spin m→ℝ} {g : Spin m→ℝ}
    (h : ∀ s, HasSum (fun i=>f i s) (g s)) :
    HasSum (fun i=>signedTest (f i)) (signedTest g) := by
  have ho (s : Spin m) : HasSum (fun i=>orientMean (f i) s) (orientMean g s) :=
    ((h s).add (h (flip s true))).div_const 2
  have ht (s : Sector m) : HasSum (fun i=>sectorTest (f i) s) (sectorTest g s) :=
    (((ho (oneSpin (cut₀ s))).add (ho (oneSpin (cut₁ s)))).add
      (ho (oneSpin (cut₂ s)))).sub (ho (three s))
  have hs (T : Finset (Sector m)) :
      HasSum (fun i=>∑ t∈T, sectorTest (f i) t) (∑ t∈T, sectorTest g t) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert t T ht' ih => simpa only [sum_insert ht'] using (ht t).add ih
  exact (hs univ).div_const _

/-- The full infinite-lattice tail estimate already rules out every
nonnegative diagonal energy profile induced by a putative square. -/
theorem no_profile_exact (A : Profile) :
    ¬ ∀ k (s : Spin (width k)), HasSum (fun j=>A.samplePower k j s) (energy (sample k s)) := by
  intro h
  let L : ℝ := ∑' j, latticeMass j
  have hL : 0≤L := tsum_nonneg (fun j=>mul_nonneg (lineMass_pos _).le (lineMass_pos _).le)
  obtain ⟨k,hk⟩ := exists_nat_gt (2*A.tailConstant*L)
  have hrad : (k:ℝ)≤(Profile.radius k:ℝ) := by
    exact_mod_cast (show k≤Profile.radius k by unfold Profile.radius; omega)
  have hr := Profile.radius_one k
  have hrp : 0<(Profile.radius k:ℝ)^2 := by positivity
  have hsq : (Profile.radius k:ℝ)≤(Profile.radius k:ℝ)^2 := by
    nlinarith [mul_nonneg (show 0≤(Profile.radius k:ℝ) by positivity) (sub_nonneg.mpr hr)]
  have hlt : A.tailConstant*L/(Profile.radius k:ℝ)^2 < 1/2 := by
    rw [div_lt_iff₀ hrp]
    linarith only [hk,hrad,hsq]
  have hg := signedTest_hasSum (h k)
  have hLow : Summable (fun j=> -(A.tailConstant/(Profile.radius k:ℝ)^2) * shiftedMass k j) :=
    (shiftedMass_summable k).mul_left _
  have hm := hLow.tsum_le_tsum (fun j=>by
    rw [neg_mul]
    exact A.uniform_lower k j) hg.summable
  rw [tsum_mul_left,shiftedMass_sum,hg.tsum_eq,energy_signed_sample] at hm
  change -(A.tailConstant/(Profile.radius k:ℝ)^2)*L ≤ -(1/2) at hm
  have he : -(A.tailConstant/(Profile.radius k:ℝ)^2)*L =
      -(A.tailConstant*L/(Profile.radius k:ℝ)^2) := by ring
  rw [he] at hm
  linarith

#print axioms no_profile_exact

end
end LocalSquares
