import NT.MathematicalPhysics.KitaevSquares.Square
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

namespace LocalSquares

noncomputable section

def origin (k : ℕ) : Site := (xOrigin k,0)

theorem origin_dist_bound (k : ℕ) (v : V (width k)) :
    cheb (origin k) (embedded k v) ≤ 3*width k := by
  have h := sq_box v
  rw [cheb_bounds]
  simp only [origin,embedded,translated]
  omega

def lineMass (z : ℤ) : ℝ := 1/(1+(z.natAbs:ℝ))^2

theorem lineMass_pos (z : ℤ) : 0<lineMass z := by unfold lineMass; positivity

theorem lineMass_le_one (z : ℤ) : lineMass z≤1 := by
  unfold lineMass
  rw [div_le_iff₀ (by positivity)]
  have h : 1≤(1+(z.natAbs:ℝ))^2 := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  simpa using h

theorem lineMass_summable : Summable lineMass := by
  have hN := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  apply Summable.of_nat_of_neg
  · simpa [lineMass,add_comm] using hN
  · simpa [lineMass,add_comm] using hN

def latticeMass (j : Site) : ℝ := lineMass j.1*lineMass j.2

theorem latticeMass_summable : Summable latticeMass :=
  lineMass_summable.mul_of_nonneg lineMass_summable
    (fun x=>(lineMass_pos x).le) (fun x=>(lineMass_pos x).le)

def shiftedMass (k : ℕ) (j : Site) : ℝ := latticeMass (j-origin k)

theorem shiftedMass_pos (k : ℕ) (j : Site) : 0<shiftedMass k j :=
  mul_pos (lineMass_pos _) (lineMass_pos _)

theorem shiftedMass_le_one (k : ℕ) (j : Site) : shiftedMass k j≤1 := by
  unfold shiftedMass latticeMass
  exact (mul_le_mul (lineMass_le_one _) (lineMass_le_one _) (lineMass_pos _).le zero_le_one).trans_eq (by norm_num)

def translateIndex (k : ℕ) : Site ≃ Site where
  toFun j := j-origin k
  invFun j := j+origin k
  left_inv j := sub_add_cancel _ _
  right_inv j := add_sub_cancel_right _ _

theorem shiftedMass_summable (k : ℕ) : Summable (shiftedMass k) :=
  (translateIndex k).summable_iff.mpr latticeMass_summable

theorem shiftedMass_sum (k : ℕ) : (∑' j, shiftedMass k j)=∑' j, latticeMass j :=
  (translateIndex k).tsum_eq latticeMass

theorem shiftedMass_formula (k : ℕ) (j : Site) :
    shiftedMass k j=1/((1+((j.1-(origin k).1).natAbs:ℝ))^2*
      (1+((j.2-(origin k).2).natAbs:ℝ))^2) := by
  unfold shiftedMass latticeMass lineMass
  rw [div_mul_div_comm,one_mul]
  rfl

theorem shiftedMass_lower {k : ℕ} {j : Site} {b : ℝ} (hb : 0<b)
    (hj : 1+(cheb j (origin k):ℝ)≤b) : 1/b^4≤shiftedMass k j := by
  rw [shiftedMass_formula]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have h₁ : 1+((j.1-(origin k).1).natAbs:ℝ)≤b := by
    have h : ((j.1-(origin k).1).natAbs:ℝ)≤(cheb j (origin k):ℝ) := by
      exact_mod_cast (le_max_left (j.1-(origin k).1).natAbs (j.2-(origin k).2).natAbs)
    linarith
  have h₂ : 1+((j.2-(origin k).2).natAbs:ℝ)≤b := by
    have h : ((j.2-(origin k).2).natAbs:ℝ)≤(cheb j (origin k):ℝ) := by
      exact_mod_cast (le_max_right (j.1-(origin k).1).natAbs (j.2-(origin k).2).natAbs)
    linarith
  rw [show b^4=b^2*b^2 by ring]
  gcongr

#print axioms shiftedMass_summable
end
end LocalSquares
