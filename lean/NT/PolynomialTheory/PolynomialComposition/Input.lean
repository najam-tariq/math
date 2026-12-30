import Mathlib

open Polynomial
open scoped BigOperators

namespace FiskComposition

abbrev MPoly (d : ℕ) := MvPolynomial (Fin d) ℝ

def wt {d : ℕ} (m : Fin d →₀ ℕ) : ℕ := m.sum fun _ e => e

theorem wt_add {d : ℕ} (a b : Fin d →₀ ℕ) : wt (a+b) = wt a + wt b := by
  unfold wt
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

@[simp] theorem wt_single {d : ℕ} (i : Fin d) : wt (Finsupp.single i 1) = 1 := by
  simp [wt]

/-- One-coordinate real substitution, with every other coordinate fixed. -/
noncomputable def specialize {d : ℕ} (p : MPoly d) (i : Fin d)
    (x : Fin d → ℝ) : ℝ[X] :=
  MvPolynomial.eval₂ Polynomial.C (fun j => if j = i then X else C (x j)) p

/-- Fisk's leading-form positivity and one-variable substitution conditions. -/
def InP {d : ℕ} (p : MPoly d) : Prop :=
  (∀ i x, (specialize p i x).Splits) ∧
  (∀ m, wt m = p.totalDegree → 0 < p.coeff m)

noncomputable def affine {d : ℕ} (c : ℝ) (w : Fin d → ℝ) : MPoly d :=
  MvPolynomial.C c + ∑ i, MvPolynomial.C (w i) * MvPolynomial.X i

theorem affine_degree_le {d : ℕ} (c : ℝ) (w : Fin d → ℝ) :
    (affine c w).totalDegree ≤ 1 := by
  unfold affine
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · simp
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

theorem affine_coeff_single {d : ℕ} (c : ℝ) (w : Fin d → ℝ) (i : Fin d) :
    (affine c w).coeff (Finsupp.single i 1) = w i := by
  classical
  have hnz : (0 : Fin d →₀ ℕ) ≠ Finsupp.single i 1 := by simp [eq_comm]
  simp only [affine, MvPolynomial.coeff_add, MvPolynomial.coeff_C,
    hnz, if_false, zero_add, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    have hne : Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 := by
      intro he
      have := congrArg (fun p : Fin d →₀ ℕ => p i) he
      simp [Ne.symm h] at this
    simp [Ne.symm hne]
  · simp

theorem affine_coeff_top {d : ℕ} {c : ℝ} {w : Fin d → ℝ}
    (hw : ∀ i, 0 < w i) {m : Fin d →₀ ℕ} (hm : wt m = 1) :
    0 < (affine c w).coeff m := by
  obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff m).mp hm
  rw [affine_coeff_single]
  exact hw i

/-- A positive top form stays positive when multiplied by an affine polynomial
whose one-degree coefficients are positive. Constant terms can have any sign. -/
theorem mul_affine_coeff_top {d : ℕ} {p : MPoly d} {n : ℕ} {c : ℝ}
    {w : Fin d → ℝ} (hpdeg : p.totalDegree ≤ n)
    (hp : ∀ m, wt m = n → 0 < p.coeff m) (hw : ∀ i, 0 < w i)
    {m : Fin d →₀ ℕ} (hm : wt m = n+1) :
    0 < (p * affine c w).coeff m := by
  classical
  have hqdeg := affine_degree_le c w
  rw [MvPolynomial.coeff_mul]
  have hnonneg : ∀ ab ∈ Finset.antidiagonal m, 0 ≤ p.coeff ab.1 * (affine c w).coeff ab.2 := by
    intro ab hab
    have hh := congrArg wt (Finset.mem_antidiagonal.mp hab)
    rw [wt_add, hm] at hh
    by_cases hl : wt ab.1 > n
    · rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hpdeg hl), zero_mul]
    by_cases hr : wt ab.2 > 1
    · rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hqdeg hr), mul_zero]
    exact mul_nonneg (le_of_lt (hp _ (by omega))) (le_of_lt (affine_coeff_top hw (by omega)))
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp [wt] at hm
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm0
  let u : Fin d →₀ ℕ := Finsupp.single i 1
  have hu : u ≤ m := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  have hsum : (m-u)+u = m := tsub_add_cancel_of_le hu
  have hr : wt (m-u) = n := by
    have hh := congrArg wt hsum
    rw [wt_add, hm] at hh
    have : wt u = 1 := wt_single i
    omega
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnonneg (a := (m-u,u)) ?_)
  · exact mul_pos (hp _ hr) (affine_coeff_top hw (wt_single i))
  · exact Finset.mem_antidiagonal.mpr hsum

theorem affine_splits {d : ℕ} (c : ℝ) (w : Fin d → ℝ) (hw : ∀ j, 0 < w j)
    (i : Fin d) (x : Fin d → ℝ) : (specialize (affine c w) i x).Splits := by
  classical
  let T : Fin d → ℝ[X] := fun j => if j = i then X else C (x j)
  let H := MvPolynomial.eval₂Hom Polynomial.C T
  change (H (affine c w)).Splits
  let a := ∑ j ∈ (Finset.univ : Finset (Fin d)).erase i, w j * x j
  have hsum : ∑ j ∈ (Finset.univ : Finset (Fin d)).erase i, C (w j) * T j = C a := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp [T, Finset.ne_of_mem_erase hj, map_mul]
  have h : H (affine c w) = C (c+a) + C (w i) * X := by
    simp only [affine, map_add, map_sum, map_mul, H, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X']
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hsum]
    simp only [T, if_pos rfl]
    ring
  rw [h]
  have hfactor : C (c+a) + C (w i) * X = C (w i) * (X + C ((c+a) / w i)) := by
    rw [mul_add, ← C_mul, mul_div_cancel₀ _ (ne_of_gt (hw i)), add_comm]
  rw [hfactor]
  exact (Splits.C _).mul (Splits.X_add_C _)

noncomputable def aweights : Fin 4 → ℝ := ![10, 10, 1, 1]
noncomputable def bweights : Fin 4 → ℝ := ![10, 1, 10, 1]
noncomputable def cweights : Fin 4 → ℝ := ![10, 1, 1, 10]

theorem aweights_pos : ∀ i, 0 < aweights i := by intro i; fin_cases i <;> norm_num [aweights]
theorem bweights_pos : ∀ i, 0 < bweights i := by intro i; fin_cases i <;> norm_num [bweights]
theorem cweights_pos : ∀ i, 0 < cweights i := by intro i; fin_cases i <;> norm_num [cweights]

noncomputable def shiftedInput : MPoly 4 :=
  affine (200 - 1429 / 24) aweights * affine (-1429 / 24) bweights *
    affine (-1429 / 24) cweights

theorem shiftedInput_inP : InP shiftedInput := by
  have h1 := affine_degree_le (200 - 1429 / 24) aweights
  have h2 := affine_degree_le (-1429 / 24) bweights
  have h3 := affine_degree_le (-1429 / 24) cweights
  have h12 : (affine (200 - 1429 / 24) aweights * affine (-1429 / 24) bweights).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have h123 : shiftedInput.totalDegree ≤ 3 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have htop : ∀ m, wt m = 3 → 0 < shiftedInput.coeff m := by
    intro m hm
    exact mul_affine_coeff_top h12
      (fun _ h => mul_affine_coeff_top h1 (fun _ g => affine_coeff_top aweights_pos g) bweights_pos h)
      cweights_pos hm
  have hge : 3 ≤ shiftedInput.totalDegree := by
    let m : Fin 4 →₀ ℕ := Finsupp.single 0 3
    have hm : wt m = 3 := by simp [m, wt]
    simpa [wt, m] using MvPolynomial.le_totalDegree
      (MvPolynomial.mem_support_iff.mpr (ne_of_gt (htop m hm)))
  refine ⟨?_, fun m hm => htop m (hm.trans (le_antisymm h123 hge))⟩
  intro i x
  let H := MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = i then X else C (x j))
  change (H shiftedInput).Splits
  rw [shiftedInput, map_mul, map_mul]
  exact ((affine_splits _ _ aweights_pos i x).mul (affine_splits _ _ bweights_pos i x)).mul
      (affine_splits _ _ cweights_pos i x)

#print axioms shiftedInput_inP
#print axioms mul_affine_coeff_top

end FiskComposition
