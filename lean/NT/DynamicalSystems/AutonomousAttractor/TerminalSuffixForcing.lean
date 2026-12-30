import NT.DynamicalSystems.AutonomousAttractor.FiniteExcursionProduct
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Intervals

namespace AutonomousStrange.SeparatedExcursions

open scoped BigOperators
noncomputable section

def stepMultiplier (b : ℝ) (good : ℕ→Prop) (i : ℕ) : ℝ := by
  classical
  exact if good i then b⁻¹ else b^4

private theorem stepMultiplier_nonneg (b : ℝ) (hb : 0≤b) (good : ℕ→Prop) (i : ℕ) :
    0 ≤ stepMultiplier b good i := by
  unfold stepMultiplier
  split <;> positivity

private theorem suffix_multiplier_bound (b : ℝ) (hb : 1≤b) (good : ℕ→Prop)
    (t j : ℕ) (hj : j≤t) (hbudget : 10*badSteps (t-j) (fun i => good (j+i))≤t-j) :
    (∏ i ∈ Finset.Ico j t, stepMultiplier b good i) ≤ (b⁻¹)^((t-j)/2) := by
  let P (k : ℕ) := ∏ i ∈ Finset.range k, stepMultiplier b good (j+i)
  have hstep (i : ℕ) : P (i+1)=stepMultiplier b good (j+i)*P i := by
    change (∏ k ∈ Finset.range (i+1), stepMultiplier b good (j+k))=
      stepMultiplier b good (j+i)*(∏ k ∈ Finset.range i, stepMultiplier b good (j+k))
    rw [Finset.prod_range_succ,mul_comm]
  have hp := excursion_product_half_power b hb (t-j) (fun i => good (j+i)) P
    (by simp [P]) hbudget
    (fun i _ hg => by rw [hstep]; simp only [stepMultiplier,if_pos hg,le_refl])
    (fun i _ => by
      rw [hstep]
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun i _ => stepMultiplier_nonneg b (by linarith) good (j+i)))
      unfold stepMultiplier
      split
      · have h₁ : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
        have h₄ : 1 ≤ b^4 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hb 4
        exact h₁.trans h₄
      · exact le_rfl)
  rw [Finset.prod_Ico_eq_prod_range]
  simpa [P] using hp

private theorem affine_sum_weights (t : ℕ) (A d kick : ℕ→ℝ)
    (hA : ∀ i, 0≤A i) (hd₀ : d 0=0)
    (hstep : ∀ i<t, d (i+1)≤A i*d i+kick i) :
    d t ≤ ∑ j ∈ Finset.range t, kick j*(∏ i ∈ Finset.Ico (j+1) t, A i) := by
  let P (j : ℕ) := ∏ i ∈ Finset.Ico j t, A i
  let F (j : ℕ) := kick j*P (j+1)
  have hP (j : ℕ) : 0 ≤ P j := Finset.prod_nonneg (fun i _ => hA i)
  have hprod (j : ℕ) (hj : j<t) : P j=A j*P (j+1) :=
    Finset.prod_eq_prod_Ico_succ_bot hj A
  have hN : ∀ j≤t, P j*d j ≤ ∑ i ∈ Finset.range j, F i := by
    intro j
    induction j with
    | zero => intro _; simp [hd₀]
    | succ j ih =>
      intro h
      have hj : j < t := h
      have hs := mul_le_mul_of_nonneg_left (hstep j hj) (hP (j+1))
      calc
        _ ≤ P (j+1)*(A j*d j+kick j) := hs
        _ = P j*d j+F j := by rw [hprod j hj]; dsimp [F]; ring
        _ ≤ (∑ i ∈ Finset.range j,F i)+F j := add_le_add (ih hj.le) (le_refl _)
        _ = _ := (Finset.sum_range_succ F j).symm
  simpa [P,F] using hN t le_rfl

private theorem half_power_sum_le_three (q : ℝ) (hq : 0≤q) (hq₁ : q≤1/3) (n : ℕ) :
    (∑ j ∈ Finset.range n, q^(j/2)) ≤ 3 := by
  have hEven (m : ℕ) :
      (∑ j ∈ Finset.range (2*m), q^(j/2))=2*(∑ j ∈ Finset.range m, q^j) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2*(m+1)=2*m+1+1 by omega,
        Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,
        show (2*m+1)/2=m by omega,show (2*m)/2=m by omega]
      ring
  let S := ∑ j ∈ Finset.range n, q^j
  have hS : 0≤S := Finset.sum_nonneg (fun _ _ => by positivity)
  have hm := geom_sum_mul_neg q n
  change S*(1-q)=1-q^n at hm
  have h' := mul_le_mul_of_nonneg_left (show (2/3:ℝ)≤1-q by linarith) hS
  have hnq : 0≤q^n := pow_nonneg hq _
  have hbound : 2*S≤3 := by linarith only [h',hm,hnq]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : n≤2*n))
    (fun i _ _ => pow_nonneg hq (i/2))).trans ((hEven n).le.trans hbound)

/-- If every suffix meets the contraction budget, the cumulative
forcing is at most 3K. For inverse dynamics the forcing is multiplied
by the same factor as the preceding velocity, so its term uses the
suffix including the forcing step itself. -/
theorem terminal_suffix_forced_velocity (b K : ℝ) (hb : 4 ≤ b) (hK : 0 ≤ K)
    (good : ℕ→Prop) (d : ℕ→ℝ) (t : ℕ) (inverse : Bool) (hd₀ : d 0=0)
    (hbudget : ∀ k≤t, 10*badSteps k (fun i => good (t-k+i)) ≤ k)
    (hStep : ∀ i<t,
      let A := stepMultiplier b good i
      d (i+1) ≤ if inverse then A*(d i+K) else A*d i+K) :
    d t≤3*K := by
  classical
  let A := stepMultiplier b good
  let kick (i : ℕ) := if inverse then A i*K else K
  let P (i : ℕ) := ∏ j ∈ Finset.Ico i t,A j
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 ≤ b := by linarith
  have hA (i : ℕ) : 0≤A i := stepMultiplier_nonneg b hb₀.le good i
  have hrec (i : ℕ) (hi : i<t) : d (i+1)≤A i*d i+kick i := by
    have hs := hStep i hi
    change d (i+1) ≤ if inverse then A i*(d i+K) else A i*d i+K at hs
    cases inverse
    · exact hs
    · simpa only [if_true,kick,mul_add] using hs
  have hP (i : ℕ) (hi : i≤t) : P i≤(b⁻¹)^((t-i)/2) := by
    have hh := hbudget (t-i) (by omega : t-i≤t)
    rw [show t-(t-i)=i by omega] at hh
    exact suffix_multiplier_bound b hb₁ good t i hi hh
  have hq : b⁻¹≤1 := inv_le_one_of_one_le₀ hb₁
  have hsum := affine_sum_weights t A d kick hA hd₀ hrec
  have hterms (i : ℕ) (hi : i<t) : kick i*P (i+1)≤K*(b⁻¹)^((t-1-i)/2) := by
    cases inverse
    · change K*P (i+1)≤_
      have hh := hP (i+1) (by omega)
      rw [show t-(i+1)=t-1-i by omega] at hh
      exact mul_le_mul_of_nonneg_left hh hK
    · change (A i*K)*P (i+1)≤_
      have he : P i=A i*P (i+1) := Finset.prod_eq_prod_Ico_succ_bot hi A
      rw [show (A i*K)*P (i+1)=K*(A i*P (i+1)) by ring,← he]
      apply mul_le_mul_of_nonneg_left _ hK
      exact (hP i hi.le).trans (pow_le_pow_of_le_one (by positivity) hq (by omega))
  have hgeom : (∑ j ∈ Finset.range t, (b⁻¹)^(j/2))≤3 :=
    half_power_sum_le_three b⁻¹ (by positivity) (by
      rw [← one_div]
      exact (div_le_iff₀ hb₀).mpr (by linarith)) t
  calc
    _ ≤ ∑ j ∈ Finset.range t, kick j*P (j+1) := hsum
    _ ≤ ∑ j ∈ Finset.range t, K*(b⁻¹)^((t-1-j)/2) :=
      Finset.sum_le_sum (fun j hj => hterms j (Finset.mem_range.mp hj))
    _ = K*(∑ j ∈ Finset.range t, (b⁻¹)^(j/2)) := by
      rw [← Finset.mul_sum,Finset.sum_range_reflect (fun j => (b⁻¹)^(j/2))]
    _ ≤ K*3 := mul_le_mul_of_nonneg_left hgeom hK
    _ = _ := mul_comm _ _

#print axioms terminal_suffix_forced_velocity

end
end AutonomousStrange.SeparatedExcursions
