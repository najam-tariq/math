import Mathlib

namespace FeigenbaumTangency

open Set Filter
open scoped Topology

def oddMonomial (j : ℕ) (x : ℝ) : ℝ := x^(2*j+1)
noncomputable def pushedField (F ψ : ℝ→ℝ) (j : ℕ) (y : ℝ) : ℝ :=
  deriv F (ψ y)*oddMonomial j (ψ y)

/-- The explicit odd monomial yields a positive multiplicative
direction if the right branch has the stated inverse and slope
bounds. No assertion of transversality is used. -/
theorem exists_positive_monomial_direction
    (F ψ : ℝ→ℝ) {a q m : ℝ} (ha : 0 < a) (hq : a < q) (hm : 0 < m)
    (hψ : ∀ y∈Icc (-a) 1, 0 ≤ ψ y)
    (hneg : ∀ y∈Icc (-a) 1, deriv F (ψ y) ≤ 0)
    (hleft : ∀ y∈Icc (-a) (0:ℝ), q ≤ ψ y ∧ deriv F (ψ y)≤ -m) :
    ∃ j : ℕ, ∀ y∈Icc (-a) 1, 0 < oddMonomial j y-pushedField F ψ j y := by
  have hq0 := ha.trans hq
  have hratio : 1 < q/a := (lt_div_iff₀ ha).mpr (by simpa only [one_mul] using hq)
  have htend : Tendsto (fun k : ℕ => (q/a)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hratio
  obtain ⟨j,hj⟩ := (htend.eventually (eventually_gt_atTop (1/m))).exists
  let e := 2*j+1
  have he : 1/m < (q/a)^e := hj.trans_le (pow_right_mono₀ hratio.le (by dsimp [e]; omega))
  have hpow : a^e < m*q^e := by
    have haa := pow_pos ha e
    have h := mul_lt_mul_of_pos_right he haa
    rw [div_pow,div_mul_cancel₀ _ haa.ne'] at h
    have hh := mul_lt_mul_of_pos_left h hm
    rwa [← mul_assoc,mul_one_div_cancel hm.ne',one_mul] at hh
  refine ⟨j,?_⟩
  intro y hy
  change 0 < y^e-deriv F (ψ y)*(ψ y)^e
  by_cases hy0 : 0 < y
  · exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg (hneg y hy)
      (pow_nonneg (hψ y hy) _)).trans_lt (pow_pos hy0 _))
  · have hYn : y ≤ 0 := le_of_not_gt hy0
    have hY : |y|≤a := by rw [abs_of_nonpos hYn]; linarith only [hy.1]
    have hYodd : y^e= -(|y|^e) := by
      have hodd : Odd e := ⟨j,rfl⟩
      conv_lhs => rw [show y= -|y| by rw [abs_of_nonpos hYn,neg_neg]]
      exact hodd.neg_pow _
    have hYpow : -(a^e) ≤ y^e := by
      rw [hYodd,neg_le_neg_iff]
      exact pow_le_pow_left₀ (abs_nonneg _) hY _
    obtain ⟨hψq,hψd⟩ := hleft y ⟨hy.1,hYn⟩
    have hpush : deriv F (ψ y)*(ψ y)^e≤ -(m*q^e) := by
      calc
        _ ≤ (-m)*(ψ y)^e :=
          mul_le_mul_of_nonneg_right hψd (pow_nonneg (hq0.le.trans hψq) _)
        _ ≤ _ := by
          rw [neg_mul,neg_le_neg_iff]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hψq _) hm.le
    exact sub_pos.mpr (hpush.trans_lt ((neg_lt_neg hpow).trans_le hYpow))

/-- Exact second-order coefficient algebra for the three scalar-flow
jets in the archive. The statement checks their composition rule at
the coefficient level; existence and regularity of the flows are
separate analytic inputs. -/
theorem commutator_jet_coefficient (v b dv db : ℝ) :
    db*b/2+(dv-db)*b+(dv-db)*(v-b)/2-dv*v+dv*v/2=(dv*b-db*v)/2 := by
  ring

#print axioms exists_positive_monomial_direction
#print axioms commutator_jet_coefficient

end FeigenbaumTangency
