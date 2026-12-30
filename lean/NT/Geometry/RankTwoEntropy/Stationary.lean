import Mathlib

open Finset Filter MeasureTheory

namespace GromovEntropy

noncomputable section

abbrev Five := Fin 2 ⊕ Fin 3
abbrev Vector := Five → ℝ

/-- Two unit vectors with zero mutual inner product, in the scaled
metric's orthonormal coordinates. -/
def TwoFrame (u v : Vector) : Prop :=
  (∑ i,u i^2)=1 ∧ (∑ i,v i^2)=1 ∧ (∑ i,u i*v i)=0

def axialWeight (r : ℝ) : ℝ := (Real.sinh r)^2 / Real.cosh r

theorem axialWeight_nonneg (r : ℝ) : 0 ≤ axialWeight r :=
  div_nonneg (sq_nonneg _) (Real.cosh_pos _).le

theorem axialWeight_pos {r : ℝ} (hr : 0<r) : 0 < axialWeight r :=
  div_pos (pow_pos (Real.sinh_pos_iff.mpr hr) _) (Real.cosh_pos _)

def weights (a b r s : ℝ) : Five → ℝ
  | .inl i => a * (if i=0 then axialWeight r else Real.cosh r)
  | .inr i => b * (if i=0 then axialWeight s else Real.cosh s)

def traceWeights (p u v : Vector) : ℝ :=
  ∑ i, p i * (u i^2+v i^2)

theorem positive_two_trace_of_almost_all {p u v : Vector} (h : TwoFrame u v)
    (hp : ∀ i, 0≤p i) (j : Five) (hj : ∀ i ≠ j, 0<p i) :
    0 < traceWeights p u v := by
  have hn (i : Five) : 0 ≤ p i * (u i^2+v i^2) :=
    mul_nonneg (hp i) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hS : 0 ≤ traceWeights p u v := sum_nonneg (fun i _ => hn i)
  by_contra! hle
  have hz : traceWeights p u v = 0 := le_antisymm hle hS
  have hk (i : Five) (hi : i≠j) : u i=0 ∧ v i=0 := by
    have HL := Finset.single_le_sum (fun k (_ : k∈(univ : Finset Five)) => hn k) (mem_univ i)
    change p i * (u i^2+v i^2) ≤ traceWeights p u v at HL
    rw [hz] at HL
    have he : p i * (u i^2+v i^2)=0 := le_antisymm HL (hn i)
    have hc := (mul_eq_zero.mp he).resolve_left (hj i hi).ne'
    have hu : u i=0 := by nlinarith only [hc,sq_nonneg (v i),sq_nonneg (u i)]
    have hv : v i=0 := by nlinarith only [hc,sq_nonneg (v i),sq_nonneg (u i)]
    exact ⟨hu,hv⟩
  obtain ⟨hu,hv,huv⟩ := h
  rw [sum_eq_single j (fun i _ hi => by simp [(hk i hi).1]) (by simp)] at hu
  rw [sum_eq_single j (fun i _ hi => by simp [(hk i hi).2]) (by simp)] at hv
  rw [sum_eq_single j (fun i _ hi => by simp [(hk i hi).1]) (by simp)] at huv
  exact (mul_ne_zero (fun e => by simp [e] at hu) (fun e => by simp [e] at hv)) huv

theorem weights_nonneg {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (r s : ℝ) (i : Five) :
    0 ≤ weights a b r s i := by
  cases i with
  | inl j => unfold weights; apply mul_nonneg ha; split
             · exact axialWeight_nonneg _
             · exact (Real.cosh_pos _).le
  | inr j => unfold weights; apply mul_nonneg hb; split
             · exact axialWeight_nonneg _
             · exact (Real.cosh_pos _).le

theorem trace_positive_off_axes {a b r s : ℝ} {u v : Vector}
    (ha : 0<a) (hb : 0<b) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : TwoFrame u v)
    (hne : r ≠ 0 ∨ s ≠ 0) :
    0 < traceWeights (weights a b r s) u v := by
  rcases hne with h | h
  · apply positive_two_trace_of_almost_all ht (weights_nonneg ha.le hb.le _ _) (.inr 0)
    intro i hi
    cases i with
    | inl j => unfold weights; apply mul_pos ha; split
               · exact axialWeight_pos (lt_of_le_of_ne hr h.symm)
               · exact Real.cosh_pos _
    | inr j => have hj : j≠0 := fun hc => hi (by rw [hc])
               simp [weights,hj,mul_pos hb (Real.cosh_pos _)]
  · apply positive_two_trace_of_almost_all ht (weights_nonneg ha.le hb.le _ _) (.inl 0)
    intro i hi
    cases i with
    | inl j => have hj : j≠0 := fun hc => hi (by rw [hc])
               simp [weights,hj,mul_pos ha (Real.cosh_pos _)]
    | inr j => unfold weights; apply mul_pos hb; split
               · exact axialWeight_pos (lt_of_le_of_ne hs h.symm)
               · exact Real.cosh_pos _

/-- A measured lift to tangent two-frames, with the first variation
identity for the sum of the two axial functions. The constants a,b
also allow for the independent positive metric rescalings. -/
structure StationaryData where
  Sample : Type
  meas : MeasurableSpace Sample
  measure : @Measure Sample meas
  leftRadius : Sample → ℝ
  rightRadius : Sample → ℝ
  first : Sample → Vector
  second : Sample → Vector
  leftFactor : ℝ
  rightFactor : ℝ
  left_pos : 0 < leftFactor
  right_pos : 0 < rightFactor
  normalData : ∀ᵐ x ∂measure, 0≤leftRadius x ∧ 0 ≤ rightRadius x ∧ TwoFrame (first x) (second x)
  integrated : Integrable (fun x =>
    traceWeights (weights leftFactor rightFactor (leftRadius x) (rightRadius x)) (first x) (second x)) measure
  stationary : ∫ x,
    traceWeights (weights leftFactor rightFactor (leftRadius x) (rightRadius x)) (first x) (second x)
      ∂measure = 0

theorem StationaryData.concentrated (D : StationaryData) :
    ∀ᵐ x ∂D.measure, D.leftRadius x=0 ∧ D.rightRadius x=0 := by
  let q := fun x =>
    traceWeights (weights D.leftFactor D.rightFactor (D.leftRadius x) (D.rightRadius x))
      (D.first x) (D.second x)
  have hn : 0 ≤ᵐ[D.measure] q := by
    filter_upwards with x
    exact Finset.sum_nonneg (fun i _ =>
      mul_nonneg (weights_nonneg D.left_pos.le D.right_pos.le _ _ _)
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn D.integrated).1 D.stationary
  filter_upwards [D.normalData,hz] with x ⟨hl,hr,hfr⟩ he
  constructor
  · by_contra h
    exact (ne_of_gt (trace_positive_off_axes D.left_pos D.right_pos hl hr hfr (Or.inl h))) he
  · by_contra h
    exact (ne_of_gt (trace_positive_off_axes D.left_pos D.right_pos hl hr hfr (Or.inr h))) he

def Scale := {j : ℕ // 0<j}

def surfaceLengthScale (j : Scale) : ℝ := (j.val : ℝ)^3
def threeLengthScale (j : Scale) : ℝ := ((j.val : ℝ)^2)⁻¹

theorem product_volume_scale (j : Scale) :
    (surfaceLengthScale j)^2 * (threeLengthScale j)^3 = 1 := by
  have hj : (j.val : ℝ) ≠ 0 := by exact_mod_cast j.property.ne'
  unfold surfaceLengthScale threeLengthScale
  field_simp [hj]

theorem product_area_scale (j : Scale) :
    surfaceLengthScale j * threeLengthScale j = (j.val : ℝ) := by
  have hj : (j.val : ℝ) ≠ 0 := by exact_mod_cast j.property.ne'
  unfold surfaceLengthScale threeLengthScale
  field_simp [hj]

#print axioms StationaryData.concentrated
#print axioms product_volume_scale

end
end GromovEntropy
