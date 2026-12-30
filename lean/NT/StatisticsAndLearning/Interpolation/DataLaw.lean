import NT.StatisticsAndLearning.Interpolation.MarkMeasure

namespace EMC

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

def fixedInput : Measure ℝ :=
  (1/2 : ℝ≥0∞) • ((volume.restrict (Ioo (-2) (-1))) + volume.restrict (Ioo 1 2))

def chartInput (k : ℕ) : Measure ℝ :=
  (1/(width k:ℝ≥0∞)) • ∑ c : Cell k, markLaw.map (position c)

theorem chart_map (k : ℕ) [NeZero k] (c : Cell k) :
    markLaw.map (position c) =
      (k:ℝ≥0∞) • volume.restrict (Ioo (leftEndpoint c) (leftEndpoint c+1/(k:ℝ))) := by
  let a := leftEndpoint c
  let d : ℝ := (k:ℝ)⁻¹
  have hk : 0<(k:ℝ) := k_real_pos k
  have hd : 0<d := inv_pos.mpr hk
  let f := (Homeomorph.mulLeft₀ d hd.ne').trans (Homeomorph.addLeft a)
  have hf (x : ℝ) : f x=a+d*x := rfl
  have he : position c = f ∘ (Subtype.val : Mark→ℝ) := by
    funext x
    change a+(x:ℝ)/(k:ℝ)=f (x:ℝ)
    rw [hf,div_eq_mul_inv]
    ring
  rw [he,←Measure.map_map f.measurable measurable_subtype_coe,markLaw_map]
  let J := Ioo a (a+1/(k:ℝ))
  have hp : f ⁻¹' J=Ioo (0:ℝ) 1 := by
    ext r
    change (a<f r ∧ f r<a+1/(k:ℝ)) ↔ (0<r ∧ r<1)
    rw [hf,one_div]
    change (a<a+d*r ∧ a+d*r<a+d) ↔ (0<r ∧ r<1)
    constructor <;> rintro ⟨h1,h2⟩
    · exact ⟨pos_of_mul_pos_right (by linarith) hd.le,
        (mul_lt_mul_iff_right₀ hd).1 (by linarith)⟩
    · have h3 := mul_pos hd h1
      have h4 := mul_lt_mul_of_pos_left h2 hd
      constructor <;> linarith
  rw [←hp,←f.measurableEmbedding.restrict_map]
  have hmap : (volume : Measure ℝ).map f=(k:ℝ≥0∞) • volume := by
    have hE : (f : ℝ→ℝ)=(a+·)∘(d*·) := funext hf
    rw [hE,←Measure.map_map (by fun_prop) (by fun_prop),Real.map_volume_mul_left hd.ne',
      Measure.map_smul,(measurePreserving_add_left (volume : Measure ℝ) a).map_eq]
    have hS : ENNReal.ofReal |d⁻¹| = (k:ℝ≥0∞) := by
      dsimp [d]
      rw [inv_inv,abs_of_nonneg hk.le]
      simp
    rw [hS]
  rw [hmap,Measure.restrict_smul]

private theorem contiguous_cells (d a : ℝ) (hd : 0≤d) (n : ℕ) :
    (∑ i∈Finset.range n,
      (volume : Measure ℝ).restrict (Ioc (a+(i:ℝ)*d) (a+(i:ℝ)*d+d))) =
    volume.restrict (Ioc a (a+(n:ℝ)*d)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ,add_mul,one_mul,←add_assoc]
    have h1 : a≤a+(n:ℝ)*d := le_add_of_nonneg_right (mul_nonneg (by positivity) hd)
    have heq : Ioc a (a+(n:ℝ)*d) ∪ Ioc (a+(n:ℝ)*d) (a+(n:ℝ)*d+d) =
        Ioc a (a+(n:ℝ)*d+d) := Ioc_union_Ioc_eq_Ioc h1 (le_add_of_nonneg_right hd)
    rw [←heq,Measure.restrict_union]
    · exact Set.disjoint_left.mpr (fun _ h1 h2=>not_lt_of_ge h1.2 h2.1)
    · exact measurableSet_Ioc

theorem chartInput_fixed (k : ℕ) [NeZero k] : chartInput k=fixedInput := by
  have hk := k_real_pos k
  have hr : 0≤(k:ℝ)⁻¹ := inv_nonneg.mpr hk.le
  unfold chartInput fixedInput
  simp_rw [chart_map]
  rw [←Finset.smul_sum,smul_smul,Fintype.sum_prod_type]
  have he (b : Bool) :
      (∑ i : Fin k, (volume : Measure ℝ).restrict
        (Ioo (leftEndpoint (b,i)) (leftEndpoint (b,i)+1/(k:ℝ)))) =
        volume.restrict (Ioo (start b) (start b+1)) := by
    simp only [leftEndpoint]
    simp_rw [restrict_Ioo_eq_restrict_Ioc,div_eq_mul_inv,one_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i=>volume.restrict
      (Ioc (start b+(i:ℝ)*(k:ℝ)⁻¹) (start b+(i:ℝ)*(k:ℝ)⁻¹+(k:ℝ)⁻¹)))]
    rw [contiguous_cells _ _ hr,mul_inv_cancel₀ hk.ne']
  simp_rw [he]
  simp only [Fintype.sum_bool,start,Bool.false_eq_true,if_true,if_false]
  norm_num
  have hC : (1/(width k:ℝ≥0∞))*(k:ℝ≥0∞)=1/2 := by
    have hR : (1/(width k:ℝ))*(k:ℝ)=1/2 := by
      unfold width
      push_cast
      field_simp [hk.ne']
    have h := congrArg ENNReal.ofReal hR
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_div_of_pos (width_real_pos k),
       ENNReal.ofReal_one,ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,
       ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one] at h
    simpa using h
  simp only [one_div] at hC
  rw [hC,add_comm]

#print axioms chartInput_fixed
end
end EMC
