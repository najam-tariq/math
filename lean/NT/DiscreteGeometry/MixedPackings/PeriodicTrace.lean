import NT.DiscreteGeometry.MixedPackings.PeriodicMean

open Set Finset

namespace TSStack
noncomputable section

namespace PeriodicCell

variable {K G : Type*} [Fintype K] [Nonempty K] [Fintype G] [AddCommGroup G]
  (P : PeriodicCell K G)

def gapScale (i : K) : ℝ := ((P.gap i).count:ℝ)*(P.gap i).height

theorem gapScale_pos (i : K) : 0 < P.gapScale i := by
  exact mul_pos (by exact_mod_cast (P.gap i).steps_count_pos)
    (zero_lt_one.trans_le (P.gap i).height_bounds.1)

def scaledGapSum (A : Strain) (v : K→G→Point) (i : K) : ℝ := P.gapSum A v i / P.gapScale i

def gapTraceWeight (i : K) : ℝ := ((P.gap i).horizontalSq:ℝ)/(3*(P.gap i).height)

theorem gapTraceWeight_lt (i : K) :
    P.gapTraceWeight i < (P.gap i).height := by
  have hp := (P.gap i).layerWeight_pos
  change 0 < ((P.gap i).height-P.gapTraceWeight i)/4 at hp
  linarith only [hp]

theorem scaledGapSum_formula (A : Strain) (v : K→G→Point) (i : K) :
    P.scaledGapSum A v i =
      (Fintype.card G:ℝ)*(P.gapTraceWeight i*trace3 A.hh+(P.gap i).height*A.vv) +
      (total v (P.next i)).2-(total v i).2 := by
  have hC : ((P.gap i).count:ℝ)≠0 := by exact_mod_cast (P.gap i).steps_count_pos.ne'
  have hH : (P.gap i).height≠0 := (zero_lt_one.trans_le (P.gap i).height_bounds.1).ne'
  rw [scaledGapSum,P.gapSum_formula,gapScale,gapTraceWeight]
  field_simp [hC,hH]
  ring

theorem sum_scaledGapSum (A : Strain) (v : K→G→Point) :
    (∑ i : K, P.scaledGapSum A v i) =
      (Fintype.card G:ℝ)*((∑ i : K, P.gapTraceWeight i)*trace3 A.hh+
        (∑ i : K, (P.gap i).height)*A.vv) := by
  simp_rw [P.scaledGapSum_formula,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  have he : (∑ i : K, (total v (P.next i)).2) = ∑ i : K, (total v i).2 :=
    Equiv.sum_comp P.next (fun j => (total v j).2)
  rw [he,add_sub_cancel_right,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]

theorem firstOrder_trace_zero {A : Strain} {v : K→G→Point}
    (hf : P.FirstOrderFeasible A v) :
    trace3 A.hh=0 ∧ A.vv=0 ∧ ∀ i j, A.hh i j+A.hh j i=0 := by
  have hQ : 0 < (Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  have hquad (w : Z3) (hw : w∈horizontalRoots) : 0≤quad3 A.hh (asReal w) := by
    let i := Classical.choice (inferInstance : Nonempty K)
    have hp := Finset.sum_nonneg (s := (Finset.univ : Finset G))
      (fun x _ => hf.1 i x w hw)
    rw [P.sum_hGain] at hp
    exact (mul_nonneg_iff_of_pos_left hQ).mp hp
  obtain ⟨hh₀,hskew⟩ := trace3_nonneg_and_skew hquad
  let H := ∑ i : K, (P.gap i).height
  let D := ∑ i : K, P.gapTraceWeight i
  have hDH : D<H :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => P.gapTraceWeight_lt i)
  have hH : 0<H := Finset.sum_pos (fun i _ => zero_lt_one.trans_le (P.gap i).height_bounds.1)
    Finset.univ_nonempty
  have hS (i : K) : 0≤P.scaledGapSum A v i :=
    div_nonneg (Finset.sum_nonneg (fun z _ => Finset.sum_nonneg (fun x _ => hf.2.1 i x z)))
      (P.gapScale_pos i).le
  have hm := Finset.sum_nonneg (s := (Finset.univ : Finset K)) (fun i _ => hS i)
  rw [P.sum_scaledGapSum] at hm
  have hm' : 0≤D*trace3 A.hh+H*A.vv := (mul_nonneg_iff_of_pos_left hQ).mp hm
  have ht : trace3 A.hh+A.vv≤0 := hf.2.2
  have hzero : trace3 A.hh=0 := by
    by_contra hn
    have hp : 0<trace3 A.hh := hh₀.lt_of_ne (Ne.symm hn)
    have hi := mul_lt_mul_of_pos_right hDH hp
    have hj := mul_nonpos_of_nonneg_of_nonpos hH.le ht
    nlinarith only [hi,hj,hm']
  have hvv : A.vv=0 := by
    rw [hzero,zero_add] at ht
    rw [hzero,mul_zero,zero_add] at hm'
    exact le_antisymm ht ((mul_nonneg_iff_of_pos_left hH).mp hm')
  exact ⟨hzero,hvv,hskew hzero⟩

theorem firstOrder_all_gains_zero {A : Strain} {v : K→G→Point}
    (hf : P.FirstOrderFeasible A v) :
    (∀ i x w (hw : w∈horizontalRoots), P.hGain A v i x w hw=0) ∧
    (∀ i x z, P.vGain A v i x z=0) := by
  have h := P.firstOrder_trace_zero hf
  constructor
  · intro i x w hw
    have he := P.sum_hGain A v i w hw
    rw [quad3_eq_zero_of_skew h.2.2,mul_zero] at he
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hf.1 i y w hw)).mp he x (Finset.mem_univ _)
  · intro i x z
    have hS (i : K) : 0≤P.scaledGapSum A v i :=
      div_nonneg (Finset.sum_nonneg (fun z _ => Finset.sum_nonneg (fun x _ => hf.2.1 i x z)))
        (P.gapScale_pos i).le
    have hs := P.sum_scaledGapSum A v
    simp only [h.1,h.2.1,mul_zero,add_zero] at hs
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hS i)).mp hs i (Finset.mem_univ _)
    have hN : P.gapSum A v i=0 :=
      (div_eq_zero_iff.mp hzero).resolve_right (P.gapScale_pos i).ne'
    have hZ := (Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ => Finset.sum_nonneg (fun x _ => hf.2.1 i x z))).mp hN z (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hf.2.1 i x z)).mp hZ x (Finset.mem_univ _)

#print axioms firstOrder_trace_zero
#print axioms firstOrder_all_gains_zero

end PeriodicCell
end
end TSStack
