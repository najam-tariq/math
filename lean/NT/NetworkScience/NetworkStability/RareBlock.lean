import NT.NetworkScience.NetworkStability.Blocks
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real

namespace May

open Finset Set Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

noncomputable section

def squareVariance (s : ℝ) : ℝ≥0 := ⟨s^2,sq_nonneg s⟩

def tailENN : ℝ≥0∞ := gaussianReal 0 1 (Set.Ioi 2)
def tail : ℝ := tailENN.toReal

theorem tailENN_le_one : tailENN≤1 := prob_le_one

theorem tail_pos : 0<tail := by
  have h : tailENN ≠ 0 := by
    intro h
    have A := (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0)≠0)) h
    rw [Real.volume_Ioi] at A
    exact ENNReal.top_ne_zero A
  exact ENNReal.toReal_pos h (ne_of_lt (tailENN_le_one.trans_lt ENNReal.one_lt_top))

theorem tail_lt_one : tail<1 := by
  have hpos : (0:ℝ)<(gaussianReal 0 1).real (Set.Iic 2) := by
    apply ENNReal.toReal_pos
    · intro h
      have A := (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0)≠0)) h
      rw [Real.volume_Iic] at A
      exact ENNReal.top_ne_zero A
    · exact measure_ne_top _ _
  rw [←compl_Ioi,measureReal_compl measurableSet_Ioi,probReal_univ] at hpos
  exact sub_pos.mp hpos

theorem scaled_tail_ENN {s : ℝ} (hs : 0<s) :
    gaussianReal 0 (squareVariance s) (Set.Ioi (2*s))=tailENN := by
  have hmap : (gaussianReal 0 1).map (s*·) = gaussianReal 0 (squareVariance s) := by
    simpa [squareVariance] using (gaussianReal_map_const_mul (μ:=0) (v:=1) s)
  rw [←hmap,Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have h : (s*·) ⁻¹' Set.Ioi (2*s)=Set.Ioi 2 := by
    ext x
    change (2*s<s*x) ↔ 2<x
    rw [mul_comm (2:ℝ) s,mul_lt_mul_iff_right₀ hs]
  rw [h]
  rfl

def blockEdges {K d : ℕ} (k : Fin K) : Links (Species K d) :=
  (directed (Fin (d+1))).map
    ⟨fun e=>((k,e.1),(k,e.2)),fun _ _ h=>Prod.ext
      (congrArg (fun t : Species K d×Species K d=>t.1.2) h)
      (congrArg (fun t : Species K d×Species K d=>t.2.2) h)⟩

theorem blockEdges_card {K d : ℕ} (k : Fin K) : (blockEdges (d:=d) k).card=d*(d+1) := by
  unfold blockEdges
  rw [card_map,directed_card]
  simp [Nat.mul_comm]

theorem blockEdges_disjoint {K d : ℕ} {k l : Fin K} (h : k≠l) :
    Disjoint (blockEdges (d:=d) k) (blockEdges l) := by
  apply Finset.disjoint_left.mpr
  rintro e he hl
  obtain ⟨a,ha,rfl⟩ := mem_map.mp he
  obtain ⟨b,hb,he⟩ := mem_map.mp hl
  exact h (congrArg (fun p : Species K d×Species K d=>p.1.1) he).symm

def boxEvent {ι : Type*} [DecidableEq ι] (E : Links ι) (s : ℝ) : Set (WeightSample ι) :=
  Set.univ.pi (fun e=>if e∈E then Set.Ioi (2*s) else Set.univ)

theorem boxEvent_measurable {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Links ι) (s : ℝ) :
    MeasurableSet (boxEvent E s) := by
  apply MeasurableSet.pi countable_univ
  intro e _
  split
  · exact measurableSet_Ioi
  · exact MeasurableSet.univ

theorem boxEvent_measure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Links ι) {s : ℝ} (hs : 0<s) :
    gaussianWeights (squareVariance s) (boxEvent E s)=tailENN^E.card := by
  rw [gaussianWeights,boxEvent,Measure.pi_pi]
  have hf (e : ι×ι) :
      gaussianReal 0 (squareVariance s) (if e∈E then Set.Ioi (2*s) else Set.univ)=
        if e∈E then tailENN else 1 := by
    by_cases h : e∈E
    · simp [h,scaled_tail_ENN hs]
    · simp [h]
  simp_rw [hf]
  rw [←prod_subset (subset_univ E) (f:=fun e=>if e∈E then tailENN else 1) (fun e _ he=>if_neg he)]
  rw [show (∏ e∈E, if e∈E then tailENN else 1)=∏ _∈E, tailENN by
    exact prod_congr rfl (fun e he=>if_pos he),prod_const]

theorem box_matches_good {K d : ℕ} (s : ℝ) (k : Fin K) (x : WeightSample (Species K d)) :
    x∈boxEvent (blockEdges k) s ↔ goodAt s k x := by
  constructor
  · intro hx i j h
    have hm : (((k,i),(k,j)) : Species K d×Species K d)∈blockEdges k :=
      mem_map.mpr ⟨(i,j),(mem_directed _).mpr h,rfl⟩
    have hx' := hx ((k,i),(k,j)) (mem_univ _)
    simpa [hm] using hx'
  · intro hx e _
    by_cases h : e∈blockEdges (d:=d) k
    · have he := mem_map.mp h
      obtain ⟨⟨i,j⟩,hj,rfl⟩ := he
      simp only [h,if_pos,Set.mem_Ioi]
      exact hx i j ((mem_directed _).mp hj)
    · simp [h]

theorem box_biUnion {K d : ℕ} (A : Finset (Fin K)) (s : ℝ) :
    boxEvent (A.biUnion (blockEdges (d:=d))) s =
      ⋂ k∈A, boxEvent (blockEdges k) s := by
  ext x
  constructor
  · intro hx
    apply mem_iInter.mpr
    intro k
    apply mem_iInter.mpr
    intro hk e _
    have hx' := hx e (mem_univ _)
    by_cases h : e∈blockEdges (d:=d) k
    · have hu : e∈A.biUnion (blockEdges (d:=d)) := mem_biUnion.mpr ⟨k,hk,h⟩
      simpa [h,hu] using hx'
    · simp [h]
  · intro hx e _
    by_cases he : e∈A.biUnion (blockEdges (d:=d))
    · obtain ⟨k,hk,hm⟩ := mem_biUnion.mp he
      have h' := ((mem_iInter.mp (mem_iInter.mp hx k) hk) e (mem_univ _))
      simpa [he,hm] using h'
    · simp [he]

theorem blocks_independent {K d : ℕ} {s : ℝ} (hs : 0<s) :
    iIndepSet (fun k : Fin K=>boxEvent (blockEdges (d:=d) k) s)
      (gaussianWeights (squareVariance s)) := by
  apply (iIndepSet_iff_meas_biInter (fun k=>boxEvent_measurable (blockEdges k) s)).mpr
  intro A
  rw [←box_biUnion A s,boxEvent_measure _ hs]
  simp_rw [boxEvent_measure _ hs,blockEdges_card]
  rw [card_biUnion (by intro k _ l _ h; exact blockEdges_disjoint h)]
  simp_rw [blockEdges_card]
  exact (Finset.prod_pow_eq_pow_sum A (fun _=>d*(d+1)) tailENN).symm

theorem no_good_measure {K d : ℕ} {s : ℝ} (hs : 0<s) :
    (gaussianWeights (ι:=Species K d) (squareVariance s)).real
      (⋂ k : Fin K, (boxEvent (blockEdges (d:=d) k) s)ᶜ) =
        (1-tail^(d*(d+1)))^K := by
  let f := fun k : Fin K=>boxEvent (blockEdges (d:=d) k) s
  let mu := gaussianWeights (ι:=Species K d) (squareVariance s)
  have hI : iIndepSet f mu := blocks_independent hs
  have hM := (iIndepSet_iff f mu).mp hI (univ : Finset (Fin K))
    (f:=fun k=> (f k)ᶜ) (fun k _=>by
      apply MeasurableSet.compl
      exact MeasurableSpace.measurableSet_generateFrom (by simp))
  have hM' : mu (⋂ k, (f k)ᶜ) = ∏ k, mu (f k)ᶜ := by simpa using hM
  change (mu (⋂ k, (f k)ᶜ)).toReal = _
  rw [hM',ENNReal.toReal_prod]
  have hOne (k : Fin K) : (mu (f k)ᶜ).toReal=1-tail^(d*(d+1)) := by
    have hmes : MeasurableSet (f k) := boxEvent_measurable _ _
    rw [←measureReal_def,measureReal_compl hmes,probReal_univ]
    simp only [measureReal_def,mu,f,boxEvent_measure _ hs,blockEdges_card,ENNReal.toReal_pow,tail]
  simp only [hOne,prod_const,card_univ,Fintype.card_fin]

def blockStability (K d : ℕ) (c : Bool) (s : ℝ) : ℝ :=
  (gaussianWeights (squareVariance s)).real
    {x | Stable (weighted (blockMask K d c) x)}

theorem rareBlock_bound {K d : ℕ} (hd : 2≤d) {s : ℝ} (hs : 0<s)
    (c : Bool) (hrow : 1<2*s*(activeFloor d c:ℝ)) :
    blockStability K d c s≤(1-tail^(d*(d+1)))^K := by
  rw [←no_good_measure hs]
  unfold blockStability
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  refine mem_iInter.mpr (fun k=>?_ )
  intro hgood
  exact good_block_notStable hd hs c hrow x k ((box_matches_good s k x).mp hgood) hx

theorem rareBlock_exp_bound {K d : ℕ} (hd : 2≤d) {s : ℝ} (hs : 0<s)
    (c : Bool) (hrow : 1<2*s*(activeFloor d c:ℝ)) :
    blockStability K d c s≤Real.exp (-(K:ℝ)*tail^(d*(d+1))) := by
  refine (rareBlock_bound hd hs c hrow).trans ?_
  have hp : tail^(d*(d+1))≤1 := pow_le_one₀ tail_pos.le tail_lt_one.le
  calc
    _ ≤ (Real.exp (-tail^(d*(d+1))))^K :=
      pow_le_pow_left₀ (sub_nonneg.mpr hp) (Real.one_sub_le_exp_neg _) _
    _ = _ := by rw [←Real.exp_nat_mul]; ring_nf

#print axioms rareBlock_bound
#print axioms rareBlock_exp_bound
end
end May
