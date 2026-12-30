import NT.DynamicalSystems.AutonomousAttractor.ClockRotationConstruction
import Mathlib.Analysis.PSeries
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace AutonomousStrange

open Set Filter Function MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section

namespace BaseDiophantine

/-- Jäger's strict Diophantine condition at exponent two, in the period-one
circle metric. Both signs of the nonzero integer are included. -/
def good (σ : ℝ) : Set UnitAddCircle :=
  {ω | ∀ n : ℤ, n ≠ 0 → σ / (n:ℝ)^2 < ‖n • ω‖}

def bad (σ : ℝ) (j : ℕ) : Set UnitAddCircle :=
  (fun ω : UnitAddCircle => ((j:ℤ)+1) • ω) ⁻¹'
    Metric.closedBall 0 (σ/((j:ℝ)+1)^2)

theorem bad_measurable (σ : ℝ) (j : ℕ) : MeasurableSet (bad σ j) :=
  (Metric.isClosed_closedBall.preimage (continuous_const_smul ((j:ℤ)+1))).measurableSet

theorem good_compl (σ : ℝ) : (good σ)ᶜ = ⋃ j : ℕ, bad σ j := by
  classical
  ext ω
  constructor
  · intro h
    change ¬ (∀ n : ℤ, n≠0 → σ/(n:ℝ)^2 < ‖n • ω‖) at h
    push Not at h
    obtain ⟨n,hn,hle⟩ := h
    have hp : 0 < n.natAbs := Int.natAbs_pos.mpr hn
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have hN : |n| = (j:ℤ)+1 := by simp [Int.abs_eq_natAbs,hj]
    have hnN : |(n:ℝ)|=(j:ℝ)+1 := by exact_mod_cast hN
    have hs : ((n:ℝ)^2)=((j:ℝ)+1)^2 := by rw [← hnN,sq_abs]
    have hNnorm : ‖(|n|:ℤ) • ω‖ = ‖n • ω‖ := by
      rcases le_or_gt 0 n with h0|h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0.le,neg_zsmul,norm_neg]
    refine mem_iUnion.mpr ⟨j,?_⟩
    change dist (((j:ℤ)+1) • ω) (0:UnitAddCircle) ≤ σ/((j:ℝ)+1)^2
    rw [dist_zero_right]
    calc
      _ = ‖n • ω‖ := by rw [← hN,hNnorm]
      _ ≤ σ/(n:ℝ)^2 := hle
      _ = _ := by rw [hs]
  · intro h hg
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    change dist (((j:ℤ)+1) • ω) 0 ≤ σ/((j:ℝ)+1)^2 at hj
    rw [dist_zero_right] at hj
    apply (not_lt_of_ge hj)
    simpa using hg ((j:ℤ)+1) (by positivity)

theorem good_measurable (σ : ℝ) : MeasurableSet (good σ) := by
  have h : MeasurableSet (good σ)ᶜ := by rw [good_compl]; exact MeasurableSet.iUnion (bad_measurable σ)
  exact h.of_compl

theorem bad_volume_le (σ : ℝ) (j : ℕ) :
    (volume : Measure UnitAddCircle) (bad σ j) ≤ ENNReal.ofReal (2*(σ/((j:ℝ)+1)^2)) := by
  have hp := measurePreserving_zsmul (volume : Measure UnitAddCircle) (show ((j:ℤ)+1) ≠ 0 by positivity)
  change (volume : Measure UnitAddCircle) ((fun x : UnitAddCircle => ((j:ℤ)+1) • x) ⁻¹'
    Metric.closedBall 0 (σ/((j:ℝ)+1)^2)) ≤ _
  rw [hp.measure_preimage Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,AddCircle.volume_closedBall]
  exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

theorem good_volume (σ : ℝ) (hσ : 0 ≤ σ) :
    (volume : Measure UnitAddCircle) (good σ)ᶜ ≤
      ENNReal.ofReal (2*σ*(∑' j : ℕ, 1/((j:ℝ)+1)^2)) := by
  have hs0 : Summable (fun j : ℕ => 1 / (j:ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hs : Summable (fun j : ℕ => 1 / ((j:ℝ)+1)^2) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr hs0
  rw [good_compl]
  refine (measure_iUnion_le (bad σ)).trans ((ENNReal.tsum_le_tsum (bad_volume_le σ)).trans_eq ?_)
  simp_rw [show ∀ j : ℕ, 2*(σ/((j:ℝ)+1)^2)=2*σ*(1/((j:ℝ)+1)^2) from
    fun j => by simp only [div_eq_mul_inv,one_mul,mul_assoc]]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hs.mul_left _),tsum_mul_left]

theorem exists_large_good_circle :
    ∃ σ : ℝ, 0 < σ ∧ (1/2 : ℝ≥0∞) < (volume : Measure UnitAddCircle) (good σ) := by
  let C := ∑' j : ℕ, 1 / ((j:ℝ)+1)^2
  have hC : 0 ≤ C := tsum_nonneg fun _ => by positivity
  let σ := (8*(C+1))⁻¹
  have hσ : 0 < σ := by unfold σ; positivity
  have hq : 2*σ*C ≤ 1/4 := by
    calc
      _ ≤ 2*σ*(C+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = _ := by
        have h : C+1 ≠ 0 := by positivity
        unfold σ
        field_simp
        <;> ring
  have hbad := (good_volume σ hσ.le).trans (ENNReal.ofReal_le_ofReal hq)
  have hprob : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
    constructor
    rw [AddCircle.measure_univ,ENNReal.ofReal_one]
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := hprob
  have hm : ENNReal.ofReal (3/4) ≤ (volume : Measure UnitAddCircle) (good σ) := by
    have he := measure_add_measure_compl (μ := (volume : Measure UnitAddCircle)) (good_measurable σ)
    rw [measure_univ] at he
    apply ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := 1/4))
    calc
      ENNReal.ofReal (3/4)+ENNReal.ofReal (1/4) = 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),show (3/4:ℝ)+1/4=1 by norm_num,ENNReal.ofReal_one]
      _ ≤ (volume : Measure UnitAddCircle) (good σ) + ENNReal.ofReal (1/4) :=
        he.symm.le.trans (add_le_add_right hbad _)
  have hl : (1/2:ℝ≥0∞) < ENNReal.ofReal (3/4) := by
    have hh : (1/2:ℝ≥0∞) = ENNReal.ofReal (1/2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
    rw [hh,ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  exact ⟨σ,hσ,hl.trans_le hm⟩

theorem irrational_of_mem_good {σ α : ℝ} (hσ : 0<σ) (hα : (α:UnitAddCircle) ∈ good σ) :
    Irrational α := by
  rw [irrational_iff_ne_rational]
  intro a b hb hEq
  have hbR : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have hzero : b • (α:UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_zsmul,zsmul_eq_mul,hEq, mul_div_cancel₀ _ hbR]
    exact (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mpr ⟨a,by simp⟩
  have h := hα b hb
  rw [hzero,norm_zero] at h
  exact (not_lt_of_ge (by positivity : 0≤σ/(b:ℝ)^2)) h

def realGood (σ : ℝ) : Set ℝ := Ioo 0 1 ∩ (fun α : ℝ => (α:UnitAddCircle)) ⁻¹' good σ

theorem realGood_measurable (σ : ℝ) : MeasurableSet (realGood σ) :=
  measurableSet_Ioo.inter ((good_measurable σ).preimage (AddCircle.continuous_mk' (1:ℝ)).measurable)

theorem realGood_measure_eq {σ : ℝ} (hσ : 0<σ) :
    volume (realGood σ) = (volume : Measure UnitAddCircle) (good σ) := by
  rw [AddCircle.add_projection_respects_measure (T := (1:ℝ)) 0 (good_measurable σ)]
  congr 1
  ext x
  change (x∈Ioo (0:ℝ) 1 ∧ (x:UnitAddCircle)∈good σ) ↔
    ((x:UnitAddCircle)∈good σ ∧ x∈Ioc (0:ℝ) (0+1))
  simp only [zero_add,mem_Ioo,mem_Ioc]
  constructor
  · exact fun h => ⟨h.2,h.1.1,h.1.2.le⟩
  · rintro ⟨hx,h0,h1⟩
    refine ⟨⟨h0,lt_of_le_of_ne h1 ?_⟩,hx⟩
    intro h
    subst x
    exact (irrational_of_mem_good hσ hx).ne_rational 1 1 (by norm_num)

theorem exists_large_good_real :
    ∃ σ : ℝ, 0 < σ ∧ MeasurableSet (realGood σ) ∧
      (1/2:ℝ≥0∞) < volume (realGood σ) ∧ ∀ α∈realGood σ, Irrational α := by
  obtain ⟨σ,hσ,h⟩ := exists_large_good_circle
  exact ⟨σ,hσ,realGood_measurable σ,(realGood_measure_eq hσ).symm ▸ h,
    fun _ hα => irrational_of_mem_good hσ hα.2⟩

#print axioms good_compl
#print axioms good_volume
#print axioms irrational_of_mem_good
#print axioms exists_large_good_real

end BaseDiophantine
end
end AutonomousStrange
