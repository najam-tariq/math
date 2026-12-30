import NT.MetricGeometry.SparseBranches.LocalPrefixBoxes

open Set MeasureTheory Filter
open scoped ENNReal BigOperators
namespace SparseBranching
noncomputable section

lemma prefixLaw_ae_prefix (k : ℕ) (b : BitStream) :
    ∀ᵐ c ∂prefixLaw k b, c∈prefixCylinder k b := by
  rw [ae_iff]
  have he := congrArg (fun μ : Measure BitStream => μ (prefixCylinder k b)ᶜ)
    (streamLaw_restrict_prefix k b)
  change streamLaw.restrict (prefixCylinder k b) (prefixCylinder k b)ᶜ =
    (prefixWeight k • prefixLaw k b) (prefixCylinder k b)ᶜ at he
  rw [Measure.restrict_apply (prefixCylinder_measurable k b).compl,
    compl_inter_self,measure_empty,Measure.smul_apply,smul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (prefixWeight_ne_zero k)

lemma prefixLaw_eq_inverse_restrict (k : ℕ) (b : BitStream) :
    prefixLaw k b=(prefixWeight k)⁻¹ • streamLaw.restrict (prefixCylinder k b) := by
  rw [streamLaw_restrict_prefix,smul_smul,
    ENNReal.inv_mul_cancel (prefixWeight_ne_zero k) (prefixWeight_ne_top k),one_smul]

lemma prefixLaw_le (k : ℕ) (b : BitStream) :
    prefixLaw k b≤(prefixWeight k)⁻¹ • streamLaw := by
  rw [prefixLaw_eq_inverse_restrict]
  intro s
  simp only [Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_le_self s) _

def extendSheet {n : ℕ} (s : Sheet n) : BitStream :=
  fun j => if hj : j<n.sqrt then s ⟨j,hj⟩ else false

@[simp] lemma finiteBits_extendSheet (n : ℕ) (s : Sheet n) :
    finiteBits n (extendSheet s)=s := by
  funext j
  simp [finiteBits,extendSheet,j.isLt]

lemma prefixCylinder_extendSheet_iff (n : ℕ) (s : Sheet n) (b : BitStream) :
    b∈prefixCylinder n.sqrt (extendSheet s) ↔ finiteBits n b=s := by
  rw [mem_prefixCylinder]
  constructor
  · intro h
    funext j
    simpa [finiteBits,extendSheet,j.isLt] using h j.val j.isLt
  · intro h j hj
    have he := congrFun h (⟨j,hj⟩ : BranchBit n)
    simpa [finiteBits,extendSheet,hj] using he

theorem prefixLaw_ae_localStream {n R : ℕ} {x : RealPosition} {b : BitStream}
    (s : AccessibleSheet n x R (finiteBits n b)) :
    ∀ᵐ c ∂prefixLaw n.sqrt (extendSheet s.val), LocalStream n x R b c := by
  filter_upwards [prefixLaw_ae_prefix n.sqrt (extendSheet s.val)] with c hc
  intro j hj
  have he := congrFun ((prefixCylinder_extendSheet_iff n s.val c).mp hc) j
  exact he.trans (s.property j hj)

def localBox {n R : ℕ} {x : RealPosition} {b : BitStream}
    (s : AccessibleSheet n x R (finiteBits n b)) (r : ℝ) : Set (RealPosition×BitStream) :=
  Metric.closedBall x r ×ˢ prefixCylinder n.sqrt (extendSheet s.val)

lemma localBox_measurable {n R : ℕ} {x : RealPosition} {b : BitStream}
    (s : AccessibleSheet n x R (finiteBits n b)) (r : ℝ) :
    MeasurableSet (localBox s r) :=
  Metric.isClosed_closedBall.measurableSet.prod (prefixCylinder_measurable _ _)

lemma localBox_disjoint {n R : ℕ} {x : RealPosition} {b : BitStream} (r : ℝ) :
    Pairwise (Function.onFun Disjoint
      (fun s : AccessibleSheet n x R (finiteBits n b) => localBox s r)) := by
  intro s t hst
  apply Set.disjoint_left.mpr
  intro z hs ht
  have h₁ := (prefixCylinder_extendSheet_iff n s.val z.2).mp hs.2
  have h₂ := (prefixCylinder_extendSheet_iff n t.val z.2).mp ht.2
  exact hst (Subtype.ext (h₁.symm.trans h₂))

def localBoxLaw {n R : ℕ} {x : RealPosition} {b : BitStream}
    (s : AccessibleSheet n x R (finiteBits n b)) (r : ℝ) : Measure TowerLimit :=
  ((intervalLaw.restrict (Metric.closedBall x r)).prod
    (prefixLaw n.sqrt (extendSheet s.val))).map streamPoint

instance localBoxLaw_finite {n R : ℕ} {x : RealPosition} {b : BitStream}
    (s : AccessibleSheet n x R (finiteBits n b)) (r : ℝ) :
    IsFiniteMeasure (localBoxLaw s r) := by
  unfold localBoxLaw
  infer_instance

lemma localBoxLaw_weighted {n R : ℕ} {x : RealPosition} {b : BitStream}
    (s : AccessibleSheet n x R (finiteBits n b)) (r : ℝ) :
    ((intervalLaw.prod streamLaw).restrict (localBox s r)).map streamPoint=
      prefixWeight n.sqrt • localBoxLaw s r := by
  unfold localBox localBoxLaw
  rw [← Measure.prod_restrict,streamLaw_restrict_prefix,Measure.prod_smul_right,Measure.map_smul]

/-- Exact measure domination, including the sheet weight: the
restriction to the actual metric ball is below the sum of the
prefix-conditioned arclength boxes. -/
theorem localBall_le_weightedBoxes {n R : ℕ} {x : RealPosition} {b : BitStream}
    {r : ℝ} (h : ∀ t : RealPosition, ∀ c : BitStream,
       horizontalSheet c t∈Metric.ball (horizontalSheet b x) r →
        dist t x<r ∧ LocalStream n x R b c) :
    limitLaw.restrict (Metric.ball (horizontalSheet b x) r) ≤
      Measure.sum fun s : AccessibleSheet n x R (finiteBits n b) =>
        prefixWeight n.sqrt • localBoxLaw s r := by
  have hcover : streamPoint ⁻¹' Metric.ball (horizontalSheet b x) r ⊆
      ⋃ s : AccessibleSheet n x R (finiteBits n b), localBox s r := by
    rintro ⟨t,c⟩ hc
    obtain ⟨ht,ha⟩ := h t c hc
    refine mem_iUnion.mpr ⟨localizedSheet ha,ht.le,?_⟩
    exact (prefixCylinder_extendSheet_iff n _ _).mpr rfl
  unfold limitLaw
  rw [Measure.restrict_map streamPoint_continuous.measurable Metric.isOpen_ball.measurableSet]
  have hm := Measure.map_mono (Measure.restrict_mono (μ:=intervalLaw.prod streamLaw) hcover le_rfl)
    streamPoint_continuous.measurable
  refine hm.trans_eq ?_
  rw [Measure.restrict_iUnion (localBox_disjoint r) (fun s => localBox_measurable s r),
    Measure.map_sum streamPoint_continuous.measurable.aemeasurable]
  simp_rw [localBoxLaw_weighted]

/-- A single conditioned box has at most the length of its base
interval as total mass. This applies regardless of the prefix. -/
theorem localBoxLaw_mass_le {n R : ℕ} {x : RealPosition} {b : BitStream}
    (s : AccessibleSheet n x R (finiteBits n b)) (r : ℝ) :
    localBoxLaw s r univ≤ENNReal.ofReal (2*r) := by
  have he : prefixLaw n.sqrt (extendSheet s.val) univ=1 := measure_univ
  unfold localBoxLaw
  rw [Measure.map_apply streamPoint_continuous.measurable .univ,preimage_univ,
    ← univ_prod_univ,Measure.prod_prod,he,Measure.restrict_apply_univ,mul_one,
    intervalLaw_apply,← Real.volume_closedBall x.val r]
  apply measure_mono
  rintro _ ⟨t,ht,rfl⟩
  exact ht

/-- A lower comparison with the same sheet weight. It uses a fine
projection, five levels beyond the one used for the boxes. -/
theorem localBall_lower_prefixWeight (p : TowerLimit) (n : ℕ) {r : ℝ}
    (hr : 0<r) (hn : radius n≤2*min r 1) :
    ENNReal.ofReal (min r 1/16)*prefixWeight n.sqrt≤limitLaw (Metric.ball p r) := by
  let u := min r 1
  have hu : 0<u := lt_min hr zero_lt_one
  have hule : u≤r := min_le_left _ _
  change radius n≤2*u at hn
  have hu1 : u≤1 := min_le_right _ _
  have htail := distortionBudget_le (n+5)
  rw [radius_add,show radius 5=(1/32:ℝ) by norm_num [radius]] at htail
  have hl := limitLaw_ball_lower (n+5) p (a:=u/4) (t:=u/2) (r:=r)
    (by positivity) (by linarith only [hu1]) (by linarith only [hu])
    (by linarith only [hn,htail,hule,hu])
  have hw := sheetWeight_five n
  have he : (4:ℝ≥0∞)*ENNReal.ofReal (u/16)=ENNReal.ofReal (u/4) := by
    rw [← show ENNReal.ofReal (4:ℝ)=4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),show (4:ℝ)*(u/16)=u/4 by ring]
  change ENNReal.ofReal (u/16)*sheetWeight n≤_
  calc
    _ ≤ ENNReal.ofReal (u/16)*(4*sheetWeight (n+5)) := mul_le_mul_right hw _
    _ = ENNReal.ofReal (u/4)*sheetWeight (n+5) := by rw [← mul_assoc,mul_comm (ENNReal.ofReal (u/16)) 4,he]
    _ ≤ _ := hl

#print axioms prefixLaw_ae_localStream
#print axioms localBall_le_weightedBoxes
#print axioms localBoxLaw_mass_le
#print axioms localBall_lower_prefixWeight

end
end SparseBranching
