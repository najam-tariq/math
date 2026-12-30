import NT.MetricGeometry.SparseBranches.LimitMeasure

open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace SparseBranching
noncomputable section

def gluedBase (n : ℕ) : Set RealPosition := ⋃ j : BranchBit n, wormholeSet n j

lemma gluedBase_finite (n : ℕ) : (gluedBase n).Finite :=
  Set.finite_iUnion fun j => wormholeSet_finite n j

lemma intervalLaw_gluedBase_null (n : ℕ) : intervalLaw (gluedBase n)=0 := by
  rw [intervalLaw_apply]
  exact ((gluedBase_finite n).image (Subtype.val : RealPosition → ℝ)).countable.measure_zero _

lemma levelLaw_gluedBase_null (n : ℕ) : levelLaw n (baseCoordinate ⁻¹' gluedBase n)=0 := by
  have h := congrArg (fun μ : Measure RealPosition => μ (gluedBase n)) (levelLaw_map_baseCoordinate n)
  change (levelLaw n).map baseCoordinate (gluedBase n) = intervalLaw (gluedBase n) at h
  rw [Measure.map_apply (baseCoordinate_lipschitz n).continuous.measurable
    (gluedBase_finite n).measurableSet, intervalLaw_gluedBase_null] at h
  exact h

lemma levelLaw_singleton (n : ℕ) (p : Point n) : levelLaw n {p}=0 := by
  have h := congrArg (fun μ : Measure RealPosition => μ {baseCoordinate p})
    (levelLaw_map_baseCoordinate n)
  change (levelLaw n).map baseCoordinate {baseCoordinate p} = intervalLaw {baseCoordinate p} at h
  rw [Measure.map_apply (baseCoordinate_lipschitz n).continuous.measurable (.singleton _),
    intervalLaw_apply, image_singleton, measure_singleton] at h
  exact measure_mono_null (singleton_subset_iff.mpr (show p ∈ baseCoordinate ⁻¹' {baseCoordinate p} from rfl)) h

lemma pointAt_toBase (n : ℕ) (x : RealPosition) (s : Sheet n) :
    baseCoordinate (pointAt x s)=x := rfl

lemma pointAt_sheet_unique {n : ℕ} {x : RealPosition} {s t : Sheet n}
    (hx : x∉gluedBase n) (he : pointAt x s=pointAt x t) : s=t := by
  funext j
  have h := congrArg (fun p : Point n => (pointRaw p).2 j) he
  change realNormalize x s j=realNormalize x t j at h
  have hj : x∉wormholeSet n j := fun hm => hx (mem_iUnion.mpr ⟨j,hm⟩)
  simpa [realNormalize,hj] using h

lemma pointAt_embedding (n : ℕ) (s : Sheet n) :
    MeasurableEmbedding (fun x : RealPosition => pointAt x s) :=
  (pointAt_isometry s).isClosedEmbedding.measurableEmbedding

lemma sheetImage_diff (n : ℕ) (s : Sheet n) (S : Set RealPosition) :
    (fun x => pointAt x s) '' (S \ gluedBase n) =
      (fun x => pointAt x s) '' S \ baseCoordinate ⁻¹' gluedBase n := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx.1,rfl⟩,hx.2⟩
  · rintro ⟨⟨x,hx,rfl⟩,hp⟩
    exact ⟨x,⟨hx,hp⟩,rfl⟩

lemma assemblePoint_preimage_sheet (n : ℕ) (s : Sheet n) (S : Set RealPosition)
    (hs : Disjoint S (gluedBase n)) :
    assemblePoint n ⁻¹' ((fun x => pointAt x s) '' S) = S ×ˢ {s} := by
  ext p
  rcases p with ⟨x,t⟩
  constructor
  · rintro ⟨y,hy,he⟩
    have hxy : y=x := congrArg baseCoordinate he
    subst y
    exact ⟨hy,(pointAt_sheet_unique (Set.disjoint_left.mp hs hy) he).symm⟩
  · rintro ⟨hx,ht⟩
    have ht' : t=s := ht
    subst t
    exact ⟨x,hx,rfl⟩

/-- On every sheet, hence on each of its edges, the law is arclength
times the reciprocal of the number of sheets. The null gluing
positions can be included in the set without changing the formula. -/
theorem levelLaw_sheet_density (n : ℕ) (s : Sheet n) {S : Set RealPosition}
    (hs : MeasurableSet S) :
    levelLaw n ((fun x => pointAt x s) '' S) = intervalLaw S * (1/2:ℝ≥0∞)^n.sqrt := by
  classical
  have hSf := hs.diff (gluedBase_finite n).measurableSet
  have hdisj : Disjoint (S \ gluedBase n) (gluedBase n) :=
    Set.disjoint_left.mpr fun _ hx => hx.2
  have h : levelLaw n ((fun x => pointAt x s) '' (S \ gluedBase n)) =
      intervalLaw (S \ gluedBase n) * (1/2:ℝ≥0∞)^n.sqrt := by
    rw [levelLaw,Measure.map_apply (assemblePoint_measurable n)
      ((pointAt_embedding n s).measurableSet_image.mpr hSf),
      assemblePoint_preimage_sheet n s _ hdisj, Measure.prod_prod, sheetLaw_singleton]
  rwa [sheetImage_diff,measure_diff_null (levelLaw_gluedBase_null n),
    measure_diff_null (intervalLaw_gluedBase_null n)] at h

/-- On every Borel subset of an edge, mass is its arclength times
the prescribed density. -/
theorem levelLaw_edge_density (n : ℕ) (e : Edges n) {S : Set RealPosition}
    (hS : MeasurableSet S) :
    levelLaw n ((fun x => pointAt x e.2) '' (S ∩ edgeInterval n e.1)) =
      (volume : Measure ℝ) (Subtype.val '' (S ∩ edgeInterval n e.1)) * (1/2:ℝ≥0∞)^n.sqrt := by
  have h : MeasurableSet (edgeInterval n e.1) :=
    (measurableSet_le measurable_const (measurable_const.mul measurable_subtype_coe)).inter
      (measurableSet_le (measurable_const.mul measurable_subtype_coe) measurable_const)
  rw [levelLaw_sheet_density n e.2 (hS.inter h),intervalLaw_apply]

lemma intervalLaw_open_ball_pos (x : RealPosition) {ε : ℝ} (hε : 0<ε) :
    0 < intervalLaw (Metric.ball x ε) := by
  let a := max 0 (x.val-ε/2)
  let b := min 1 (x.val+ε/2)
  have hab : a<b := by
    apply max_lt <;> apply lt_min
    · norm_num
    · linarith [x.property.1]
    · linarith [x.property.2]
    · linarith
  have hs : Icc a b ⊆ (Subtype.val : RealPosition → ℝ) '' Metric.ball x ε := by
    intro y hy
    have ha₀ : 0≤a := le_max_left _ _
    have ha₁ : x.val-ε/2≤a := le_max_right _ _
    have hb₀ : b≤1 := min_le_left _ _
    have hb₁ : b≤x.val+ε/2 := min_le_right _ _
    refine ⟨⟨y,ha₀.trans hy.1,hy.2.trans hb₀⟩,?_,rfl⟩
    change |y-x.val|<ε
    exact abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  rw [intervalLaw_apply]
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [Real.volume_Icc,ENNReal.ofReal_pos]
  exact sub_pos.mpr hab

theorem levelLaw_open_ball_pos (n : ℕ) (p : Point n) {ε : ℝ} (hε : 0<ε) :
    0<levelLaw n (Metric.ball p ε) := by
  let x := (pointRaw p).1
  let s := (pointRaw p).2
  have hsub : (fun y => pointAt y s) '' Metric.ball x ε ⊆ Metric.ball p ε := by
    rintro q ⟨y,hy,rfl⟩
    rw [← pointAt_pointRaw p]
    change dist (pointAt y s) (pointAt x s) < ε
    rw [(pointAt_isometry s).dist_eq]
    exact hy
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [levelLaw_sheet_density n s Metric.isOpen_ball.measurableSet]
  exact ENNReal.mul_pos (intervalLaw_open_ball_pos x hε).ne'
    (pow_ne_zero _ (by simp))

/-- Every ball in the actual limit has positive probability. -/
theorem limitLaw_open_ball_pos (p : TowerLimit) {ε : ℝ} (hε : 0<ε) :
    0<limitLaw (Metric.ball p ε) := by
  have hε₂ : 0<ε/2 := by positivity
  obtain ⟨n,hn⟩ := (distortionBudget_tendsto_zero.eventually (gt_mem_nhds hε₂)).exists
  have hsub : project n ⁻¹' Metric.ball (project n p) (ε/2) ⊆ Metric.ball p ε := by
    intro q hq
    have hq' : dist (project n q) (project n p)<ε/2 := hq
    change dist q p<ε
    have hdist := project_dist_error n q p
    linarith only [hdist,hq',hn]
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [← Measure.map_apply (project_measurable n) Metric.isOpen_ball.measurableSet, limitLaw_map_project]
  exact levelLaw_open_ball_pos n _ hε₂

#print axioms levelLaw_singleton
#print axioms levelLaw_edge_density
#print axioms limitLaw_open_ball_pos

end
end SparseBranching
