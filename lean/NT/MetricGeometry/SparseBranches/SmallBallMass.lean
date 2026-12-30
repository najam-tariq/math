import NT.MetricGeometry.SparseBranches.EdgeMeasure

open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace SparseBranching
noncomputable section

private theorem dyadic_separation {n : ℕ} {u v : Position n} (h : u≠v) :
    radius n≤|(dyadicPoint u).val-(dyadicPoint v).val| := by
  have hne : u.val≠v.val := fun he => h (Fin.ext he)
  have hN : 0<(2:ℝ)^n := by positivity
  have hdiff : 1≤|(u.val:ℝ)-(v.val:ℝ)| := by
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have h' : (u.val:ℝ)+1≤(v.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      rw [abs_of_nonpos (by linarith only [h'])]
      linarith only [h']
    · have h' : (v.val:ℝ)+1≤(u.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
      rw [abs_of_nonneg (by linarith only [h'])]
      linarith only [h']
  change radius n≤|(u.val:ℝ)/(2:ℝ)^n-(v.val:ℝ)/(2:ℝ)^n|
  rw [← sub_div,abs_div,abs_of_pos hN]
  unfold radius
  rw [one_div,inv_pow,← one_div]
  exact div_le_div_of_nonneg_right hdiff hN.le

/-- It costs less than half an edge to reach at most one glued base
position, hence at most one bit can change within such a small ball. -/
def nearBit (n : ℕ) (x : RealPosition) (j : BranchBit n) : Prop :=
  ∃ y∈wormholeSet n j, |x.val-y.val| < radius n/2

theorem nearBit_unique (n : ℕ) (x : RealPosition) {j k : BranchBit n}
    (hj : nearBit n x j) (hk : nearBit n x k) : j=k := by
  obtain ⟨y,hy,hdy⟩ := hj
  obtain ⟨z,hz,hdz⟩ := hk
  by_cases he : y=z
  · exact wormholeSet_unique hy (he.symm ▸ hz)
  · obtain ⟨a,_,rfl⟩ := hy
    obtain ⟨b,_,rfl⟩ := hz
    have hab : a≠b := fun h => he (congrArg dyadicPoint h)
    have hsep := dyadic_separation hab
    have htri := abs_sub_le (dyadicPoint a).val x.val (dyadicPoint b).val
    rw [abs_sub_comm (dyadicPoint a).val x.val] at htri
    linarith only [hsep,htri,hdy,hdz]

theorem nearBit_of_dist (n : ℕ) {p q : Point n} {r : ℝ}
    (h : dist p q<r) (hr : r≤radius n/2) (j : BranchBit n)
    (hj : (pointRaw p).2 j≠(pointRaw q).2 j) : nearBit n (pointRaw p).1 j := by
  obtain ⟨a,hroute,ha⟩ := exists_route_lt (show routeDistance (pointRaw p) (pointRaw q)<r from h)
  obtain ⟨x,hx,hxa⟩ := hroute.changedBit_witness j hj
  exact ⟨x,hx,hxa.trans_lt (ha.trans_le hr)⟩

lemma levelBall_subset_twoSheets (n : ℕ) (p : Point n) {r : ℝ} (hr : r≤radius n/2) :
    ∃ s t : Sheet n,
      Metric.ball p r ⊆ (fun y => pointAt y s) '' Metric.ball (baseCoordinate p) r ∪
        (fun y => pointAt y t) '' Metric.ball (baseCoordinate p) r := by
  classical
  let x := (pointRaw p).1
  let s := (pointRaw p).2
  have hbase (q : Point n) (hq : q∈Metric.ball p r) :
      (pointRaw q).1∈Metric.ball (baseCoordinate p) r :=
    (baseCoordinate_dist_le q p).trans_lt hq
  by_cases hbit : ∃ j : BranchBit n, nearBit n x j
  · obtain ⟨j,hj⟩ := hbit
    let t := Function.update s j (!(s j))
    refine ⟨s,t,?_⟩
    intro q hq
    have hd : dist p q<r := by rw [dist_comm]; exact hq
    have hsame (i : BranchBit n) (hi : i≠j) : s i=(pointRaw q).2 i := by
      by_contra! hne
      exact hi (nearBit_unique n x (nearBit_of_dist n hd hr i hne) hj)
    have hnorm := pointAt_pointRaw q
    by_cases he : s j=(pointRaw q).2 j
    · have heq : s=(pointRaw q).2 := by
        funext i
        by_cases hi : i=j
        · subst i; exact he
        · exact hsame i hi
      exact Or.inl ⟨(pointRaw q).1,hbase q hq,heq.symm ▸ hnorm⟩
    · have heq : t=(pointRaw q).2 := by
        funext i
        by_cases hi : i=j
        · subst i
          rw [show t j= !(s j) from Function.update_self _ _ _]
          revert he
          cases s j <;> cases (pointRaw q).2 j <;> simp
        · rw [show t i=s i from Function.update_of_ne hi _ _]
          exact hsame i hi
      exact Or.inr ⟨(pointRaw q).1,hbase q hq,heq.symm ▸ hnorm⟩
  · refine ⟨s,s,?_⟩
    intro q hq
    have hd : dist p q<r := by rw [dist_comm]; exact hq
    have heq : s=(pointRaw q).2 := by
      funext j
      by_contra! hne
      exact hbit ⟨j,nearBit_of_dist n hd hr j hne⟩
    exact Or.inl ⟨(pointRaw q).1,hbase q hq,heq.symm ▸ pointAt_pointRaw q⟩

theorem intervalLaw_ball_le (x : RealPosition) (r : ℝ) :
    intervalLaw (Metric.ball x r)≤ENNReal.ofReal (2*r) := by
  rw [intervalLaw_apply,← Real.volume_ball x.val r]
  apply measure_mono
  rintro _ ⟨y,hy,rfl⟩
  exact hy

theorem levelLaw_smallBall_le (n : ℕ) (p : Point n) {r : ℝ} (hr : r≤radius n/2) :
    levelLaw n (Metric.ball p r) ≤ 2*ENNReal.ofReal (2*r)*(1/2:ℝ≥0∞)^n.sqrt := by
  obtain ⟨s,t,hst⟩ := levelBall_subset_twoSheets n p hr
  apply (measure_mono hst).trans
  refine measure_union_le _ _ |>.trans ?_
  rw [levelLaw_sheet_density n s Metric.isOpen_ball.measurableSet,
    levelLaw_sheet_density n t Metric.isOpen_ball.measurableSet,
    ← two_mul,← mul_assoc]
  gcongr
  exact intervalLaw_ball_le _ _

theorem limitLaw_smallBall_le (n : ℕ) (p : TowerLimit) {r : ℝ} (hr : r≤radius n/2) :
    limitLaw (Metric.ball p r) ≤ 2*ENNReal.ofReal (2*r)*(1/2:ℝ≥0∞)^n.sqrt := by
  have hsub : Metric.ball p r ⊆ project n ⁻¹' Metric.ball (project n p) r :=
    fun q hq => (project_dist_le n q p).trans_lt hq
  apply (measure_mono hsub).trans
  rw [← Measure.map_apply (project_measurable n) Metric.isOpen_ball.measurableSet, limitLaw_map_project]
  exact levelLaw_smallBall_le n _ hr

#print axioms nearBit_unique
#print axioms limitLaw_smallBall_le

end
end SparseBranching
