import NT.MetricGeometry.SparseBranches.ArclengthCompact

open Set Filter Finset
open scoped Topology BigOperators
namespace SparseBranching
noncomputable section

/-- The compact topological inverse limit, before equipping its
compatible threads with the increasing limit distance. -/
abbrev ThreadData :=
  {x : (n : ℕ)→Point n // ∀ n, arclengthFold n (x (n+1))=x n}

theorem threadData_closed :
    IsClosed {x : (n : ℕ)→Point n | ∀ n,arclengthFold n (x (n+1))=x n} := by
  have he : {x : (n : ℕ)→Point n | ∀ n,arclengthFold n (x (n+1))=x n} =
      ⋂ n,{x : (n : ℕ)→Point n | arclengthFold n (x (n+1))=x n} := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iInter]
  rw [he]
  exact isClosed_iInter fun n =>
    isClosed_eq ((arclengthFold_lipschitz n).continuous.comp (continuous_apply (n+1)))
      (continuous_apply n)

instance threadData_compact : CompactSpace ThreadData := by
  exact isCompact_iff_compactSpace.mp threadData_closed.isCompact

def fromLevelZero (p : Point 0) : (n : ℕ)→Point n
  | 0 => p
  | n+1 => arclengthSection n (fromLevelZero p n)

def fromLevelZeroThread (p : Point 0) : ThreadData :=
  ⟨fromLevelZero p,fun n => arclengthFold_section n (fromLevelZero p n)⟩

instance threadData_nonempty : Nonempty ThreadData :=
  ⟨fromLevelZeroThread (pointAt ⟨0,by norm_num⟩ (fun _ => false))⟩

def coordDistance (x y : ThreadData) (n : ℕ) : ℝ := dist (x.val n) (y.val n)

theorem coordDistance_step (x y : ThreadData) (n : ℕ) :
    coordDistance x y n≤coordDistance x y (n+1) := by
  unfold coordDistance
  have h := arclengthFold_dist_le n (x.val (n+1)) (y.val (n+1))
  rwa [x.property n,y.property n] at h

theorem coordDistance_mono (x y : ThreadData) : Monotone (coordDistance x y) :=
  monotone_nat_of_le_succ (coordDistance_step x y)

theorem coordDistance_step_upper (x y : ThreadData) (n : ℕ) :
    coordDistance x y (n+1)≤coordDistance x y n+fiberBudget n := by
  unfold coordDistance
  have h := arclengthFold_distortion n (x.val (n+1)) (y.val (n+1))
  rwa [x.property n,y.property n] at h

theorem coordDistance_tail (x y : ThreadData) (n k : ℕ) :
    coordDistance x y (n+k)≤coordDistance x y n+distortionBudget n := by
  have h (k : ℕ) :
      coordDistance x y (n+k)≤coordDistance x y n+
        ∑ j∈Finset.range k,distortionTerm n j := by
    induction k with
    | zero => simp
    | succ k hk =>
      calc
        _ ≤ coordDistance x y (n+k)+distortionTerm n k := coordDistance_step_upper x y (n+k)
        _ ≤ (coordDistance x y n+∑ j∈Finset.range k,distortionTerm n j)+distortionTerm n k :=
          add_le_add hk le_rfl
        _ = _ := by rw [Finset.sum_range_succ,add_assoc]
  exact (h k).trans (add_le_add le_rfl
    ((distortionTerm_summable n).sum_le_tsum (Finset.range k) (fun j _=>distortionTerm_nonneg n j)))

lemma distortionBudget_nonneg (n : ℕ) : 0≤distortionBudget n :=
  tsum_nonneg (distortionTerm_nonneg n)

lemma coordDistance_range_bddAbove (x y : ThreadData) :
    BddAbove (Set.range (coordDistance x y)) := by
  refine ⟨coordDistance x y 0+distortionBudget 0,?_⟩
  rintro z ⟨n,rfl⟩
  simpa only [Nat.zero_add] using coordDistance_tail x y 0 n

def limitDist (x y : ThreadData) : ℝ := sSup (Set.range (coordDistance x y))

theorem coordDistance_le_limitDist (x y : ThreadData) (n : ℕ) :
    coordDistance x y n≤limitDist x y :=
  le_csSup (coordDistance_range_bddAbove x y) ⟨n,rfl⟩

theorem limitDist_le_coordDistance_add (x y : ThreadData) (n : ℕ) :
    limitDist x y≤coordDistance x y n+distortionBudget n := by
  apply csSup_le (Set.range_nonempty _)
  rintro z ⟨m,rfl⟩
  by_cases h : m≤n
  · exact (coordDistance_mono x y h).trans (le_add_of_nonneg_right (distortionBudget_nonneg n))
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    exact coordDistance_tail x y n k

theorem limitDist_self (x : ThreadData) : limitDist x x=0 := by
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro z ⟨n,rfl⟩
    simp [coordDistance]
  · exact (dist_nonneg : 0≤dist (x.val 0) (x.val 0)).trans (coordDistance_le_limitDist x x 0)

theorem limitDist_comm (x y : ThreadData) : limitDist x y=limitDist y x := by
  unfold limitDist
  apply congrArg sSup
  ext z
  constructor <;> rintro ⟨n,rfl⟩ <;>
    exact ⟨n,dist_comm _ _⟩

theorem limitDist_triangle (x y z : ThreadData) :
    limitDist x z≤limitDist x y+limitDist y z := by
  apply csSup_le (Set.range_nonempty _)
  rintro v ⟨n,rfl⟩
  exact (dist_triangle _ (y.val n) _).trans
    (add_le_add (coordDistance_le_limitDist x y n) (coordDistance_le_limitDist y z n))

theorem limitDist_separates {x y : ThreadData} (h : limitDist x y=0) : x=y := by
  apply Subtype.ext
  funext n
  apply eq_of_dist_eq_zero
  exact le_antisymm ((coordDistance_le_limitDist x y n).trans_eq h) dist_nonneg

/-- The increasing-distance metric on the actual compatible threads. -/
def TowerLimit := ThreadData

def limitThread (p : TowerLimit) : ThreadData := p

def ofThread (p : ThreadData) : TowerLimit := p

instance towerLimit_metric : MetricSpace TowerLimit where
  dist x y := limitDist (limitThread x) (limitThread y)
  dist_self x := limitDist_self (limitThread x)
  dist_comm x y := limitDist_comm (limitThread x) (limitThread y)
  dist_triangle x y z := limitDist_triangle (limitThread x) (limitThread y) (limitThread z)
  eq_of_dist_eq_zero := limitDist_separates

def project (n : ℕ) (x : TowerLimit) : Point n := (limitThread x).val n

theorem project_fold (n : ℕ) (x : TowerLimit) :
    arclengthFold n (project (n+1) x)=project n x := (limitThread x).property n

theorem project_dist_le (n : ℕ) (x y : TowerLimit) :
    dist (project n x) (project n y)≤dist x y :=
  coordDistance_le_limitDist _ _ _

theorem project_dist_error (n : ℕ) (x y : TowerLimit) :
    dist x y≤dist (project n x) (project n y)+distortionBudget n :=
  limitDist_le_coordDistance_add _ _ _

theorem distortionBudget_tendsto_zero : Tendsto distortionBudget atTop (𝓝 0) := by
  have hr : Tendsto radius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero distortionBudget_nonneg distortionBudget_le ?_
  simpa only [mul_zero] using (tendsto_const_nhds (x:=(2:ℝ))).mul hr

theorem continuous_ofThread : Continuous ofThread := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (distortionBudget_tendsto_zero.eventually
    (gt_mem_nhds (show 0<ε/2 by positivity))).exists
  have hc : Continuous (fun p : ThreadData => p.val n) :=
    (continuous_apply n).comp continuous_subtype_val
  have hh : ∀ᶠ y in 𝓝 x, dist (y.val n) (x.val n)<ε/2 :=
    Metric.tendsto_nhds.mp hc.continuousAt (ε/2) (by positivity)
  filter_upwards [hh] with y hy
  exact (project_dist_error n (ofThread y) (ofThread x)).trans_lt (by
    change dist (y.val n) (x.val n)+distortionBudget n<ε
    linarith only [hy,hn])

/-- The compact product topology controls the limit distance through
one sufficiently fine coordinate and the summable distortion tail. -/
instance towerLimit_compact : CompactSpace TowerLimit := by
  apply isCompact_univ_iff.mp
  have h : (Set.univ : Set TowerLimit)=ofThread '' (Set.univ : Set ThreadData) := by
    ext x
    exact ⟨fun _=>⟨limitThread x,Set.mem_univ _,rfl⟩,fun _=>Set.mem_univ _⟩
  rw [h]
  exact isCompact_univ.image continuous_ofThread

instance towerLimit_nonempty : Nonempty TowerLimit :=
  ⟨ofThread (Classical.choice threadData_nonempty)⟩

#print axioms project_dist_error
#print axioms towerLimit_compact
end
end SparseBranching
