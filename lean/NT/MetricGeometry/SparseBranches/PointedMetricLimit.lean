import NT.MetricGeometry.SparseBranches.PointedLimitLabels
import NT.MetricGeometry.SparseBranches.BranchLimitEmbeddings

open Set Filter
open scoped Topology
namespace SparseBranching
noncomputable section

/-- The finite mesh labels at one chosen radius. The same labels
name the source nets at every scale and points of the limiting metric. -/
def meshLabel {p : TowerLimit} {N : SquareNets p} (R K : ℕ) (i : Fin (N.size R K+1)) :
    NetLabel N := some ⟨R,K,i⟩

lemma fine_mesh_choice {δ : ℝ} (hδ : 0<δ) :
    ∃ K : ℕ, (3:ℝ)/((K:ℝ)+1)<δ := by
  obtain ⟨K,hK⟩ := exists_nat_gt (3/δ)
  have hk : (0:ℝ)<(K:ℝ)+1 := by positivity
  refine ⟨K,(div_lt_iff₀ hk).mpr ?_⟩
  have h := (div_lt_iff₀ hδ).mp hK
  nlinarith only [h,hδ]

lemma limitBall_mesh {p : TowerLimit} {N : SquareNets p} (L : SquareDistanceLimit N)
    (R K : ℕ) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1/8) (hK : (3:ℝ)/((K:ℝ)+1)<δ)
    (y : SquareMetricLimit L) (hy : y∈Metric.ball (limitOrigin L) (R:ℝ)) :
    ∃ j : Fin (N.size (R+1) K+1),
      dist y (limitLabel L (meshLabel (R+1) K j))<2*δ ∧
      dist (limitLabel L (meshLabel (R+1) K j)) (limitOrigin L)≤(R:ℝ)+1/2 := by
  obtain ⟨a,ha⟩ := (limitLabel_dense L).exists_dist_lt y hδ
  have hy' : dist y (limitOrigin L)<(R:ℝ) := hy
  have ht := dist_triangle (limitLabel L a) y (limitOrigin L)
  rw [dist_comm (limitLabel L a) y] at ht
  have haR : dist (limitLabel L a) (limitLabel L none)<((R+1:ℕ):ℝ) := by
    change dist (limitLabel L a) (limitOrigin L)<_
    push_cast
    linarith only [ht,hy',ha,hδ']
  have ain : ∀ᶠ k in atTop,
      scaledDist (L.subseq k) (labelPoint N (L.subseq k) a) p<((R+1:ℕ):ℝ) :=
    (labelDistance_tendsto L a none).eventually (gt_mem_nhds haR)
  have hh : ∃ᶠ k in atTop, ∃ j : Fin (N.size (R+1) K+1),
      labelDistance N (L.subseq k) a (meshLabel (R+1) K j)≤δ := by
    apply Eventually.frequently
    filter_upwards [ain] with k hk
    obtain ⟨j,hj⟩ := N.cover (L.subseq k) (R+1) K _ hk.le
    exact ⟨j,hj.le.trans hK.le⟩
  obtain ⟨j,hj⟩ := frequently_exists.mp hh
  have hlim : dist (limitLabel L a) (limitLabel L (meshLabel (R+1) K j))≤δ :=
    le_of_tendsto_of_tendsto_of_frequently (labelDistance_tendsto L a _) tendsto_const_nhds hj
  have htri := dist_triangle y (limitLabel L a) (limitLabel L (meshLabel (R+1) K j))
  have hd : dist y (limitLabel L (meshLabel (R+1) K j))<2*δ := by
    linarith only [htri,ha,hlim]
  have hb := dist_triangle (limitLabel L (meshLabel (R+1) K j)) y (limitOrigin L)
  rw [dist_comm (limitLabel L (meshLabel (R+1) K j)) y] at hb
  exact ⟨j,hd,by linarith only [hb,hy',hd,hδ']⟩

def SquareRescaling (_ : ℕ) := TowerLimit

def rescalePoint (k : ℕ) (p : TowerLimit) : SquareRescaling k := p

def unscalePoint {k : ℕ} (p : SquareRescaling k) : TowerLimit := p

instance squareRescaling_metric (k : ℕ) : MetricSpace (SquareRescaling k) where
  dist x y := scaledDist k (unscalePoint x) (unscalePoint y)
  dist_self _ := by simp [scaledDist]
  dist_comm x y := scaledDist_comm k (unscalePoint x) (unscalePoint y)
  dist_triangle x y z := scaledDist_triangle k (unscalePoint x) (unscalePoint y) (unscalePoint z)
  eq_of_dist_eq_zero {x y} h := by
    have hh : dist (unscalePoint x) (unscalePoint y)=0 :=
      (div_eq_zero_iff.mp h).resolve_right (radius_pos _).ne'
    have he : unscalePoint x=unscalePoint y := dist_eq_zero.mp hh
    exact he

/-- Common metric embeddings with matching bounded balls and with
the original and limiting basepoints also within the error. -/
def HasAnchoredSquareEmbeddings {Y : Type} [MetricSpace Y]
    (p : TowerLimit) (o : Y) (m : ℕ → ℕ) : Prop :=
  ∀ (R : ℕ) (ε : ℝ), 0<ε → ∀ᶠ k in atTop,
    ∃ Z : Type, ∃ d : MetricSpace Z, letI := d
      ∃ (i : TowerLimit → Z) (j : Y → Z), Isometry j ∧
        (∀ x y : TowerLimit, dist (i x) (i y)=dist x y/radius ((m k)^2)) ∧
        dist (i p) (j o)<ε ∧
        (∀ x∈Metric.ball p (((R+1:ℕ):ℝ)*radius ((m k)^2)),
          ∃ y : Y, dist (i x) (j y)<ε) ∧
        ∀ y∈Metric.ball o (R:ℝ), ∃ x∈Metric.ball p (((R+1:ℕ):ℝ)*radius ((m k)^2)),
          dist (j y) (i x)<ε

theorem HasAnchoredSquareEmbeddings.common {Y : Type} [MetricSpace Y] {p : TowerLimit}
    {o : Y} {m : ℕ→ℕ} (h : HasAnchoredSquareEmbeddings p o m) :
    HasSquareCommonEmbeddings p o m := by
  intro R ε hε
  filter_upwards [h R ε hε] with k hk
  obtain ⟨Z,d,H⟩ := hk
  letI := d
  obtain ⟨i,j,hj,hi,_,hf,hb⟩ := H
  exact ⟨Z,d,i,j,hj,hi,hf,hb⟩

/-- A single complete pointed metric space is approximated by the
cofinal square rescalings. The same limit origin is used at every
radius. Common ambient metrics are built by gluing along a finite net. -/
theorem squareMetricLimit_anchoredEmbeddings {p : TowerLimit} {N : SquareNets p}
    (L : SquareDistanceLimit N) : HasAnchoredSquareEmbeddings p (limitOrigin L) L.subseq := by
  intro R ε hε
  let δ := min (ε/8) (1/8)
  have hδ : 0<δ := lt_min (by linarith) (by norm_num)
  have hδε : δ≤ε/8 := min_le_left _ _
  have hδ₀ : δ≤1/8 := min_le_right _ _
  obtain ⟨K,hK⟩ := fine_mesh_choice hδ
  let F := Option (Fin (N.size (R+1) K+1))
  let labs (j : F) : NetLabel N := j.map (fun a => ⟨R+1,K,a⟩)
  let u (j : F) := limitLabel L (labs j)
  have hpairs : ∀ᶠ k in atTop, ∀ a b : F,
      |labelDistance N (L.subseq k) (labs a) (labs b)-dist (u a) (u b)|<δ := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    exact (Metric.tendsto_nhds.mp (labelDistance_tendsto L (labs a) (labs b))) δ hδ
  have hrad : ∀ᶠ k in atTop, ∀ a : F,
      |labelDistance N (L.subseq k) (labs a) none-dist (u a) (limitOrigin L)|<δ := by
    refine eventually_all.mpr fun a => ?_
    exact (Metric.tendsto_nhds.mp (labelDistance_tendsto L (labs a) none)) δ hδ
  filter_upwards [hpairs,hrad] with k hpair hrad
  let A := SquareRescaling (L.subseq k)
  let v (a : F) : A := rescalePoint (L.subseq k) (labelPoint N (L.subseq k) (labs a))
  let Z := A ⊕ SquareMetricLimit L
  let d : MetricSpace Z := Metric.glueMetricApprox v u δ hδ fun a b => (hpair a b).le.trans (by linarith)
  letI := d
  let i (x : TowerLimit) : Z := Sum.inl (rescalePoint (L.subseq k) x)
  let j (y : SquareMetricLimit L) : Z := Sum.inr y
  have hGlue (a : F) : dist (i (labelPoint N (L.subseq k) (labs a))) (j (u a))=δ :=
    Metric.glueDist_glued_points v u δ a
  refine ⟨Z,d,i,j,Isometry.of_dist_eq (fun _ _ => rfl),fun _ _ => rfl,?_,?_,?_⟩
  · have h := hGlue none
    change dist (i p) (j (limitOrigin L))=δ at h
    rw [h]
    linarith only [hδε,hε]
  · intro x hx
    have h : scaledDist (L.subseq k) x p≤(R+1:ℕ) :=
      (div_le_iff₀ (radius_pos _)).mpr hx.le
    obtain ⟨a,ha⟩ := N.cover (L.subseq k) (R+1) K x h
    refine ⟨u (some a),?_⟩
    have hh := dist_triangle (i x) (i (labelPoint N (L.subseq k) (labs (some a)))) (j (u (some a)))
    rw [hGlue] at hh
    change dist (i x) (j (u (some a)))≤scaledDist (L.subseq k) x (N.point (L.subseq k) (R+1) K a)+δ at hh
    linarith only [hh,ha,hK,hδε,hε]
  · intro y hy
    obtain ⟨a,ha,haR⟩ := limitBall_mesh L R K hδ hδ₀ hK y hy
    let a' : F := some a
    let x := labelPoint N (L.subseq k) (labs a')
    have hx : x∈Metric.ball p (((R+1:ℕ):ℝ)*radius ((L.subseq k)^2)) := by
      have hr := (abs_lt.mp (hrad a')).2
      change scaledDist (L.subseq k) x p-dist (u a') (limitOrigin L)<δ at hr
      change dist x p<_
      apply (div_lt_iff₀ (radius_pos _)).mp
      change scaledDist (L.subseq k) x p<_
      change dist (u a') (limitOrigin L)≤_ at haR
      push_cast
      linarith only [hr,haR,hδ₀]
    refine ⟨x,hx,?_⟩
    have ht := dist_triangle (j y) (j (u a')) (i x)
    rw [dist_comm (j (u a')) (i x),hGlue] at ht
    change dist (j y) (i x)≤dist y (u a')+δ at ht
    change dist y (u a')<2*δ at ha
    linarith only [ht,ha,hδε,hε]

theorem squareMetricLimit_proper {p : TowerLimit} {N : SquareNets p} (L : SquareDistanceLimit N) :
    ProperSpace (SquareMetricLimit L) := by
  constructor
  intro x r
  apply isCompact_iff_totallyBounded_isComplete.mpr
  refine ⟨Metric.totallyBounded_iff.mpr ?_,Metric.isClosed_closedBall.isComplete⟩
  intro ε hε
  let δ := min (ε/4) (1/8)
  have hδ : 0<δ := lt_min (by linarith) (by norm_num)
  have hδε : δ≤ε/4 := min_le_left _ _
  have hδ₀ : δ≤1/8 := min_le_right _ _
  obtain ⟨K,hK⟩ := fine_mesh_choice hδ
  obtain ⟨R,hR⟩ := exists_nat_gt (r+dist x (limitOrigin L))
  let f (a : Fin (N.size (R+1) K+1)) := limitLabel L (meshLabel (R+1) K a)
  refine ⟨range f,finite_range _,?_⟩
  intro y hy
  have hd : dist y x≤r := hy
  have h : y∈Metric.ball (limitOrigin L) (R:ℝ) :=
    ((dist_triangle y x (limitOrigin L)).trans (add_le_add_left hd _)).trans_lt hR
  obtain ⟨a,ha,_⟩ := limitBall_mesh L R K hδ hδ₀ hK y h
  have ha' : y∈Metric.ball (f a) ε := by
    change dist y (f a)<_
    change dist y (f a)<2*δ at ha
    linarith only [ha,hδε,hε]
  exact mem_iUnion.mpr ⟨f a,mem_iUnion.mpr ⟨⟨a,rfl⟩,ha'⟩⟩

/-- Every basepoint has a proper, coherently pointed metric square
limit; this does not assert convergence of the reference measures. -/
theorem exists_pointed_square_metric_limit (p : TowerLimit) :
    ∃ Y : Type, ∃ d : MetricSpace Y, letI := d
      ∃ o : Y, ∃ m : ℕ → ℕ, StrictMono m ∧ ProperSpace Y ∧ HasAnchoredSquareEmbeddings p o m := by
  obtain ⟨N⟩ := squareNets_exist p
  obtain ⟨L⟩ := squareDistanceLimit_exists N
  exact ⟨SquareMetricLimit L,inferInstance,limitOrigin L,L.subseq,L.mono,
    squareMetricLimit_proper L,squareMetricLimit_anchoredEmbeddings L⟩

/-- The actual pointed metric limit cannot be isometric to a
finite-dimensional real normed space. -/
theorem exists_non_normed_pointed_square_metric_limit (p : TowerLimit) :
    ∃ Y : Type, ∃ d : MetricSpace Y, letI := d
      ∃ o : Y, ∃ m : ℕ → ℕ, StrictMono m ∧ ProperSpace Y ∧ HasAnchoredSquareEmbeddings p o m ∧
        ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
          IsEmpty (Y ≃ᵢ E) := by
  obtain ⟨Y,d,hY⟩ := exists_pointed_square_metric_limit p
  letI := d
  obtain ⟨o,m,hm,hproper,ha⟩ := hY
  refine ⟨Y,d,o,m,hm,hproper,ha,?_⟩
  intro E _ _ _
  exact ⟨fun e => noSquareApprox_finite_normed hm.tendsto_atTop
    (squareApprox_isometry (squareApprox_of_commonEmbeddings ha.common) e)⟩

#print axioms limitBall_mesh
#print axioms exists_pointed_square_metric_limit
#print axioms exists_non_normed_pointed_square_metric_limit

end
end SparseBranching
