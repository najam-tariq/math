import NT.MetricGeometry.SparseBranches.BranchLimitObstruction

open Set Filter
namespace SparseBranching
noncomputable section
universe u

/-- Common metric embeddings of the square rescalings and a model,
with matching bounded balls. Source points in the ball of radius
R+1 can be matched anywhere in the model, while model points in the
ball of radius R must be matched inside that source ball. -/
def HasSquareCommonEmbeddings {Y : Type u} [MetricSpace Y]
    (p : TowerLimit) (o : Y) (m : ℕ → ℕ) : Prop :=
  ∀ (R : ℕ) (ε : ℝ), 0<ε → ∀ᶠ k in atTop,
    ∃ Z : Type u, ∃ d : MetricSpace Z, letI := d
      ∃ (i : TowerLimit → Z) (j : Y → Z), Isometry j ∧
        (∀ x y : TowerLimit, dist (i x) (i y)=dist x y/radius ((m k)^2)) ∧
        (∀ x∈Metric.ball p (((R+1:ℕ):ℝ)*radius ((m k)^2)),
          ∃ y : Y, dist (i x) (j y)<ε) ∧
        ∀ y∈Metric.ball o (R:ℝ), ∃ x∈Metric.ball p (((R+1:ℕ):ℝ)*radius ((m k)^2)),
          dist (j y) (i x)<ε

theorem squareApprox_of_commonEmbeddings {Y : Type u} [MetricSpace Y]
    {p : TowerLimit} {o : Y} {m : ℕ→ℕ} (h : HasSquareCommonEmbeddings p o m) :
    HasSquareBallApproximations p o m := by
  classical
  intro R ε hε
  filter_upwards [h R (ε/3) (by linarith)] with k hk
  obtain ⟨Z,d,hs⟩ := hk
  letI : MetricSpace Z := d
  obtain ⟨i,j,hj,hi,hf,hb⟩ := hs
  let B := Metric.ball p (((R+1:ℕ):ℝ)*radius ((m k)^2))
  let f (x : TowerLimit) : Y := if hx : x∈B then Classical.choose (hf x hx) else o
  have hclose (x : TowerLimit) (hx : x∈B) : dist (i x) (j (f x))<ε/3 := by
    rw [show f x=Classical.choose (hf x hx) by simp only [f,dif_pos hx]]
    exact Classical.choose_spec (hf x hx)
  refine ⟨f,?_,?_⟩
  · intro x hx y hy
    have hx' := hclose x hx
    have hy' := hclose y hy
    have h₁ := dist_triangle4 (j (f x)) (i x) (i y) (j (f y))
    have h₂ := dist_triangle4 (i x) (j (f x)) (j (f y)) (i y)
    rw [dist_comm (j (f x)) (i x),hi,hj.dist_eq] at h₁
    rw [dist_comm (j (f y)) (i y),hi,hj.dist_eq] at h₂
    exact abs_le.mpr ⟨by linarith only [h₁,h₂,hx',hy',hε],by linarith only [h₁,h₂,hx',hy',hε]⟩
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := hb y hy
    refine ⟨x,hx,?_⟩
    have htri := dist_triangle (j y) (i x) (j (f x))
    rw [hj.dist_eq] at htri
    have hxf := hclose x hx
    linarith only [htri,hxy,hxf,hε]

theorem noSquareCommonEmbeddings_normed {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {p : TowerLimit} {o : E} {m : ℕ→ℕ}
    (hm : Tendsto m atTop atTop) (h : HasSquareCommonEmbeddings p o m) : False :=
  noSquareApprox_finite_normed hm (squareApprox_of_commonEmbeddings h)

#print axioms squareApprox_of_commonEmbeddings
#print axioms noSquareCommonEmbeddings_normed

end
end SparseBranching
