/- Frozen reference for family 004. Keep separate from the candidate import graph. -/
import NT.Geometry.VisualDensity.Spanning
import NT.Geometry.VisualDensity.Size

open Real Set Filter MeasureTheory CategoryTheory Limits

open scoped Topology ENNReal

namespace GromovVisual
noncomputable section

theorem a_pos {b : ℝ} (hb : 0 < b) (hi : IntegrableOn (speed b) (Ioi b)) : 0 < a b := by
  have hAE : 0 ≤ᵐ[volume.restrict (Ioi b)] speed b :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht =>
      (speed_pos hb ht).le)
  apply (integral_pos_iff_support_of_nonneg_ae hAE hi).mpr
  have hs : Ioi b ⊆ Function.support (speed b) := fun t ht => (speed_pos hb ht).ne'
  have hvol := measure_mono (μ := volume.restrict (Ioi b)) hs
  rw [Measure.restrict_apply measurableSet_Ioi,inter_self, Real.volume_Ioi] at hvol
  exact ENNReal.zero_lt_top.trans_le hvol

/-- A metric comparison at fixed Fermi radius and angle. The
right-hand side is the length of the segment with only z varying. -/
def FermiMetricBound (dist : Vec → Vec → ℝ) : Prop :=
  ∀ r u v θ, dist (X r u θ) (X r v θ) ≤ cosh r*|u-v|

/-- Uniform comparison of each end with its limiting plane, using
the same radius and angle, in both directions. -/
def EndCloseness (dist : Vec → Vec → ℝ) (b : ℝ) : Prop :=
  ∀ ε>0, ∀ᶠ r : ℝ in atTop, ∀ θ : ℝ,
    dist (X r (height b r) θ) (X r 0 θ) < ε ∧
    dist (X r (-(2*a b)-height b r) θ) (X r (-(2*a b)) θ) < ε

theorem ends_close {dist : Vec → Vec → ℝ} (hF : FermiMetricBound dist)
    {b : ℝ} (hb : 0 < b) (hi : IntegrableOn (speed b) (Ioi b)) :
    EndCloseness dist b := by
  intro ε hε
  filter_upwards [(scaled_tail_tends_zero hb hi).eventually_lt_const hε,
    eventually_gt_atTop b] with r hR hr θ
  have hs : 0 ≤ tail b r := (tail_pos hb hr hi).le
  have h1 : |height b r - 0| = tail b r := by simp [height,abs_of_nonneg hs]
  have h2 : |(-(2*a b)-height b r)-(-(2*a b))| = tail b r := by
    rw [show (-(2*a b)-height b r)-(-(2*a b))= tail b r by simp [height]]
    exact abs_of_nonneg hs
  exact ⟨((hF _ _ _ _).trans_eq (congrArg (cosh r * ·) h1)).trans_lt hR,
    ((hF _ _ _ _).trans_eq (congrArg (cosh r * ·) h2)).trans_lt hR⟩

/-- The geometric context: H³ in the hyperboloid, its projective
compactification, hyperbolic area, and lengths in the unit tangent sphere.
The parameters are classical differential-geometric facts, not the
counterexample inequalities or its homological conclusion. -/
structure Geometry where
  area : Measure Vec
  angularLength : Vec → Measure Vec
  distH : Vec → Vec → ℝ
  fermi : FermiMetricBound distH
  minimalSurface : Set Vec → Prop
  smoothClosedIdeal : Set Vec → Prop
  asymptoticCone : Set Vec → Set Vec → Prop
  idealBoundary : Set Vec → Set Vec
  catenoid_profile : ∀ b>0, IntegrableOn (speed b) (Ioi b)
  catenoid_minimal : ∀ b>0, IsClosed (catenoid b) ∧ minimalSurface (catenoid b)
  central_plane : IsClosed (plane (N 0)) ∧ minimalSurface (plane (N 0))
  reflection : ∀ L≥0, ∀ S, IsClosed S → minimalSurface S →
    IsClosed (J (E L) '' S) ∧ minimalSurface (J (E L) '' S)
  finite_union : ∀ S T, minimalSurface S → minimalSurface T → minimalSurface (S ∪ T)
  catenoid_boundary : ∀ b>0,
    idealBoundary (catenoid b) = idealCircle (N 0) ∪ idealCircle (N (-(2*a b)))
  plane_boundary : idealBoundary (plane (N 0)) = idealCircle (N 0)
  ideal_reflection : ∀ L≥0, ∀ S, idealBoundary (J (E L) '' S) = J (E L) '' idealBoundary S
  ideal_union : ∀ S T, idealBoundary (S ∪ T) = idealBoundary S ∪ idealBoundary T
  ideal_smooth : ∀ n₀ n₁ n₂, dot n₀ n₀=1 → dot n₁ n₁=1 → dot n₂ n₂=1 →
    Disjoint (idealCircle n₀) (idealCircle n₁) → Disjoint (idealCircle n₀) (idealCircle n₂) →
    Disjoint (idealCircle n₁) (idealCircle n₂) →
    smoothClosedIdeal ((idealCircle n₀ ∪ idealCircle n₁) ∪ idealCircle n₂)
  cone_from_parallel_ends : ∀ b>0, ∀ L≥0, EndCloseness distH b →
    asymptoticCone (W b L) (V b L)
  charts : ∀ b>0, ∀ L>0, 1/cosh (2*a b) < slope L → SpanningCharts b L
  catenoid_density : ∀ b>0, ∀ w ∈ catenoid b, LocalDensity area (catenoid b) w 1
  mirror_density : ∀ b>0, ∀ L≥0, ∀ w ∈ mirrorCat b L, LocalDensity area (mirrorCat b L) w 1
  local_finiteness : ∀ b>0, ∀ L≥0, ∀ w ∈ H3,
    ∀ᶠ R : ℝ in 𝓝[>] 0,
      area (catenoid b ∩ hball w R) ≠ ∞ ∧ area (mirrorCat b L ∩ hball w R) ≠ ∞
  transverse_null : ∀ b>0, ∀ L≥0, ∀ r>b, ∀ θ,
    let z := height b r
    let w := X r z θ
    dot w (E L)=0 →
    J (E L) (Xθ r θ) ∉ tangentSpan (meridian r z θ (speed b r)) (Xθ r θ) →
    ∀ᶠ R : ℝ in 𝓝[>] 0, area (catenoid b ∩ mirrorCat b L ∩ hball w R)=0
  round_circle : ∀ w ∈ H3, ∀ n, dot n n=1 →
    MeasurableSet (view w (idealCircle n)) ∧
    angularLength w (view w (idealCircle n)) ≠ ∞ ∧
    Visual (angularLength w) w (idealCircle n) = visualRadius w n

theorem Geometry.boundary_eq (G : Geometry) {b L : ℝ} (hb : 0 < b) (hL : 0 ≤ L) :
    G.idealBoundary (W b L) = V b L := by
  rw [W,mirrorCat,G.ideal_union,G.ideal_union,G.ideal_reflection L hL,
    G.catenoid_boundary b hb,G.plane_boundary,Set.image_union,reflected_ideal hL,reflected_ideal hL,
    J_fixed (E_perp_N0 L)]
  unfold V
  ext x
  simp only [mem_union]; tauto

/-- An exact point with local density two on a closed spanning
minimal two-variety, and visual length strictly less than two. -/
theorem gromov_1983_local_visual_density_false (G : Geometry)
    (F : TopCat.{0} ⥤ ModuleCat.{0} ℤ) (hF : HomotopyInvariant F)
    (hU : IsZero (F.obj (TopCat.of Unit))) :
    ∃ (b L : ℝ) (w : Vec), b=1 ∧ 0<L ∧ w ∈ W b L ∧ W b L ⊆ H3 ∧
      IsClosed (W b L) ∧ G.minimalSurface (W b L) ∧
      G.smoothClosedIdeal (V b L) ∧ G.idealBoundary (W b L)=V b L ∧
      G.asymptoticCone (W b L) (V b L) ∧
      (∃ S : SpanningCharts b L, ∀ p q r : F.obj (TopCat.of OneCircle),
        hMap F S.core p + hMap F S.left q + hMap F S.right r = 0) ∧
      LocalDensity G.area (W b L) w 2 ∧ Visual (G.angularLength w) w (V b L) < 2 := by
  let b : ℝ := 1
  have hb : 0 < b := by norm_num [b]
  let d := 2*a b
  have hi := G.catenoid_profile b hb
  have hd : 0 < d := by dsimp [d]; exact mul_pos two_pos (a_pos hb hi)
  obtain ⟨L,hL,hgap⟩ := exists_mirror hd
  have hlim := height_tends_zero hb hi
  have hθ := (mirrorCos_limit L hlim).eventually_lt_const (slope_lt_one L)
  have hh := cosh_sinh_large hd hlim
  obtain ⟨r,hr,hang,hfar⟩ := ((eventually_gt_atTop b).and (hθ.and hh)).exists
  have hz : height b r < 0 := neg_neg_of_pos (tail_pos hb hr hi)
  obtain ⟨θ,hfix,hP,htang⟩ := observer_crossing hb hL hr hz hang
  let w := X r (height b r) θ
  have hw : w ∈ H3 := X_in_H3 _ _ _
  have hC : w ∈ catenoid b := ⟨r,hr.le,θ,Or.inl rfl⟩
  have hJ : w ∈ mirrorCat b L := ⟨w,hC,J_fixed hfix⟩
  have hp : 2 < dot w (N (-(2*a b))) := by
    dsimp [w]
    rwa [dot_plane,show height b r - -(2*a b) = height b r+d by dsimp [d]; ring]
  obtain ⟨hc,mc⟩ := G.catenoid_minimal b hb
  obtain ⟨hj,mj⟩ := G.reflection L hL.le (catenoid b) hc mc
  have hclosed : IsClosed (W b L) := (hc.union hj).union G.central_plane.1
  have hmin : G.minimalSurface (W b L) := G.finite_union _ _
    (G.finite_union _ _ mc mj) G.central_plane.2
  obtain ⟨D₁,D₂,D₃⟩ := ideal_disjoint hd hL.le hgap
  have hid : G.smoothClosedIdeal (V b L) := G.ideal_smooth _ _ _ (N_unit _) (N_unit _)
    ((J_preserves_dot (E_unit L) _ _).trans (N_unit _)) D₁ D₂ D₃
  refine ⟨b,L,w,rfl,hL,Or.inl (Or.inl hC),W_sub_H3 hL.le,hclosed,hmin,hid,
    G.boundary_eq hb hL.le,G.cone_from_parallel_ends b hb L hL.le (ends_close G.fermi hb hi),?_,?_,?_⟩
  · let S := G.charts b hb L hL hgap
    exact ⟨S,S.fundamental_sum_zero F hF hU⟩
  · exact density_two_sheets hw hP hj.measurableSet
      (G.catenoid_density b hb w hC) (G.mirror_density b hb L hL.le w hJ)
      (G.transverse_null b hb L hL.le r hr θ hfix htang) (G.local_finiteness b hb L hL.le w hw)
  · exact view_lt_two hd hL.le hgap (fun _ hx => future_pairing hw hx) hfix hp (G.round_circle w hw)

#print axioms ends_close
#print axioms gromov_1983_local_visual_density_false

end
end GromovVisual
