import NT.DiscreteGeometry.MixedPackings.SpatialAffineRigidity

open Set Filter Matrix Real
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace TSStack
noncomputable section
namespace Stacking

/-- Displace only the vertical coordinate, by a nondecreasing function
of the layer index. This leaves every horizontal registry unchanged. -/
def layerDisplacement (h : ℤ → ℝ) (p : LayerIndex) : Point :=
  (0,h p.2)

theorem basisCenter_distSq_lower (S : Stacking) {p q : LayerIndex} (hpq : p≠q) :
    2 ≤ distSq (S.basisCenter p) (S.basisCenter q) := by
  rw [← center_basisIndexEquiv S p, ← center_basisIndexEquiv S q]
  exact S.packing_lower _ _ (fun he => hpq (basisIndexEquiv.injective he))

theorem layerDisplacement_distance_mono (S : Stacking) {h : ℤ → ℝ} (hh : Monotone h)
    (p q : LayerIndex) :
    distSq (S.basisCenter p) (S.basisCenter q) ≤
      distSq (S.affineCenter 1 (layerDisplacement h) p)
        (S.affineCenter 1 (layerDisplacement h) q) := by
  simp only [affineCenter,linear4_one,layerDisplacement,distSq,Prod.fst_add,
    Prod.snd_add,add_zero]
  change _ + (S.vertical q.2-S.vertical p.2)^2 ≤
    _ + ((S.vertical q.2+h q.2)-(S.vertical p.2+h p.2))^2
  have hsign : 0 ≤ (S.vertical q.2-S.vertical p.2)*(h q.2-h p.2) := by
    rcases le_total p.2 q.2 with hle|hle
    · exact mul_nonneg (sub_nonneg.mpr (S.vertical_strictMono.monotone hle))
        (sub_nonneg.mpr (hh hle))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (S.vertical_strictMono.monotone hle)) (sub_nonpos.mpr (hh hle))
  nlinarith only [hsign,sq_nonneg (h q.2-h p.2)]

theorem layerDisplacement_feasible (S : Stacking) {h : ℤ → ℝ} (hh : Monotone h) :
    S.affinePackingFeasible 1 (layerDisplacement h) := by
  intro p q hpq
  exact (S.basisCenter_distSq_lower hpq).trans (S.layerDisplacement_distance_mono hh p q)

/-- Shift one whole half of the stack away from the other one, across the
single gap after layer k. -/
def openGapDisplacement (k : ℤ) (a : ℝ) : LayerIndex → Point :=
  layerDisplacement (fun i => if k < i then a else 0)

theorem openGap_monotone (k : ℤ) {a : ℝ} (ha : 0≤a) :
    Monotone (fun i : ℤ => if k < i then a else 0) := by
  intro i j hij
  by_cases hi : k < i
  · simp only [if_pos hi,if_pos (hi.trans_le hij)]
    exact le_rfl
  · by_cases hj : k < j <;> simp [hi,hj,ha]

theorem openGap_feasible (S : Stacking) (k : ℤ) {a : ℝ} (ha : 0≤a) :
    S.affinePackingFeasible 1 (openGapDisplacement k a) :=
  S.layerDisplacement_feasible (openGap_monotone k ha)

theorem openGap_displacement_bound (k : ℤ) (a : ℝ) (p : LayerIndex) :
    distSq 0 (openGapDisplacement k a p) ≤ a^2 := by
  unfold openGapDisplacement layerDisplacement
  by_cases h : k<p.2
  · simp [h,distSq,sqr]
  · simpa [h,distSq,sqr] using sq_nonneg a

theorem openGap_displacement_continuous (k : ℤ) (p : LayerIndex) :
    Continuous (fun a : ℝ => openGapDisplacement k a p) := by
  unfold openGapDisplacement layerDisplacement
  by_cases h : k<p.2
  · simp only [if_pos h]
    exact continuous_const.prodMk continuous_id
  · simp only [if_neg h]
    exact continuous_const

/-- The opening breaks an actual tangent contact across the selected gap,
so the motion is not a rigid isometry of the labelled centers. -/
theorem openGap_contact_expands (S : Stacking) (k : ℤ) {a : ℝ} (ha : 0<a) :
    ∃ p q : LayerIndex, distSq (S.basisCenter p) (S.basisCenter q)=2 ∧
      2 < distSq (S.affineCenter 1 (openGapDisplacement k a) p)
        (S.affineCenter 1 (openGapDisplacement k a) q) := by
  let p : LayerIndex := (0,k)
  let q : LayerIndex := (0,k+1)
  have hc : distSq (S.basisCenter p) (S.basisCenter q)=2 :=
    S.same_label_contact k (siteBasisEquiv 0)
  refine ⟨p,q,hc,?_⟩
  have hv : S.vertical (k+1)-S.vertical k=(S.mark k).height := by
    rw [S.vertical_succ,add_sub_cancel_left]
  change sqr ((S.basisCenter q).1-(S.basisCenter p).1) +
    (S.vertical (k+1)-S.vertical k)^2 = 2 at hc
  rw [hv] at hc
  simp only [affineCenter,linear4_one,openGapDisplacement,layerDisplacement,
    distSq,Prod.fst_add,Prod.snd_add,add_zero]
  change 2 < sqr ((S.basisCenter q).1-(S.basisCenter p).1)+
    ((S.vertical (k+1)+(if k < k+1 then a else 0))-
      (S.vertical k+(if k < k then a else 0)))^2
  rw [if_pos (by omega : k<k+1),if_neg (lt_irrefl k),add_zero,add_sub_right_comm,hv]
  have hh : 0 < (S.mark k).height := zero_lt_one.trans_le (S.mark k).height_bounds.1
  nlinarith only [hc,mul_pos hh ha,sq_nonneg a]

theorem openGap_not_vanishing (k : ℤ) {a : ℝ} (ha : a≠0) :
    ¬ Tendsto (openGapDisplacement k a) cofinite (𝓝 0) := by
  intro hu
  let p : LayerIndex := (0,k+1)
  have ht := hu.comp (horizontalTranslateIndex_tendsto p)
  change Tendsto (fun n : ℕ => openGapDisplacement k a (horizontalTranslateIndex p n))
    atTop (𝓝 0) at ht
  have hs : (fun n : ℕ => openGapDisplacement k a (horizontalTranslateIndex p n)) =
      fun _ => (0,a) := by
    funext n
    have hi : k<(horizontalTranslateIndex p n).2 := by
      change k<k+1+0
      omega
    simp [openGapDisplacement,layerDisplacement,hi]
  rw [hs] at ht
  exact ha (congrArg Prod.snd (tendsto_nhds_unique tendsto_const_nhds ht))

/-- The opened stack still has a covering radius strictly below the sphere
diameter for a small opening. -/
theorem openGap_still_saturated (S : Stacking) (k : ℤ) {a : ℝ} (ha : 0≤a)
    (hsmall : sqrt 21/4+a < sqrt 2) :
    ∀ x : EuclideanSpace ℝ (Fin 4), ∃ p : LayerIndex,
      dist x (toEuclidean (S.affineCenter 1 (openGapDisplacement k a) p)) < sqrt 2 := by
  intro x
  obtain ⟨y,⟨i,rfl⟩,hy⟩ := S.covering_radius x
  let p := basisIndexEquiv.symm i
  have he : S.basisCenter p = S.center i := by
    rw [← center_basisIndexEquiv S p,basisIndexEquiv.apply_symm_apply]
  have hd : dist (toEuclidean (S.basisCenter p))
      (toEuclidean (S.affineCenter 1 (openGapDisplacement k a) p)) ≤ a := by
    apply (pow_le_pow_iff_left₀ dist_nonneg ha (by decide : 2≠0)).mp
    rw [← distSq_eq_euclidean]
    have h : distSq (S.basisCenter p) (S.affineCenter 1 (openGapDisplacement k a) p) =
        distSq 0 (openGapDisplacement k a p) := by
      simp [affineCenter,linear4_one,distSq]
    rw [h]
    exact openGap_displacement_bound k a p
  refine ⟨p,?_⟩
  have htriangle := dist_triangle x (toEuclidean (S.basisCenter p))
    (toEuclidean (S.affineCenter 1 (openGapDisplacement k a) p))
  rw [he] at htriangle hd
  change dist x (toEuclidean (S.center i)) ≤ sqrt 21/4 at hy
  linarith only [htriangle,hd,hy,hsmall]

/-- The determinant-bounded model with merely bounded internal relaxation
has arbitrarily small, nonrigid feasible motions, even through saturated
packings. The affine part stays the identity. -/
theorem arbitrarily_small_bounded_openings (S : Stacking) (k : ℤ) {ε : ℝ} (hε : 0<ε) :
    ∃ a : ℝ, 0<a ∧ a<ε ∧
      (∀ p, distSq 0 (openGapDisplacement k a p) ≤ a^2) ∧
      S.affinePackingFeasible 1 (openGapDisplacement k a) ∧
      (∀ x : EuclideanSpace ℝ (Fin 4), ∃ p : LayerIndex,
        dist x (toEuclidean (S.affineCenter 1 (openGapDisplacement k a) p)) < sqrt 2) ∧
      (∃ p q : LayerIndex, distSq (S.basisCenter p) (S.basisCenter q)=2 ∧
        2 < distSq (S.affineCenter 1 (openGapDisplacement k a) p)
          (S.affineCenter 1 (openGapDisplacement k a) q)) ∧
      ¬ Tendsto (openGapDisplacement k a) cofinite (𝓝 0) := by
  let a := min (ε/2) ((sqrt 2-sqrt 21/4)/2)
  have hs := covering_radius_strict
  have ha : 0<a := lt_min (by linarith) (by linarith only [hs])
  have h₁ := min_le_left (ε/2) ((sqrt 2-sqrt 21/4)/2)
  have h₂ := min_le_right (ε/2) ((sqrt 2-sqrt 21/4)/2)
  refine ⟨a,ha,by linarith only [h₁,hε],openGap_displacement_bound k a,
    S.openGap_feasible k ha.le,S.openGap_still_saturated k ha.le (by linarith only [h₂,hs]),
    S.openGap_contact_expands k ha,openGap_not_vanishing k ha.ne'⟩

end Stacking

#print axioms Stacking.openGap_feasible
#print axioms Stacking.openGap_contact_expands
#print axioms Stacking.arbitrarily_small_bounded_openings

end
end TSStack
