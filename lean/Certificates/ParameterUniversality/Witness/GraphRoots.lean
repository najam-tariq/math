import Mathlib

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A normalized real tangency chart. The normal coordinate has
quadratic coefficient 1, and the horizontal coordinate may be
Banach-valued. The bounds are on one fixed negative arc. -/
structure QuadraticChart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  r : ℝ
  r_pos : 0<r
  ballRadius : ℝ
  ballRadius_pos : 0<ballRadius
  C : ℝ
  C_pos : 0<C
  u : ℝ→E
  z : ℝ→ℝ
  du : ℝ→E
  dz : ℝ→ℝ
  u_zero : u 0=0
  z_zero : z 0=0
  u_diff : ∀ t∈Icc (-r) 0, HasDerivAt u (du t) t
  z_diff : ∀ t∈Icc (-r) 0, HasDerivAt z (dz t) t
  in_ball : ∀ t∈Icc (-r) 0, u t∈Metric.closedBall 0 ballRadius
  u_bound : ∀ t∈Icc (-r) 0, ‖u t‖≤C*t^2
  du_bound : ∀ t∈Ioo (-r) 0, ‖du t‖≤C*|t|
  z_bound : ∀ t∈Icc (-r) 0, t^2/2≤z t
  dz_bound : ∀ t∈Ioo (-r) 0, dz t≤ -|t|
  z_quadratic : Tendsto (fun t => z t/t^2) (𝓝[<] (0:ℝ)) (𝓝 1)

/-- Graph data on a fixed ball. The shrinking derivative is an
explicit renormalization input, rather than an assumption that
individual intersections occur. -/
structure CenterGraphs (D : QuadraticChart E) where
  graph : ℕ→E→ℝ
  epsilon : ℕ→ℝ
  epsilon_nonneg : ∀ n, 0≤epsilon n
  epsilon_zero : Tendsto epsilon atTop (𝓝 0)
  graph_diff : ∀ n x, x∈Metric.closedBall (0:E) D.ballRadius →
    DifferentiableAt ℝ (graph n) x
  derivative_bound : ∀ n x, x∈Metric.closedBall (0:E) D.ballRadius →
    ‖fderiv ℝ (graph n) x‖≤epsilon n

variable (D : QuadraticChart E) (K : CenterGraphs D)

def error (n : ℕ) (t : ℝ) : ℝ := D.z t-K.graph n (D.u t)

theorem graph_value_error (n : ℕ) {t : ℝ} (ht : t∈Icc (-D.r) 0) :
    |K.graph n (D.u t)-K.graph n 0|≤(K.epsilon n*D.C)*t^2 := by
  have hb : (0:E)∈Metric.closedBall 0 D.ballRadius :=
    Metric.mem_closedBall_self D.ballRadius_pos.le
  have h := (convex_closedBall (0:E) D.ballRadius).norm_image_sub_le_of_norm_fderiv_le
    (K.graph_diff n) (K.derivative_bound n) hb (D.in_ball t ht)
  rw [sub_zero,Real.norm_eq_abs] at h
  have hm := mul_le_mul_of_nonneg_left (D.u_bound t ht) (K.epsilon_nonneg n)
  simpa only [← mul_assoc] using h.trans hm

theorem error_continuousOn (n : ℕ) : ContinuousOn (error D K n) (Icc (-D.r) 0) := by
  intro t ht
  have hg := (K.graph_diff n _ (D.in_ball t ht)).hasFDerivAt
  have hd := hg.comp_hasDerivAt t (D.u_diff t ht)
  exact ((D.z_diff t ht).sub hd).continuousAt.continuousWithinAt

theorem error_strictAntiOn (n : ℕ) (he : K.epsilon n*D.C≤1/2) :
    StrictAntiOn (error D K n) (Icc (-D.r) 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (error_continuousOn D K n)
  intro t ht
  rw [interior_Icc] at ht
  have hcl : t∈Icc (-D.r) 0 := Ioo_subset_Icc_self ht
  let W := (fderiv ℝ (K.graph n) (D.u t)) (D.du t)
  have hg := (K.graph_diff n _ (D.in_ball t hcl)).hasFDerivAt
  have hd : HasDerivAt (error D K n) (D.dz t-W) t :=
    (D.z_diff t hcl).sub (hg.comp_hasDerivAt t (D.u_diff t hcl))
  have hW : |W|≤(K.epsilon n*D.C)*|t| := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖fderiv ℝ (K.graph n) (D.u t)‖*‖D.du t‖ :=
        (fderiv ℝ (K.graph n) (D.u t)).le_opNorm _
      _ ≤ K.epsilon n*(D.C*|t|) :=
        mul_le_mul (K.derivative_bound n _ (D.in_ball t hcl)) (D.du_bound t ht)
          (norm_nonneg _) (K.epsilon_nonneg n)
      _ = _ := by ring
  have hpos : 0 < |t| := abs_pos.mpr ht.2.ne
  have hl : -W≤(1/2)*|t| :=
    (neg_le_abs _).trans (hW.trans (mul_le_mul_of_nonneg_right he hpos.le))
  rw [hd.deriv]
  linarith only [D.dz_bound t ht,hl,hpos]

/-- For all sufficiently deep leaves with positive intercept tending to
zero there is one and only one negative intersection on the fixed arc. -/
theorem exists_unique_negative_roots
    (hc₀ : ∀ᶠ n in atTop, 0<K.graph n 0)
    (hc : Tendsto (fun n => K.graph n 0) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃! t : ℝ, t∈Ioo (-D.r) 0 ∧ error D K n t=0 := by
  have hε : ∀ᶠ n in atTop, K.epsilon n*D.C<1/4 := by
    have h := K.epsilon_zero.mul_const D.C
    rw [zero_mul] at h
    exact h.eventually (gt_mem_nhds (by norm_num))
  have hcn : ∀ᶠ n in atTop, K.graph n 0 < D.r^2/4 :=
    hc.eventually (gt_mem_nhds (by have h := D.r_pos; positivity))
  filter_upwards [hc₀,hε,hcn] with n hpos he hcn'
  have hneg : error D K n 0<0 := by
    rw [error,D.z_zero,D.u_zero,zero_sub]
    exact neg_neg_of_pos hpos
  have hleftMem : -D.r∈Icc (-D.r) 0 := ⟨le_rfl,neg_nonpos.mpr D.r_pos.le⟩
  have hbr := graph_value_error D K n hleftMem
  have herr := (le_abs_self _).trans hbr
  have hle := mul_le_mul_of_nonneg_right he.le (sq_nonneg (-D.r))
  have hposL : 0<error D K n (-D.r) := by
    unfold error
    nlinarith only [D.z_bound (-D.r) hleftMem,herr,hle,hcn']
  have hsign : (0:ℝ)∈Icc (error D K n 0) (error D K n (-D.r)) :=
    ⟨hneg.le,hposL.le⟩
  obtain ⟨t,ht,hroot⟩ := intermediate_value_Icc' (neg_nonpos.mpr D.r_pos.le)
    (error_continuousOn D K n) hsign
  have hlt : -D.r<t := lt_of_le_of_ne ht.1 (fun h => hposL.ne' (h ▸ hroot))
  have hrt : t<0 := lt_of_le_of_ne ht.2 (fun h => hneg.ne (h ▸ hroot))
  refine ⟨t,⟨⟨hlt,hrt⟩,hroot⟩,?_⟩
  intro v hv
  exact (error_strictAntiOn D K n (he.le.trans (by norm_num))).injOn
    (Ioo_subset_Icc_self hv.1) (Ioo_subset_Icc_self ⟨hlt,hrt⟩) (hv.2.trans hroot.symm)

#print axioms error_strictAntiOn
#print axioms exists_unique_negative_roots

end FeigenbaumTangency
