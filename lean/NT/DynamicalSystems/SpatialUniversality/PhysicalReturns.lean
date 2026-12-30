import NT.DynamicalSystems.SpatialUniversality.PhysicalFences
import NT.DynamicalSystems.SpatialUniversality.TerminalShape

namespace FeigenbaumSpatial
open Set Filter Function
open scoped Topology
noncomputable section

variable {a : ℝ} {F : ℝ→ℝ}

theorem coord_iterate (ha : 0<a) (n : ℕ) (x : ℝ) :
    ((mult a F)^[n]) (coord a x)=coord a ((F^[n]) x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',ih,mult_coord ha]

theorem coord_slope (ha : 0<a) {n : ℕ} {x : ℝ} (hx : HasDerivAt (F^[n]) 0 x) :
    HasDerivAt ((mult a F)^[n]) 0 (coord a x) := by
  have ho : HasDerivAt (old a) (2+2*a) (coord a x) := by
    simpa only [id_eq,mul_one] using
      ((((hasDerivAt_id (coord a x)).const_mul (2+2*a)).sub_const 1).sub_const a)
  have hd := hx.comp_of_eq _ ho (old_coord ha x).symm
  have h := ((hd.add_const 1).add_const a).div_const (2+2*a)
  rw [zero_mul,zero_div] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  change ((mult a F)^[n]) y=coord a ((F^[n]) (old a y))
  rw [←coord_iterate ha,coord_old ha]

theorem physical_flat_drop {f G : ℝ→ℝ} (h : Hump f) {p z : ℝ}
    (he : ∀ y, G y=p*f y) (hz : G z=1/2) (hd : HasDerivAt G 0 z) :
    Tendsto (fun y => (G (G z)-G (G y))/(y-z)^2) (𝓝[≠] z) (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := h.quadratic
  have hs := (hd.tendsto_slope.pow 2).const_mul (p*C)
  rw [zero_pow (by decide : (2:ℕ)≠0),mul_zero] at hs
  rw [←hz] at hc
  have hnear := hd.continuousAt.tendsto.eventually hc
  apply hs.congr'
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with y hy
  rw [slope_def_field,div_pow,he (G z),he (G y),hy,hz,h.peak]
  ring

/-- Exact physical return positions and scaled first hits. The slope
statement refers to a derivative in the unit-interval coordinates. -/
def PhysicalFailure (a : ℝ) (G : ℝ→ℝ) : Prop :=
  (∀ n : ℕ, (G^[2^n]) (1/2) - 1/2 = (-a)^n/(2+2*a) ∧
    ((G^[2^(n+1)]) (1/2)-1/2)/((G^[2^n]) (1/2)-1/2)= -a) ∧
  ∃ z∈Ioo (1/2:ℝ) 1, G z=1/2 ∧ HasDerivAt G 0 z ∧
    Tendsto (fun y => (G (G z)-G (G y))/(y-z)^2) (𝓝[≠] z) (𝓝 0) ∧
    ∃ X : ℕ→ℝ, Tendsto X atTop (𝓝 (1/2)) ∧ ∀ n : ℕ,
      X n∈Ioo (0:ℝ) 1 ∧ (G^[2^n]) (X n)=1/2 ∧ HasDerivAt (G^[2^n]) 0 (X n) ∧
      ∀ j<2^n, (G^[j]) (X n)≠1/2

theorem physical_failure (h : LinearModel a F) :
    PhysicalFailure a (mult a F) := by
  have ha := h.a_pos
  let G := mult a F
  have hcrit (n : ℕ) : (G^[2^n]) (1/2)-1/2=(-a)^n/(2+2*a) := by
    rw [←coord_zero ha,show (G^[2^n]) (coord a 0)=coord a ((F^[2^n]) 0) from coord_iterate ha _ _,
      (h.identities.2.2 n).1,coord,coord]
    ring
  obtain ⟨q,hq,_,ho⟩ := archived_quadratic_core_obstruction h.toArchivedCore
  have hz : G (coord a q)=1/2 := by
    rw [show G (coord a q)=coord a (F q) from mult_coord ha _ _,ho.original_stationary_preimage.1,
      coord_zero ha]
  have hd := mult_deriv h q
  rw [ho.original_stationary_preimage.2.deriv] at hd
  have hmi := coord_increases ha
  have hm : coord a (1+a)=1 := by unfold coord; field_simp; ring
  have h0 : coord a (-1-a)=0 := by unfold coord; ring
  have hX := (show Continuous (coord a) by unfold coord; fun_prop).continuousAt.tendsto.comp
    ho.depth_points_converge
  rw [coord_zero ha] at hX
  refine ⟨fun n => ⟨hcrit n,?_⟩,coord a q,⟨(coord_zero ha).symm.trans_lt (hmi hq.1),
    (hmi (hq.2.trans (by linarith : 1<1+a))).trans_eq hm⟩,hz,hd,
    physical_flat_drop (shape_hump h) (p:=level a) (fun _ => rfl) hz hd,
    coord a ∘ pointAtDepth a q,hX,?_⟩
  · rw [hcrit,hcrit,pow_succ]
    have hn := pow_ne_zero n (neg_ne_zero.mpr ha.ne')
    field_simp
  · intro n
    obtain ⟨hh,hd',hfirst⟩ := ho.first_hits_are_flat n
    have hx : pointAtDepth a q n∈Ioo (-a) 1 :=
      scaled_point_in_open_core ha h.a_upper ⟨(neg_lt_zero.mpr ha).trans hq.1,hq.2⟩ n
    refine ⟨⟨h0.symm.trans_lt (hmi ((by linarith : -1-a< -a).trans hx.1)),
      (hmi (hx.2.trans (by linarith : 1<1+a))).trans_eq hm⟩,?_,coord_slope ha hd',?_⟩
    · rw [comp_apply,coord_iterate ha,hh,coord_zero ha]
    · intro j hj he
      rw [comp_apply,coord_iterate ha,←coord_zero ha] at he
      exact hfirst j hj (hmi.injective he)

#print axioms coord_iterate
#print axioms coord_slope
#print axioms physical_flat_drop
#print axioms physical_failure

end
end FeigenbaumSpatial
