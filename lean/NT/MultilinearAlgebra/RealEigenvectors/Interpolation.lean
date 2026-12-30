import NT.MultilinearAlgebra.RealEigenvectors.Critical

open scoped BigOperators

namespace Qi.RealConstruction

private theorem dot_line (u x w : R3) :
    HasDerivAt (fun t : ℝ => dot u (x+t • w)) (dot u w) 0 := by
  simp only [dot_add_r,dot_scale_r]
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (dot u w)).const_add (dot u x)

private theorem norm_line (x w : R3) :
    HasDerivAt (fun t : ℝ => dot (x+t • w) (x+t • w)) (2*dot x w) 0 := by
  have heq : (fun t : ℝ => dot (x+t • w) (x+t • w)) =
      fun t => dot x x+t*(2*dot x w)+t^2*dot w w := by
    funext t
    simp only [dot_add_r,dot_add_l,dot_scale_r,dot_scale_l,dot_comm w x]
    ring
  rw [heq]
  simpa using ((((hasDerivAt_id (0:ℝ)).mul_const (2*dot x w)).const_add
    (dot x x)).add (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (dot w w)))

noncomputable def normalizedPair (u v x : R3) : ℝ := dot u x*dot v x/dot x x

theorem normalizedPair_line (u v : R3) {x w : R3}
    (hx : dot x x=1) (hw : dot x w=0) :
    HasDerivAt (fun t : ℝ => normalizedPair u v (x+t • w))
      (dot u w*dot v x + dot u x*dot v w) 0 := by
  have h := (dot_line u x w).mul (dot_line v x w)
  have hn : dot (x+(0:ℝ) • w) (x+(0:ℝ) • w) ≠ 0 := by simp [hx]
  simpa [normalizedPair,hx,hw,add_comm] using h.div (norm_line x w) hn

noncomputable def separation (i k : Fin 3) : ℝ :=
  1-(dot (planePoint k) (planePoint i))^2

theorem separation_pos {i k : Fin 3} (hki : k ≠ i) : 0 < separation i k := by
  let p := planePoint i
  let q := planePoint k
  let d := dot q p
  have hn : q-d • p ≠ 0 := by
    intro e
    exact planePoint_nonscalar hki d (sub_eq_zero.mp e)
  have h := dot_self_pos hn
  have hval : dot (q-d • p) (q-d • p)=separation i k := by
    have hp : dot p p=1 := planePoint_unit i
    have hq : dot q q=1 := planePoint_unit k
    have hqp : dot p q=d := dot_comm p q
    simp only [dot_sub_r,dot_sub_l,dot_scale_r,dot_scale_l,hp,hq,hqp,mul_one]
    change 1-d*d-d*(d-d)=1-d^2
    ring
  rwa [hval] at h

noncomputable def interpolationWeight (i k : Fin 3) (x : R3) : ℝ :=
  (1-normalizedPair (planePoint k) (planePoint k) x)/separation i k

/-- The actual Section 3 interpolation function, with homogeneous extension
using the three factors of Q in its denominator. -/
noncomputable def interpolation (i : Fin 3) (v x : R3) : ℝ :=
  normalizedPair v (planePoint i) x *
    ∏ k ∈ Finset.univ.erase i, interpolationWeight i k x

private theorem interpolationWeight_line (i k : Fin 3) {x w : R3}
    (hx : dot x x=1) (hw : dot x w=0) :
    HasDerivAt (fun t : ℝ => interpolationWeight i k (x+t • w))
      (-(dot (planePoint k) w*dot (planePoint k) x +
        dot (planePoint k) x*dot (planePoint k) w)/separation i k) 0 := by
  exact ((normalizedPair_line (planePoint k) (planePoint k) hx hw).const_sub 1).div_const _

private theorem interpolationWeight_self {i k : Fin 3} (hki : k ≠ i) :
    interpolationWeight i k (planePoint i)=1 := by
  simp only [interpolationWeight,normalizedPair,planePoint_unit,div_one]
  rw [← pow_two]
  exact div_self (separation_pos hki).ne'

private theorem interpolationWeight_other (i k : Fin 3) :
    interpolationWeight i k (planePoint k)=0 := by
  simp [interpolationWeight,normalizedPair,planePoint_unit]

/-- Numerator of the archived degree-zero extension, with scalar
separation constants included in the coefficients. -/
noncomputable def interpolationNumerator (i : Fin 3) (v x : R3) : ℝ :=
  dot v x*dot (planePoint i) x *
    ∏ k ∈ Finset.univ.erase i, (dot x x-(dot (planePoint k) x)^2)/separation i k

theorem interpolation_rational (i : Fin 3) (v : R3) {x : R3} (hx : x ≠ 0) :
    interpolation i v x = interpolationNumerator i v x / (dot x x)^3 := by
  have hQ := (dot_self_pos hx).ne'
  have hcard : (Finset.univ.erase i).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]
    decide
  unfold interpolation interpolationNumerator normalizedPair
  have hW (k : Fin 3) : interpolationWeight i k x =
      ((dot x x-(dot (planePoint k) x)^2)/separation i k)/dot x x := by
    unfold interpolationWeight normalizedPair
    rw [← pow_two]
    conv_rhs => rw [div_right_comm,sub_div,div_self hQ]
  simp only [hW,Finset.prod_div_distrib,Finset.prod_const,hcard]
  rw [div_mul_div_comm,← pow_succ']

/-- At its own centre the derivative is the desired tangent pairing. At
every other centre both the corresponding product factor and its derivative vanish. -/
theorem interpolation_line (i l : Fin 3) (v w : R3)
    (hv : dot (planePoint i) v=0) (hw : dot (planePoint l) w=0) :
    HasDerivAt (fun t : ℝ => interpolation i v (planePoint l+t • w))
      (if l=i then dot v w else 0) 0 := by
  classical
  let x := planePoint l
  have hunit : dot x x=1 := planePoint_unit l
  have hN := normalizedPair_line v (planePoint i) hunit hw
  have hprod (s : Finset (Fin 3)) :
      DifferentiableAt ℝ (fun t : ℝ => ∏ k ∈ s, interpolationWeight i k (x+t • w)) 0 :=
    DifferentiableAt.fun_finset_prod fun k _ => (interpolationWeight_line i k hunit hw).differentiableAt
  by_cases hli : l=i
  · subst l
    have hp : (∏ k ∈ Finset.univ.erase i, interpolationWeight i k (planePoint i))=1 := by
      apply Finset.prod_eq_one
      intro k hk
      exact interpolationWeight_self (Finset.mem_erase.mp hk).1
    have hz : dot v (planePoint i)=0 := (dot_comm _ _).trans hv
    simpa [interpolation,x,normalizedPair,planePoint_unit,hw,hz,hp] using
      hN.mul (hprod (Finset.univ.erase i)).hasDerivAt
  · let s : Finset (Fin 3) := (Finset.univ.erase i).erase l
    have hmem : l ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hli,Finset.mem_univ _⟩
    have hfact : (fun t : ℝ => interpolation i v (x+t • w)) =
        fun t => interpolationWeight i l (x+t • w) *
          (normalizedPair v (planePoint i) (x+t • w) *
            ∏ k ∈ s, interpolationWeight i k (x+t • w)) := by
      funext t
      unfold interpolation
      rw [← Finset.mul_prod_erase _ _ hmem]
      unfold s
      ring
    have hW : HasDerivAt (fun t : ℝ => interpolationWeight i l (x+t • w)) 0 0 := by
      simpa [x,hw,planePoint_unit] using interpolationWeight_line i l hunit hw
    simp only [if_neg hli]
    change HasDerivAt (fun t : ℝ => interpolation i v (x+t • w)) 0 0
    rw [hfact]
    simpa [x,interpolationWeight_other] using hW.mul (hN.mul (hprod s).hasDerivAt)

/-- Choose the in-plane tangent and the unit normal to the plane as the
two algebraic tangent directions at each centre. -/
noncomputable def planeTangent (i : Fin 3) : R3 :=
  radical i • axis - axial i • planeAxis

noncomputable def normalAxis : R3 := cross axis planeAxis

noncomputable def tangent (i : Fin 3) : Fin 2 → R3 := ![planeTangent i,normalAxis]

private theorem normal_axis_perp : dot axis normalAxis=0 := by
  unfold normalAxis dot cross
  change axis 0*(axis 1*planeAxis 2-axis 2*planeAxis 1)+
    axis 1*(axis 2*planeAxis 0-axis 0*planeAxis 2)+
    axis 2*(axis 0*planeAxis 1-axis 1*planeAxis 0)=0
  ring

private theorem normal_plane_perp : dot planeAxis normalAxis=0 := by
  unfold normalAxis dot cross
  change planeAxis 0*(axis 1*planeAxis 2-axis 2*planeAxis 1)+
    planeAxis 1*(axis 2*planeAxis 0-axis 0*planeAxis 2)+
    planeAxis 2*(axis 0*planeAxis 1-axis 1*planeAxis 0)=0
  ring

private theorem normalAxis_unit : dot normalAxis normalAxis=1 := by
  simp [normalAxis,cross_sq,axis_unit,planeAxis_unit,axes_perp]

private theorem planeTangent_unit (i : Fin 3) : dot (planeTangent i) (planeTangent i)=1 := by
  simp only [planeTangent,dot_sub_r,dot_sub_l,dot_scale_r,dot_scale_l,axis_unit,
    planeAxis_unit,axes_perp,dot_comm planeAxis axis,mul_one,mul_zero,zero_sub,sub_zero]
  nlinarith only [radical_sq i]

private theorem planeTangent_normal_perp (i : Fin 3) : dot (planeTangent i) normalAxis=0 := by
  simp [planeTangent,dot_sub_l,dot_scale_l,normal_axis_perp,normal_plane_perp]

theorem tangent_perp (i : Fin 3) (j : Fin 2) : dot (planePoint i) (tangent i j)=0 := by
  fin_cases j
  · change dot (planePoint i) (planeTangent i)=0
    simp only [planePoint,planeTangent,dot_add_l,dot_sub_r,dot_scale_l,dot_scale_r,
      axis_unit,planeAxis_unit,axes_perp,dot_comm planeAxis axis,mul_one,mul_zero]
    ring
  · change dot (planePoint i) normalAxis=0
    simp [planePoint,dot_add_l,dot_scale_l,normal_axis_perp,normal_plane_perp]

theorem tangent_orthonormal (i : Fin 3) (j k : Fin 2) :
    dot (tangent i j) (tangent i k)=(if j=k then 1 else 0) := by
  fin_cases j <;> fin_cases k
  · exact planeTangent_unit i
  · exact planeTangent_normal_perp i
  · exact (dot_comm _ _).trans (planeTangent_normal_perp i)
  · exact normalAxis_unit

/-- The six test derivatives in the archived interpolation matrix. -/
noncomputable def jet (f : R3 → ℝ) (l : Fin 3) (k : Fin 2) : ℝ :=
  deriv (fun t : ℝ => f (planePoint l+t • tangent l k)) 0

theorem interpolation_jet (i l : Fin 3) (j k : Fin 2) :
    jet (interpolation i (tangent i j)) l k = if l=i ∧ j=k then 1 else 0 := by
  rw [jet,(interpolation_line i l _ _ (tangent_perp i j) (tangent_perp l k)).deriv]
  by_cases h : l=i
  · subst l
    simp [tangent_orthonormal]
  · simp [h]

theorem transportedScore_jet_zero (i : Fin 3) (j : Fin 2) :
    jet transportedScore i j=0 := by
  have hw := (transportedScore_sphere_critical (planePoint_unit i)).mpr ⟨i,Or.inl rfl⟩
    (tangent i j) (tangent_perp i j)
  have hx : planePoint i ≠ 0 := by
    intro e
    have h := planePoint_unit i
    simp [e,dot] at h
  have hd := (smooth_transportedScore hx).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => planePoint i+t • tangent i j) (tangent i j) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (tangent i j)).const_add (planePoint i)
  have hf : HasFDerivAt transportedScore (fderiv ℝ transportedScore (planePoint i))
      (planePoint i+(0:ℝ) • tangent i j) := by simpa using hd.hasFDerivAt
  have he := hf.comp_hasDerivAt 0 hline
  exact he.deriv.trans hw

#print axioms interpolation_rational
#print axioms interpolation_jet
#print axioms transportedScore_jet_zero
#print axioms interpolation_line

end Qi.RealConstruction
