import NT.DiscreteGeometry.MixedPackings.PolarMatrix

open Set Finset Filter Real
open scoped Matrix Matrix.Norms.Elementwise Topology BigOperators

namespace TSStack
noncomputable section

def pointVector (p : Point) : Fin 4 → ℝ := Fin.snoc p.1 p.2

theorem pointVector_injective : Function.Injective pointVector := by
  intro p q h
  refine Prod.ext (funext fun i => ?_) ?_
  · simpa only [pointVector,Fin.snoc_castSucc] using congrFun h i.castSucc
  · simpa only [pointVector,Fin.snoc_last] using congrFun h (Fin.last 3)

@[simp] lemma pointVector_zero : pointVector 0=0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rfl
  · simp [pointVector]

lemma pointVector_add (p q : Point) : pointVector (p+q)=pointVector p+pointVector q := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rfl
  · simp only [pointVector,Pi.add_apply,Fin.snoc_castSucc]; rfl

lemma pointVector_sub (p q : Point) : pointVector (p-q)=pointVector p-pointVector q := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rfl
  · simp only [pointVector,Pi.sub_apply,Fin.snoc_castSucc]; rfl

/-- Full four-dimensional action in the original horizontal/vertical
coordinates of the stack. -/
def linear4 (F : Mat4) (p : Point) : Point := (Strain.ofMatrix F).action p

theorem pointVector_linear4 (F : Mat4) (p : Point) : pointVector (linear4 F p)=F.mulVec (pointVector p) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [pointVector,Fin.snoc_last,Matrix.mulVec, dotProduct,Fin.sum_univ_castSucc,
      Fin.snoc_castSucc,linear4,Strain.action,Strain.ofMatrix,dot3]
  · simp only [pointVector,Fin.snoc_castSucc,Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc,
      Fin.snoc_last,linear4,Strain.action,Strain.ofMatrix, Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [mul_comm p.2]

theorem linear4_one (p : Point) : linear4 1 p=p := by
  apply pointVector_injective
  rw [pointVector_linear4,Matrix.one_mulVec]

theorem linear4_zero_point (F : Mat4) : linear4 F 0=0 := by
  apply pointVector_injective
  rw [pointVector_linear4,pointVector_zero,Matrix.mulVec_zero]

theorem linear4_add_point (F : Mat4) (p q : Point) :
    linear4 F (p+q)=linear4 F p+linear4 F q := by
  apply pointVector_injective
  rw [pointVector_add,pointVector_linear4,pointVector_linear4,pointVector_linear4,
    pointVector_add,Matrix.mulVec_add]

theorem linear4_sub_point (F : Mat4) (p q : Point) :
    linear4 F (p-q)=linear4 F p-linear4 F q := by
  apply pointVector_injective
  rw [pointVector_sub,pointVector_linear4,pointVector_linear4,pointVector_linear4,
    pointVector_sub,Matrix.mulVec_sub]

theorem linear4_add_matrix (F G : Mat4) (p : Point) :
    linear4 (F+G) p=linear4 F p+linear4 G p := by
  apply pointVector_injective
  rw [pointVector_add,pointVector_linear4,pointVector_linear4,pointVector_linear4,Matrix.add_mulVec]

theorem linear4_mul (F G : Mat4) (p : Point) :
    linear4 (F*G) p=linear4 F (linear4 G p) := by
  apply pointVector_injective
  rw [pointVector_linear4,pointVector_linear4,pointVector_linear4,Matrix.mulVec_mulVec]

@[fun_prop] theorem linear4_joint_continuous : Continuous (fun z : Mat4×Point => linear4 z.1 z.2) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    change Continuous (fun z : Mat4×Point =>
      (∑ j : Fin 3,z.1 i.castSucc j.castSucc*z.2.1 j)+z.2.2*z.1 i.castSucc (Fin.last 3))
    fun_prop
  · change Continuous (fun z : Mat4×Point =>
      (∑ j : Fin 3,z.1 (Fin.last 3) j.castSucc*z.2.1 j)+
      z.1 (Fin.last 3) (Fin.last 3)*z.2.2)
    fun_prop

theorem distSq_zero_pointVector (p : Point) : distSq 0 p=pointVector p ⬝ᵥ pointVector p := by
  simp only [distSq,sqr,Prod.fst_zero,Prod.snd_zero,sub_zero,dotProduct,pointVector,
    Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,pow_two]

theorem distSq_zero_linear4_orthogonal {Q : Mat4} (hQ : Qᵀ*Q=1) (p : Point) :
    distSq 0 (linear4 Q p)=distSq 0 p := by
  rw [distSq_zero_pointVector,distSq_zero_pointVector,pointVector_linear4,
    Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,hQ,Matrix.vecMul_one]

namespace PeriodicCell

variable {K G : Type*} [Fintype K] [Nonempty K] [Fintype G] [AddCommGroup G]
  (P : PeriodicCell K G)

def edgeRelaxation (e : P.Edge) (v : K→G→Point) : Point :=
  match e with
  | .horizontal i x w hw => v i (P.horizontalTarget x w hw)-v i x
  | .upward i x z => v (P.next i) (P.upwardTarget i x z)-v i x

theorem actualEdgeVector (u : Configuration K G) (e : P.Edge) :
    P.edgeBase e+P.edgeChange e u =
      linear4 (1+u.1) (P.edgeBase e)+P.edgeRelaxation e u.2 := by
  change P.edgeBase e+(linear4 u.1 (P.edgeBase e)+P.edgeRelaxation e u.2)=_
  rw [linear4_add_matrix,linear4_one,add_assoc]

def polarNormalize (i₀ : K) (x₀ : G) (u : Configuration K G) : Configuration K G :=
  (polarStretch (1+u.1)-1, fun i x =>
    linear4 (polarOrthogonal (1+u.1))ᵀ (u.2 i x-u.2 i₀ x₀))

omit [Fintype K] [Nonempty K] [Fintype G] [AddCommGroup G] in
theorem polarNormalize_zero (i₀ : K) (x₀ : G) :
    polarNormalize i₀ x₀ (0 : Configuration K G)=0 := by
  apply Prod.ext
  · simp [polarNormalize,polarStretch_one]
  · funext i x
    simp [polarNormalize,linear4_zero_point]

omit [Fintype K] [Nonempty K] [Fintype G] [AddCommGroup G] in
theorem polarNormalize_mem_gauge (i₀ : K) (x₀ : G) (u : Configuration K G) :
    polarNormalize i₀ x₀ u ∈ SymmetricGauge i₀ x₀ := by
  constructor
  · change (polarStretch (1+u.1)-1)ᵀ=_
    rw [Matrix.transpose_sub,Matrix.transpose_one,polarStretch_symmetric]
    rfl
  · change linear4 _ (u.2 i₀ x₀-u.2 i₀ x₀)=0
    rw [sub_self,linear4_zero_point]

omit [Fintype K] [Nonempty K] [Fintype G] [AddCommGroup G] in
set_option maxHeartbeats 1000000 in
theorem polarNormalize_continuousAt_zero (i₀ : K) (x₀ : G) :
    ContinuousAt (polarNormalize i₀ x₀ : Configuration K G → Configuration K G) 0 := by
  let F : Configuration K G → Mat4 := fun u => 1+u.1
  have hF : Continuous F := continuous_const.add continuous_fst
  have hF0 : F 0=1 := by simp [F]
  have hQ0 : ContinuousAt polarOrthogonal (F 0) := by rw [hF0]; exact polarOrthogonal_continuousAt_one
  have hS0 : ContinuousAt polarStretch (F 0) := by rw [hF0]; exact polarStretch_continuousAt_one
  have hQ : ContinuousAt (fun u => (polarOrthogonal (F u))ᵀ) 0 :=
    continuous_id.matrix_transpose.continuousAt.comp (hQ0.comp (hF.continuousAt (x:=0)))
  have hS : ContinuousAt (fun u => polarStretch (F u)-1) 0 :=
    (hS0.comp (hF.continuousAt (x:=0))).sub continuousAt_const
  apply ContinuousAt.prodMk hS
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro x
  have hd : Continuous (fun u : Configuration K G => u.2 i x-u.2 i₀ x₀) := by fun_prop
  change ContinuousAt (fun u => linear4 (polarOrthogonal (F u))ᵀ (u.2 i x-u.2 i₀ x₀)) 0
  exact linear4_joint_continuous.continuousAt.comp (hQ.prodMk (hd.continuousAt (x:=0)))

theorem polarNormalize_edgeRelaxation (i₀ : K) (x₀ : G)
    (u : Configuration K G) (e : P.Edge) :
    P.edgeRelaxation e (polarNormalize i₀ x₀ u).2 =
      linear4 (polarOrthogonal (1+u.1))ᵀ (P.edgeRelaxation e u.2) := by
  cases e <;> simp only [edgeRelaxation,polarNormalize,← linear4_sub_point,sub_sub_sub_cancel_right]

theorem polarNormalize_edge (i₀ : K) (x₀ : G) (u : Configuration K G) (e : P.Edge)
    (hF : IsUnit (1+u.1)) :
    P.edgeBase e+P.edgeChange e (polarNormalize i₀ x₀ u)=
      linear4 (polarOrthogonal (1+u.1))ᵀ (P.edgeBase e+P.edgeChange e u) := by
  let F := (1:Mat4)+u.1
  let Q := polarOrthogonal F
  let S := polarStretch F
  have hQT : Qᵀ*F=S := by
    have hFac : Q*S=F := polar_factor F hF
    rw [← hFac,← mul_assoc,polarOrthogonal_orthogonal F hF,one_mul]
  rw [P.actualEdgeVector,P.actualEdgeVector,P.polarNormalize_edgeRelaxation,linear4_add_point,← linear4_mul]
  change linear4 (1+(S-1)) (P.edgeBase e)+_ = linear4 (Qᵀ*F) (P.edgeBase e)+_
  rw [hQT,show (1:Mat4)+(S-1)=S by abel]

theorem polarNormalize_contacts (i₀ : K) (x₀ : G) (u : Configuration K G)
    (hF : IsUnit (1+u.1))
    (h : ∀ e : P.Edge, distSq 0 (P.edgeBase e)≤distSq 0 (P.edgeBase e+P.edgeChange e u)) :
    ∀ e : P.Edge, distSq 0 (P.edgeBase e)≤
      distSq 0 (P.edgeBase e+P.edgeChange e (polarNormalize i₀ x₀ u)) := by
  intro e
  have hQT : ((polarOrthogonal (1+u.1))ᵀ)ᵀ*(polarOrthogonal (1+u.1))ᵀ=1 := by
    rw [Matrix.transpose_transpose,mul_eq_one_comm]
    exact polarOrthogonal_orthogonal _ hF
  rw [P.polarNormalize_edge i₀ x₀ u e hF,distSq_zero_linear4_orthogonal hQT]
  exact h e

omit [Fintype K] [Nonempty K] [Fintype G] [AddCommGroup G] in
theorem polarNormalize_determinant (i₀ : K) (x₀ : G) (u : Configuration K G) :
    (1+(polarNormalize i₀ x₀ u).1).det=|(1+u.1).det| := by
  change (1+(polarStretch (1+u.1)-1)).det=_
  rw [show (1:Mat4)+(polarStretch (1+u.1)-1)=polarStretch (1+u.1) by abel,polarStretch_det]

/-- The arbitrary nearby affine deformation and all periodic internal
displacements are trivial modulo a common orthogonal map and a
common translation. Only the modeled periodic contact data enter. -/
theorem periodic_nonlinear_isolation_mod_rigid (i₀ : K) (x₀ : G) :
    ∃ η>0, ∀ u : Configuration K G, ‖u‖<η →
      |(1+u.1).det|≤1 →
      (∀ e : P.Edge, distSq 0 (P.edgeBase e)≤distSq 0 (P.edgeBase e+P.edgeChange e u)) →
      (1+u.1)ᵀ*(1+u.1)=1 ∧ ∀ i x, u.2 i x=u.2 i₀ x₀ := by
  obtain ⟨δ,hδ,hiso⟩ := P.periodic_nonlinear_isolation_in_symmetric_gauge i₀ x₀
  have hnear₁ : ∀ᶠ u : Configuration K G in 𝓝 0, ‖polarNormalize i₀ x₀ u‖<δ := by
    have h := (polarNormalize_continuousAt_zero i₀ x₀).norm.tendsto
    rw [polarNormalize_zero,norm_zero] at h
    exact h.eventually (gt_mem_nhds hδ)
  have hnear₂ : ∀ᶠ u : Configuration K G in 𝓝 0, 0<(1+u.1).det := by
    have h : Continuous (fun u : Configuration K G => (1+u.1).det) :=
      (continuous_const.add continuous_fst).matrix_det
    exact h.continuousAt.tendsto.eventually (lt_mem_nhds (by simp : 0<(1+(0:Configuration K G).1).det))
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp (hnear₁.and hnear₂)
  refine ⟨η,hη,?_⟩
  intro u hu hdet hcontacts
  have hum : u∈Metric.ball (0:Configuration K G) η := by simpa [Metric.mem_ball,dist_zero_right] using hu
  obtain ⟨hs,hFpos⟩ := hball hum
  have hF : IsUnit (1+u.1) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hFpos.ne')
  have hz := hiso _ (polarNormalize_mem_gauge i₀ x₀ u) hs
    ((polarNormalize_determinant i₀ x₀ u).trans_le hdet)
    (P.polarNormalize_contacts i₀ x₀ u hF hcontacts)
  have hS : polarStretch (1+u.1)=1 := sub_eq_zero.mp (congrArg Prod.fst hz)
  have hOrth : (polarOrthogonal (1+u.1))ᵀ*polarOrthogonal (1+u.1)=1 :=
    polarOrthogonal_orthogonal _ hF
  have hEq : polarOrthogonal (1+u.1)=1+u.1 := by
    have hh := polar_factor (1+u.1) hF
    rwa [hS,mul_one] at hh
  refine ⟨hEq ▸ hOrth,?_⟩
  intro i x
  have hv := congrFun (congrFun (congrArg Prod.snd hz) i) x
  change linear4 (polarOrthogonal (1+u.1))ᵀ (u.2 i x-u.2 i₀ x₀)=0 at hv
  have he := congrArg (linear4 (polarOrthogonal (1+u.1))) hv
  rw [← linear4_mul,mul_eq_one_comm.mp hOrth,linear4_one,linear4_zero_point] at he
  exact sub_eq_zero.mp he

#print axioms polarNormalize_contacts
#print axioms periodic_nonlinear_isolation_mod_rigid

end PeriodicCell
end
end TSStack
