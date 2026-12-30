import NT.DiscreteGeometry.MixedPackings.DecayingAffineRigidity

open Set Filter Matrix
open scoped Matrix Matrix.Norms.Elementwise Topology
namespace TSStack
noncomputable section

def basisIndexEquiv : LayerIndex ≃ Index :=
  (Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _) siteBasisEquiv)

def finiteBasisDisplacement (U : Finset Index) (v : Displacements U) (q : LayerIndex) :
    Point := extendDisplacement U v (basisIndexEquiv q)

lemma finiteBasisDisplacement_tendsto (U : Finset Index) (v : Displacements U) :
    Tendsto (finiteBasisDisplacement U v) cofinite (𝓝 0) := by
  suffices hh : Tendsto (extendDisplacement U v) cofinite (𝓝 0) from
    hh.comp basisIndexEquiv.injective.tendsto_cofinite
  apply tendsto_const_nhds.congr'
  have hs : {p | extendDisplacement U v p≠0}.Finite := extendDisplacement_supported U v
  filter_upwards [hs.compl_mem_cofinite] with i hi
  exact (not_ne_iff.mp (show ¬extendDisplacement U v i≠0 from hi)).symm

lemma center_basisIndexEquiv (S : Stacking) (p : LayerIndex) :
    S.center (basisIndexEquiv p)=S.basisCenter p := rfl

def rotateDisplacement {U : Finset Index} (Q : Mat4) (v : Displacements U) :
    Displacements U := fun i => linear4 Q (v i)

lemma extend_rotateDisplacement (U : Finset Index) (Q : Mat4) (v : Displacements U)
    (p : Index) : extendDisplacement U (rotateDisplacement Q v) p=
      linear4 Q (extendDisplacement U v p) := by
  classical
  by_cases hp : p∈U <;> simp [extendDisplacement,hp,rotateDisplacement,linear4_zero_point]

namespace Stacking

lemma finiteAffine_normalized_feasible (S : Stacking) (U : Finset Index) (F : Mat4)
    (v : Displacements U) (hF : Fᵀ*F=1)
    (hf : S.affinePackingFeasible F (finiteBasisDisplacement U v)) :
    S.FeasibleDisplacement (rotateDisplacement Fᵀ v) := by
  have ht : (Fᵀ)ᵀ*Fᵀ=1 := by
    rw [transpose_transpose]
    exact mul_eq_one_comm.mp hF
  have hnorm (p : LayerIndex) :
      linear4 Fᵀ (S.affineCenter F (finiteBasisDisplacement U v) p)=
        S.center (basisIndexEquiv p)+extendDisplacement U (rotateDisplacement Fᵀ v) (basisIndexEquiv p) := by
    rw [Stacking.affineCenter,linear4_add_point,← linear4_mul,hF,linear4_one,
      center_basisIndexEquiv,extend_rotateDisplacement]
    rfl
  intro p q hp
  have hne : basisIndexEquiv.symm p≠basisIndexEquiv.symm q :=
    fun he => hp (basisIndexEquiv.symm.injective he)
  have hh := hf _ _ hne
  have hiso (a b : Point) : distSq (linear4 Fᵀ a) (linear4 Fᵀ b)=distSq a b := by
    calc
      _ = distSq 0 (linear4 Fᵀ b-linear4 Fᵀ a) := distSq_as_difference _ _
      _ = distSq 0 (b-a) := by rw [← linear4_sub_point,distSq_zero_linear4_orthogonal ht]
      _ = distSq a b := (distSq_as_difference a b).symm
  rw [← hiso,hnorm,hnorm,basisIndexEquiv.apply_symm_apply,basisIndexEquiv.apply_symm_apply] at hh
  exact hh

/-- For each fixed finite set of sites, no sufficiently small affine
deformation and supported relaxation preserve nonoverlap and do not
increase volume, except for a common orthogonal map with zero relaxation. -/
theorem finite_affine_isolation (S : Stacking) {k : ℤ} (hk : S.mark k=Gap.ortho)
    (U : Finset Index) :
    ∃ η>0, ∀ (F : Mat4) (v : Displacements U),
      ‖(F-1,v)‖<η → |F.det|≤1 →
      S.affinePackingFeasible F (finiteBasisDisplacement U v) → Fᵀ*F=1 ∧ v=0 := by
  obtain ⟨ηF,hηF,hiso⟩ := S.affine_isometry_of_vanishing hk
  obtain ⟨δ,hδ,hδiso⟩ := S.finite_set_isolated U
  let g (s : Mat4×Displacements U) := rotateDisplacement (1+s.1)ᵀ s.2
  have hg : Continuous g := continuous_pi (fun i =>
    linear4_joint_continuous.comp ((continuous_const.add continuous_fst).matrix_transpose.prodMk
      ((continuous_apply i).comp continuous_snd)))
  have hg0 : g 0=0 := by
    funext i
    exact linear4_zero_point _
  have hnear : ∀ᶠ s : Mat4×Displacements U in 𝓝 0, ‖g s‖<δ := by
    have ht := (hg.continuousAt (x:=0)).norm.tendsto
    rw [hg0,norm_zero] at ht
    exact ht.eventually (gt_mem_nhds hδ)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min ηF r,lt_min hηF hr,?_⟩
  intro F v hnearF hd hf
  have hnear' := lt_min_iff.mp hnearF
  have horth := hiso F _ ((le_max_left _ _).trans_lt hnear'.1) hd
    (finiteBasisDisplacement_tendsto U v) hf
  have hsmall := hball (show (F-1,v)∈Metric.ball (0:Mat4×Displacements U) r by
    simpa only [Metric.mem_ball,dist_zero_right] using hnear'.2)
  change ‖rotateDisplacement (1+(F-1))ᵀ v‖<δ at hsmall
  rw [show (1:Mat4)+(F-1)=F by abel] at hsmall
  have hv := hδiso _ hsmall (S.finiteAffine_normalized_feasible U F v horth hf)
  refine ⟨horth,?_⟩
  funext i
  have hi := congrArg (fun w : Displacements U => linear4 F (w i)) hv
  change linear4 F (linear4 Fᵀ (v i))=linear4 F 0 at hi
  rwa [← linear4_mul,mul_eq_one_comm.mp horth,linear4_one,linear4_zero_point] at hi

end Stacking

#print axioms Stacking.finite_affine_isolation

end
end TSStack
