import Witness.LanfordComplexPair
import Witness.LanfordWeakFredholm
import Witness.LanfordResidualRange

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem realPairMap_isCompactOperator {K : X→L[ℝ] X} (hK : IsCompactOperator (K:X→X)) :
    IsCompactOperator (realPairMap K : X×X → X×X) := by
  obtain ⟨S,hS,hKS⟩ := hK.image_closedBall_subset_compact 1
  apply (isCompactOperator_iff_exists_mem_nhds_image_subset_compact (realPairMap K : X×X → X×X)).mpr
  refine ⟨Metric.closedBall 0 1,Metric.closedBall_mem_nhds _ one_pos,S ×ˢ S,hS.prod hS,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hn : ‖x‖≤1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
  refine ⟨hKS ⟨x.1,?_,rfl⟩,hKS ⟨x.2,?_,rfl⟩⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_fst_le x).trans hn
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_snd_le x).trans hn

/-- After preconditioning the complex residual by the
inverse scalar matrix, a dense range suffices. This uses
the same real compact-operator argument on the product. -/
theorem complex_pair_inverse_of_dense_range
    {A Q K : X→L[ℝ] X} (hSplit : ∀ x, A x=Q x+K x)
    (hK : IsCompactOperator (K:X→X)) {r : ℝ}
    (hr : 0≤r) (hQ : ∀ x, ‖Q x‖≤r*‖x‖)
    {z : ℂ} (hz : ((3:ℝ)/2)*r<‖z‖)
    (hDense : DenseRange (fun x : X×X => complexPairScale z x-realPairMap A x)) :
    ∃ R : X×X→L[ℝ] X×X,
      (∀ x, R (complexPairScale z x-realPairMap A x)=x) ∧
      (∀ x, complexPairScale z (R x)-realPairMap A (R x)=x) := by
  have hz1 : 0<‖z‖ := lt_of_le_of_lt (mul_nonneg (by norm_num) hr) hz
  have hz0 : z≠0 := norm_pos_iff.mp hz1
  let S := complexPairScale (X:=X) z⁻¹
  let B := S.comp (realPairMap A)
  let Q' := S.comp (realPairMap Q)
  let K' := S.comp (realPairMap K)
  let r' : ℝ := ((3:ℝ)/2)*r/‖z‖
  have hr' : 0≤r' := div_nonneg (mul_nonneg (by norm_num) hr) hz1.le
  have hr1 : r'<1 := (div_lt_one hz1).mpr hz
  have hQ' (x : X×X) : ‖Q' x‖≤r'*‖x‖ := by
    change ‖complexPairScale z⁻¹ (realPairMap Q x)‖≤_
    calc
      _ ≤ ((3:ℝ)/2)*‖z⁻¹‖*‖realPairMap Q x‖ := complexPairScale_norm_le _ _
      _ ≤ ((3:ℝ)/2)*‖z⁻¹‖*(r*‖x‖) :=
        mul_le_mul_of_nonneg_left (realPairMap_norm_le hr hQ x) (by positivity)
      _ = _ := by rw [norm_inv]; dsimp [r']; ring
  have hK' : IsCompactOperator (K':X×X→X×X) := (realPairMap_isCompactOperator hK).clm_comp S
  have hB (x : X×X) : B x=Q' x+K' x := by
    change S (realPairMap A x)=S (realPairMap Q x)+S (realPairMap K x)
    rw [←map_add]
    congr 1
    apply Prod.ext <;> exact hSplit _
  have hWeak (x : X×X) : ‖-B x‖≤r'*‖x‖+(1:ℝ)*‖K' x‖ := by
    rw [norm_neg,hB,one_mul]
    exact (norm_add_le _ _).trans (add_le_add (hQ' x) le_rfl)
  have hLeft (x : X×X) : S (complexPairScale z x-realPairMap A x)=x-B x := by
    rw [map_sub]
    change complexPairScale z⁻¹ (complexPairScale z x)-B x=x-B x
    rw [complexPairScale_inv_left hz0]
  have hRight (x : X×X) : complexPairScale z (x-B x)=complexPairScale z x-realPairMap A x := by
    rw [map_sub]
    change complexPairScale z x-complexPairScale z (complexPairScale z⁻¹ (realPairMap A x))=_
    rw [complexPairScale_inv_right hz0]
  have hD : DenseRange (fun x : X×X => x-B x) := by
    intro x
    have h := mem_closure_image (S.continuous.continuousAt (x:=complexPairScale z x)) (hDense (complexPairScale z x))
    change complexPairScale z⁻¹ (complexPairScale z x)∈_ at h
    rw [complexPairScale_inv_left hz0] at h
    have he : S '' Set.range (fun x : X×X => complexPairScale z x-realPairMap A x)=
        Set.range (fun x : X×X => x-B x) := by
      rw [←Set.range_comp]
      congr 1
      funext w
      exact hLeft w
    rwa [he] at h
  have hClosed : IsClosed (Set.range (fun x : X×X => x-B x)) := by
    have h := isClosed_range_residual_of_compact_weak (A:=-B) (P:=K') hK'
      (show (0:ℝ)≤1 by norm_num) (l:=-1) (by simpa using hr1) hWeak
    have he : ((-B)-(-1:ℝ) • ContinuousLinearMap.id ℝ (X×X):X×X→L[ℝ] X×X)=
        ContinuousLinearMap.id ℝ (X×X)-B := by
      apply ContinuousLinearMap.ext
      intro x
      change -B x-(-1:ℝ) • x=x-B x
      apply Prod.ext <;>
        simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg,Prod.smul_fst,Prod.smul_snd,
          neg_one_smul] <;> abel
    rw [he] at h
    exact h
  have hOnto : Function.Surjective (fun x : X×X => x-B x) := by
    intro x
    have hh := hD x
    rwa [hClosed.closure_eq] at hh
  rcases eigen_and_not_surjective_or_bounded_inverse_of_contract_plus_compact hB hK' hr' hQ'
      (μ:=1) (by simpa using hr1) with h | ⟨R,hL,hR⟩
  · exact (h.2 (by simpa only [one_smul] using hOnto)).elim
  · refine ⟨R.comp S,fun x => ?_,fun x => ?_⟩
    · change R (S (complexPairScale z x-realPairMap A x))=x
      rw [hLeft]
      simpa only [one_smul] using hL x
    · change complexPairScale z (R (S x))-realPairMap A (R (S x))=x
      rw [←hRight,show R (S x)-B (R (S x))=S x by simpa only [one_smul] using hR (S x)]
      exact complexPairScale_inv_right hz0 x

/-- The real-pair inverse of a complex residual commutes
with complex scalars, so it also serves as a complex-linear
inverse. -/
theorem complex_pair_inverse_commutes_scale
    {A : X→L[ℝ] X} {z : ℂ} {R : X×X→L[ℝ] X×X}
    (hL : ∀ x, R (complexPairScale z x-realPairMap A x)=x)
    (hR : ∀ x, complexPairScale z (R x)-realPairMap A (R x)=x)
    (w : ℂ) (x : X×X) :
    R (complexPairScale w x)=complexPairScale w (R x) := by
  let T := fun y : X×X => complexPairScale z y-realPairMap A y
  have hT : Function.Injective T := Function.LeftInverse.injective hL
  apply hT
  change complexPairScale z (R (complexPairScale w x))-realPairMap A (R (complexPairScale w x))=
    complexPairScale z (complexPairScale w (R x))-realPairMap A (complexPairScale w (R x))
  rw [hR,←complexPairScale_mul,mul_comm z w,complexPairScale_mul,realPairMap_commutes_scale,
    ←map_sub,hR]

#print axioms realPairMap_isCompactOperator
#print axioms complex_pair_inverse_of_dense_range
#print axioms complex_pair_inverse_commutes_scale
end
end FeigenbaumTangency
