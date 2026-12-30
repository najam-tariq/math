import Mathlib.Analysis.Normed.Operator.FredholmAlternative
import Mathlib.Analysis.Normed.Ring.Units

namespace FeigenbaumTangency
open Set Filter Function Module End
open scoped Topology
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- The converse one-sided Fredholm implication. If
identity minus a compact operator is onto but has a
nonzero kernel, its iterated kernels grow strictly.
Riesz separation in those kernels contradicts compactness. -/
theorem injective_one_sub_of_compact_of_surjective
    {K : X→L[ℝ] X} (hK : IsCompactOperator (K:X→X))
    (hs : Function.Surjective ((1-K : X→L[ℝ] X) : X→X)) :
    Function.Injective ((1-K : X→L[ℝ] X) : X→X) := by
  intro x y hxy
  by_contra hne
  let T := (1-K : X→L[ℝ] X)
  let v := x-y
  have hv : v≠0 := sub_ne_zero.mpr hne
  have hvT : T v=0 := by
    change T (x-y)=0
    rw [map_sub,show T x=T y from hxy,sub_self]
  let V := fun n : ℕ => (T^n).ker
  have hClosed (n : ℕ) : IsClosed (V n:Set X) := (T^n).isClosed_ker
  have hMono : Monotone V := monotone_nat_of_le_succ fun n z hz => by
    change (T^n) z=0 at hz
    change (T^(n+1)) z=0
    rw [pow_succ']
    change T ((T^n) z)=0
    rw [hz,map_zero]
  have hOnto (n : ℕ) : Function.Surjective ((T^n:X→L[ℝ] X):X→X) := by
    induction n with
    | zero => exact fun x => ⟨x,rfl⟩
    | succ n ih =>
      rw [pow_succ]
      exact ih.comp hs
  have hNext (n : ℕ) {z : X} (hz : z∈V (n+1)) : T z∈V n := by
    change (T^(n+1)) z=0 at hz
    rw [pow_succ] at hz
    exact hz
  have hProper (n : ℕ) : ∃ z : V (n+1), z.val∉V n := by
    obtain ⟨z,hz⟩ := hOnto n v
    have hW : z∈V (n+1) := by
      change (T^(n+1)) z=0
      rw [pow_succ']
      change T ((T^n) z)=0
      rw [hz,hvT]
    exact ⟨⟨z,hW⟩,fun h => hv (hz.symm.trans h)⟩
  have hUnit (n : ℕ) : ∃ z∈V (n+1), ‖z‖=1 ∧ ∀ w∈V n, (1:ℝ)/2≤‖z-w‖ := by
    let W := V (n+1)
    let U := (V n).comap W.subtype
    have hU : IsClosed (U : Set W) := (hClosed n).preimage_val
    obtain ⟨z,_,hz,hDist⟩ := riesz_lemma_of_lt_one hU (hProper n) (by norm_num : (1:ℝ)/2<1)
    refine ⟨z.val,z.property,hz,fun w hw => ?_⟩
    exact hDist ⟨w,hMono (Nat.le_succ _) hw⟩ hw
  choose f hfM hfNorm hfDist using hUnit
  have hOne (z : X) : K z=z-T z := by
    change K z=z-(z-K z)
    abel
  have hSep (m n : ℕ) (hmn : m<n) : (1:ℝ)/2≤dist (K (f n)) (K (f m)) := by
    have hKm : K (f m)∈V n := by
      rw [hOne]
      exact (V n).sub_mem (hMono (by omega : m+1≤n) (hfM m))
        (hMono hmn.le (hNext m (hfM m)))
    have hIn := (V n).add_mem (hNext n (hfM n)) hKm
    rw [dist_eq_norm,hOne (f n),sub_sub]
    exact hfDist n _ hIn
  obtain ⟨J,hJ,hBall⟩ := hK.image_closedBall_subset_compact 1
  have hIn (n : ℕ) : K (f n)∈J := hBall ⟨f n,by
      rw [Metric.mem_closedBall,dist_zero_right,hfNorm], rfl⟩
  obtain ⟨z,_,s,hsm,hz⟩ := hJ.isSeqCompact hIn
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq (1/2) (by norm_num)
  have hsmall := hN (N+1) (Nat.le_succ N) N le_rfl
  have hbig := hSep (s N) (s (N+1)) (hsm (Nat.lt_succ_self N))
  exact (not_lt_of_ge hbig) hsmall

/-- Outside the norm of the contracting part a compact
perturbation has only genuine eigenvalue obstructions to
a bounded inverse. The compact Fredholm alternative
applies after factoring out a Neumann inverse. -/
theorem eigen_and_not_surjective_or_unit_of_contract_plus_compact
    {A Q K : X→L[ℝ] X} (hSum : ∀ x, A x=Q x+K x)
    (hK : IsCompactOperator (K:X→X)) {r μ : ℝ}
    (hr : 0≤r) (hQ : ∀ x, ‖Q x‖≤r*‖x‖) (hμ : r < |μ|) :
    ((∃ x≠0, A x=μ • x) ∧ ¬ Function.Surjective (fun x => μ • x-A x)) ∨
      IsUnit (μ • (1:X→L[ℝ] X)-A) := by
  let R := X→L[ℝ] X
  let S : R := μ⁻¹ • Q
  have hm : μ≠0 := abs_pos.mp (lt_of_le_of_lt hr hμ)
  have hOp : ‖Q‖≤r := Q.opNorm_le_bound hr hQ
  have hs : ‖S‖<1 := by
    change ‖μ⁻¹ • Q‖<1
    rw [norm_smul,Real.norm_eq_abs,abs_inv,mul_comm,←div_eq_mul_inv]
    exact (div_lt_one (abs_pos.mpr hm)).mpr (hOp.trans_lt hμ)
  let D : R := μ • (1:R)-Q
  have hD : D=μ • (1-S : R) := by
    change μ • (1:R)-Q=μ • (1-μ⁻¹ • Q : R)
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hm,one_smul]
  have hUnitD : IsUnit D := by
    rw [hD,Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr hm).map (algebraMap ℝ R)).mul (Units.oneSub S hs).isUnit
  obtain ⟨U,hU⟩ := hUnitD
  let V : R := ↑U⁻¹
  have hDV : D*V=1 := by
    rw [←hU]
    exact U.mul_inv
  let C : R := V.comp K
  have hC : IsCompactOperator (C:X→X) := hK.clm_comp V
  have hDC (x : X) : D (C x)=K x := by
    have hh := congrArg (fun L : R => L (K x)) hDV
    exact hh
  have hFact : μ • (1:R)-A=D*(1-C) := by
    apply ContinuousLinearMap.ext
    intro x
    change μ • x-A x=D (x-C x)
    rw [map_sub,hDC,hSum]
    change μ • x-(Q x+K x)=μ • x-Q x-K x
    abel
  rcases IsCompactOperator.hasEigenvalue_or_mem_resolventSet hC (one_ne_zero : (1:ℝ)≠0) with he | hu
  · left
    obtain ⟨x,hx⟩ := he.exists_hasEigenvector
    obtain ⟨hCx,hx0⟩ := hasEigenvector_iff.mp hx
    have hCx' : C x=x := by
      have hCx0 := mem_eigenspace_iff.mp hCx
      change C x=(1:ℝ) • x at hCx0
      simpa only [one_smul] using hCx0
    constructor
    · refine ⟨x,hx0,?_⟩
      have hKx := hDC x
      rw [hCx'] at hKx
      change μ • x-Q x=K x at hKx
      rw [hSum x,←hKx]
      abel
    · intro hs
      have hVD : V*D=1 := by rw [←hU]; exact U.inv_mul
      have hVLeft (z : X) : V (D z)=z :=
        congrArg (fun L : R => L z) hVD
      have hsC : Function.Surjective ((1-C : R):X→X) := by
        intro y
        obtain ⟨z,hz⟩ := hs (D y)
        have heq : D ((1-C:R) z)=D y := by
          have hh := congrArg (fun L : R => L z) hFact
          exact hh.symm.trans hz
        refine ⟨z,?_⟩
        have hv := congrArg V heq
        rwa [hVLeft,hVLeft] at hv
      have hInj := injective_one_sub_of_compact_of_surjective hC hsC
      apply hx0
      apply hInj
      change x-C x=(1-C:R) 0
      rw [hCx',sub_self,map_zero]
  · right
    have hR : IsUnit (1-C:R) := by
      rw [spectrum.mem_resolventSet_iff] at hu
      simpa only [map_one] using hu
    rw [hFact]
    exact (show IsUnit D from ⟨U,hU⟩).mul hR

theorem eigen_or_unit_of_contract_plus_compact
    {A Q K : X→L[ℝ] X} (hSum : ∀ x, A x=Q x+K x)
    (hK : IsCompactOperator (K:X→X)) {r μ : ℝ}
    (hr : 0≤r) (hQ : ∀ x, ‖Q x‖≤r*‖x‖) (hμ : r < |μ|) :
    (∃ x≠0, A x=μ • x) ∨ IsUnit (μ • (1:X→L[ℝ] X)-A) := by
  rcases eigen_and_not_surjective_or_unit_of_contract_plus_compact hSum hK hr hQ hμ with h | h
  · exact Or.inl h.1
  · exact Or.inr h

/-- Pointwise form, so the certified inverse acts on the
same completed jet elements as the original residual. -/
theorem eigen_and_not_surjective_or_bounded_inverse_of_contract_plus_compact
    {A Q K : X→L[ℝ] X} (hSum : ∀ x, A x=Q x+K x)
    (hK : IsCompactOperator (K:X→X)) {r μ : ℝ}
    (hr : 0≤r) (hQ : ∀ x, ‖Q x‖≤r*‖x‖) (hμ : r < |μ|) :
    ((∃ x≠0, A x=μ • x) ∧ ¬ Function.Surjective (fun x => μ • x-A x)) ∨ ∃ R : X→L[ℝ] X,
      (∀ x, R (μ • x-A x)=x) ∧ (∀ x, μ • R x-A (R x)=x) := by
  rcases eigen_and_not_surjective_or_unit_of_contract_plus_compact hSum hK hr hQ hμ with h | h
  · exact Or.inl h
  · right
    let D := μ • (1:X→L[ℝ] X)-A
    obtain ⟨u,hu⟩ := h
    change (↑u : X→L[ℝ] X)=D at hu
    let R : X→L[ℝ] X := ↑u⁻¹
    have hRD : R*D=1 := by rw [←hu]; exact u.inv_mul
    have hDR : D*R=1 := by rw [←hu]; exact u.mul_inv
    refine ⟨R,fun x => ?_,fun x => ?_⟩
    · exact congrArg (fun L : X→L[ℝ] X => L x) hRD
    · exact congrArg (fun L : X→L[ℝ] X => L x) hDR

theorem eigen_or_bounded_inverse_of_contract_plus_compact
    {A Q K : X→L[ℝ] X} (hSum : ∀ x, A x=Q x+K x)
    (hK : IsCompactOperator (K:X→X)) {r μ : ℝ}
    (hr : 0≤r) (hQ : ∀ x, ‖Q x‖≤r*‖x‖) (hμ : r < |μ|) :
    (∃ x≠0, A x=μ • x) ∨ ∃ R : X→L[ℝ] X,
      (∀ x, R (μ • x-A x)=x) ∧ (∀ x, μ • R x-A (R x)=x) := by
  rcases eigen_and_not_surjective_or_bounded_inverse_of_contract_plus_compact hSum hK hr hQ hμ with h | h
  · exact Or.inl h.1
  · exact Or.inr h

#print axioms injective_one_sub_of_compact_of_surjective

#print axioms eigen_or_bounded_inverse_of_contract_plus_compact

#print axioms eigen_or_unit_of_contract_plus_compact
end
end FeigenbaumTangency
