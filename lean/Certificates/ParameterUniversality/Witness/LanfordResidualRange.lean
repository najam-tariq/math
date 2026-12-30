import Witness.LanfordSpectralCompactControl
import Mathlib.Analysis.Normed.Module.HahnBanach

namespace FeigenbaumTangency
open Set Filter Function
open scoped NNReal Topology
noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- On a closed complement of the eigenspace, the
strong/weak estimate makes the residual bounded below.
A violation would give a unit eigenvector in that
complement by the compactness of approximate eigenvectors. -/
theorem bounded_below_on_disjoint_closed_submodule [CompleteSpace X]
    {A : X →L[ℝ] X} {P : X →L[ℝ] Y} (hp : IsCompactOperator (P : X → Y))
    {a c l : ℝ} (hc : 0≤c) (hl : a < |l|)
    (h : ∀ x, ‖A x‖≤a*‖x‖+c*‖P x‖)
    (M : Submodule ℝ X) (hM : IsClosed (M:Set X))
    (hZero : ∀ x∈M, A x=l • x → x=0) :
    ∃ d>0, ∀ x∈M, d*‖x‖≤‖(A-l • ContinuousLinearMap.id ℝ X) x‖ := by
  let T := A-l • ContinuousLinearMap.id ℝ X
  by_contra! hn
  have hUnit (d : ℝ) (hd : 0<d) : ∃ x∈M, ‖x‖=1 ∧ ‖T x‖<d := by
    obtain ⟨x,hx,hxr⟩ := hn d hd
    have hxpos : 0<‖x‖ := by
      by_contra! hbad
      have hnon := mul_nonpos_of_nonneg_of_nonpos hd.le hbad
      linarith only [hxr,hnon,norm_nonneg (T x)]
    let y := ‖x‖⁻¹ • x
    have hyM : y∈M := M.smul_mem _ hx
    have hy : ‖y‖=1 := by
      change ‖‖x‖⁻¹ • x‖=1
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hxpos.le),
        inv_mul_cancel₀ hxpos.ne']
    have hyR : ‖T y‖<d := by
      change ‖T (‖x‖⁻¹ • x)‖<d
      rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hxpos.le),inv_mul_eq_div,
        div_lt_iff₀ hxpos]
      exact hxr
    exact ⟨y,hyM,hy,hyR⟩
  obtain ⟨r,_,hrp,hr0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose u huM huNorm huR using fun n => hUnit (r n) (hrp n)
  have hR : Tendsto (fun n => T (u n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (huR n).le) hr0
  obtain ⟨v,s,_,hLim,hEig⟩ := bounded_approx_eigenvectors_subseq_of_compact_weak
    hp hc hl h (fun n => (huNorm n).le) hR
  have hvM : v∈M := hM.mem_of_tendsto hLim (Eventually.of_forall fun n => huM (s n))
  have hv0 := hZero v hvM hEig
  have hvnorm : ‖v‖=1 := tendsto_nhds_unique hLim.norm
    (by simpa only [Function.comp_apply,huNorm] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)))
  rw [hv0,norm_zero] at hvnorm
  exact zero_ne_one hvnorm

/-- The real residual has closed range outside the
strong bound, even at an eigenvalue. -/
theorem isClosed_range_residual_of_compact_weak [CompleteSpace X]
    {A : X →L[ℝ] X} {P : X →L[ℝ] Y} (hp : IsCompactOperator (P : X → Y))
    {a c l : ℝ} (hc : 0≤c) (hl : a < |l|)
    (h : ∀ x, ‖A x‖≤a*‖x‖+c*‖P x‖) :
    IsClosed (range (A-l • ContinuousLinearMap.id ℝ X : X→L[ℝ] X)) := by
  let T := A-l • ContinuousLinearMap.id ℝ X
  let E := T.ker
  letI : FiniteDimensional ℝ E :=
    finiteDimensional_eigenspace_of_compact_weak (A:=A.toLinearMap)
      (P:=P.toLinearMap) hp P.uniformContinuous hc hl h
  obtain ⟨p,hpE⟩ := Submodule.ClosedComplemented.of_finiteDimensional E
  let M := p.ker
  have hM : IsClosed (M:Set X) := ContinuousLinearMap.isClosed_ker p
  have hZero (x : X) (hx : x∈M) (he : A x=l • x) : x=0 := by
    have hxE : x∈E := sub_eq_zero.mpr he
    have hpx : p x=0 := hx
    have he' := hpE ⟨x,hxE⟩
    change p x=⟨x,hxE⟩ at he'
    have hxx : (⟨x,hxE⟩:E)=0 := he'.symm.trans hpx
    exact congrArg (fun y : E => (y:X)) hxx
  obtain ⟨d,hd,hdB⟩ := bounded_below_on_disjoint_closed_submodule hp hc hl h M hM hZero
  let Q := T.comp M.subtypeL
  let b : ℝ≥0 := ⟨d⁻¹,inv_nonneg.mpr hd.le⟩
  have hQB (z : M) : ‖z‖≤(b:ℝ)*‖Q z‖ := by
    change ‖(z:X)‖≤d⁻¹*‖T (z:X)‖
    rw [←div_eq_inv_mul,le_div_iff₀ hd,mul_comm ‖(z:X)‖ d]
    exact hdB z z.property
  have hAnti : AntilipschitzWith b (Q : M→X) := AntilipschitzWith.of_le_mul_dist (fun x y => by
    change dist (x:X) (y:X)≤(b:ℝ)*dist (Q x) (Q y)
    simpa only [dist_eq_norm,map_sub] using hQB (x-y))
  letI : CompleteSpace M := hM.completeSpace_coe
  have hQ : IsClosed (range (Q : M→X)) :=
    hAnti.isClosed_range (T.uniformContinuous.comp uniformContinuous_subtype_val)
  have hEq : range (Q : M→X)=range (T : X→X) := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.val,rfl⟩
    · rintro ⟨x,rfl⟩
      have hx : x-(p x:X)∈M := by
        change p (x-(p x:X))=0
        rw [map_sub,hpE,sub_self]
      refine ⟨⟨x-(p x:X),hx⟩,?_⟩
      change T (x-(p x:X))=T x
      rw [map_sub,show T (p x:X)=0 from (p x).property,sub_zero]
  rw [hEq] at hQ
  exact hQ

#print axioms bounded_below_on_disjoint_closed_submodule
#print axioms isClosed_range_residual_of_compact_weak
end
end FeigenbaumTangency
