import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Witness.LanfordWeakFredholm

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [AddCommGroup Y] [Module ℝ Y]

/-- The stable residual from a dense stronger chart
determines a bounded codimension-one annihilator on the
weaker chart, when the weaker range is closed and proper. -/
theorem bounded_left_normal_of_dense_stable_residual
    {A : X→L[ℝ] X} {J : Y→ₗ[ℝ] X} (hDense : DenseRange J)
    {ell : Y→ₗ[ℝ] ℝ} {e : Y} (he : ell e=1) (lam : ℝ)
    (hClosed : IsClosed (Set.range (fun x : X => lam • x-A x)))
    (hNotOnto : ¬ Function.Surjective (fun x : X => lam • x-A x))
    (hHit : ∀ w, ell w=0 → ∃ x, lam • x-A x=J w) :
    ∃ L : X→L[ℝ] ℝ, L (J e)=1 ∧ (∀ w, L (J w)=ell w) ∧
      (∀ x, L (A x)=lam*L x) ∧
      (∀ y, L y=0 ↔ ∃ x, lam • x-A x=y) := by
  let T : X→L[ℝ] X := lam • ContinuousLinearMap.id ℝ X-A
  let H := T.toLinearMap.range
  have hH : IsClosed (H:Set X) := hClosed
  have hStable (w : Y) (hw : ell w=0) : J w∈H := hHit w hw
  have hsplit (w : Y) : J (w-(ell w) • e) ∈ H := by
    apply hStable
    rw [map_sub,map_smul,he,smul_eq_mul,mul_one,sub_self]
  have heNot : J e∉H := by
    intro hE
    have hAll (w : Y) : J w∈H := by
      have h := H.add_mem (hsplit w) (H.smul_mem (ell w) hE)
      rw [←map_smul,←map_add,sub_add_cancel] at h
      exact h
    have hAllX (x : X) : x∈H :=
      hDense.induction_on (p:=fun z => z∈H) x hH hAll
    exact hNotOnto (fun z => hAllX z)
  letI : IsClosed (H:Set X) := hH
  let M : X→L[ℝ] X ⧸ H := H.mkQ.mkContinuous 1 (fun x => by
    simpa only [one_mul] using Submodule.Quotient.norm_mk_le H x)
  have hMe : M (J e)≠0 := by
    intro h
    have hN : ‖(Submodule.Quotient.mk (J e):X ⧸ H.toAddSubgroup)‖=0 := by
      change ‖M (J e)‖=0
      rw [h,norm_zero]
    exact heNot ((QuotientAddGroup.norm_mk_eq_zero (S:=H.toAddSubgroup)).mp hN)
  obtain ⟨g,_,hg⟩ := exists_dual_vector ℝ (M (J e)) (norm_ne_zero_iff.mpr hMe)
  have hge : g (M (J e))≠0 := by
    rw [hg]
    exact norm_ne_zero_iff.mpr hMe
  let L := ((g (M (J e)))⁻¹ : ℝ) • (g.comp M)
  have hLE : L (J e)=1 := by
    change (g (M (J e)))⁻¹*g (M (J e))=1
    exact inv_mul_cancel₀ hge
  have hZero (x : X) (hx : x∈H) : L x=0 := by
    have hx0 : M x=0 := by
      apply norm_eq_zero.mp
      exact (QuotientAddGroup.norm_mk_eq_zero (S:=H.toAddSubgroup)).mpr hx
    change (g (M (J e)))⁻¹*g (M x)=0
    rw [hx0,map_zero,mul_zero]
  have hAgree (w : Y) : L (J w)=ell w := by
    have hh := hZero _ (hsplit w)
    rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul,hLE,mul_one] at hh
    exact sub_eq_zero.mp hh
  have hProject (x : X) : x-(L x) • J e∈H := by
    refine hDense.induction_on (p:=fun z => z-(L z) • J e∈H) x ?_ ?_
    · exact hH.preimage (continuous_id.sub (L.continuous.smul continuous_const))
    · intro w
      rw [hAgree,←map_smul,←map_sub]
      exact hsplit w
  refine ⟨L,hLE,hAgree,?_,?_⟩
  · intro x
    have hz := hZero (T x) (LinearMap.mem_range_self T.toLinearMap x)
    change L (lam • x-A x)=0 at hz
    rw [map_sub,map_smul,smul_eq_mul] at hz
    exact (sub_eq_zero.mp hz).symm
  · intro y
    change L y=0 ↔ y∈H
    constructor
    · intro hy
      have hh := hProject y
      rwa [hy,zero_smul,sub_zero] at hh
    · exact hZero y

/-- A rank-one change of an isolated expanding direction
makes its residual onto. The compact alternative then
excludes a second eigenvector in the annihilator. -/
theorem real_eigenline_eq_of_codim_one_residual [CompleteSpace X]
    {A Q K : X→L[ℝ] X} (hSplit : ∀ x, A x=Q x+K x)
    (hK : IsCompactOperator (K:X→X)) {r lam : ℝ} (hr : 0≤r)
    (hQ : ∀ x, ‖Q x‖≤r*‖x‖) (hlam : r < |lam|)
    {L : X→L[ℝ] ℝ} {v : X} (hv : L v=1) (hAv : A v=lam • v)
    (hRes : ∀ y, L y=0 → ∃ x, lam • x-A x=y) :
    ∀ x, A x=lam • x ↔ x=(L x) • v := by
  let P := (ContinuousLinearMap.toSpanSingleton ℝ v).comp L
  let Z := A-lam • P
  let K' := K-lam • P
  have hP (x : X) : P x=(L x) • v := rfl
  have hPc : IsCompactOperator (P : X→X) := by
    have hId : IsCompactOperator (id : ℝ→ℝ) := isCompactOperator_id
    have hp := (hId.clm_comp (ContinuousLinearMap.toSpanSingleton ℝ v)).comp_clm L
    simpa only [Function.comp_id] using hp
  have hK' : IsCompactOperator (K' : X→X) := hK.sub (hPc.smul lam)
  have hZ (x : X) : Z x=Q x+K' x := by
    change A x-lam • P x=Q x+(K x-lam • P x)
    rw [hSplit x]
    abel
  have hlam0 : lam≠0 := abs_pos.mp (lt_of_le_of_lt hr hlam)
  have hOnto : Function.Surjective (fun x => lam • x-Z x) := by
    intro y
    let y₀ := y-(L y) • v
    have hy₀ : L y₀=0 := by
      change L (y-(L y) • v)=0
      rw [map_sub,map_smul,hv,smul_eq_mul,mul_one,sub_self]
    obtain ⟨x,hx⟩ := hRes y₀ hy₀
    let c := L y/lam-L x
    let z := x+c • v
    have hTz : lam • z-A z=y₀ := by
      change lam • (x+c • v)-A (x+c • v)=y₀
      rw [smul_add,map_add,map_smul,hAv,smul_comm c lam]
      have hh : lam • x+lam • c • v-(A x+lam • c • v)=lam • x-A x := by abel
      exact hh.trans hx
    have hLz : lam*L z=L y := by
      change lam*L (x+c • v)=L y
      rw [map_add,map_smul,hv,smul_eq_mul,mul_one]
      dsimp [c]
      field_simp
      ring
    refine ⟨z,?_⟩
    change lam • z-(A z-lam • P z)=y
    rw [hP,smul_smul,hLz]
    have hh : lam • z-(A z-(L y) • v)=(lam • z-A z)+(L y) • v := by abel
    rw [hh,hTz]
    exact sub_add_cancel _ _
  have hInv : ∃ R : X→L[ℝ] X, ∀ x, R (lam • x-Z x)=x := by
    rcases eigen_and_not_surjective_or_bounded_inverse_of_contract_plus_compact hZ hK' hr hQ hlam with h | h
    · exact (h.2 hOnto).elim
    · exact h.imp fun _ hr => hr.1
  intro x
  constructor
  · intro hx
    let x₀ := x-(L x) • v
    have h0 : L x₀=0 := by
      change L (x-(L x) • v)=0
      rw [map_sub,map_smul,hv,smul_eq_mul,mul_one,sub_self]
    have hA₀ : A x₀=lam • x₀ := by
      change A (x-(L x) • v)=lam • (x-(L x) • v)
      rw [map_sub,map_smul,hx,hAv,smul_sub,smul_comm (L x) lam]
    have hZ₀ : Z x₀=lam • x₀ := by
      change A x₀-lam • P x₀=lam • x₀
      rw [hP,h0,zero_smul,smul_zero,sub_zero,hA₀]
    obtain ⟨R,hR⟩ := hInv
    have hh := hR x₀
    rw [hZ₀,sub_self,map_zero] at hh
    exact sub_eq_zero.mp hh.symm
  · intro hx
    calc
      A x=A ((L x) • v) := congrArg A hx
      _ = lam • ((L x) • v) := by rw [map_smul,hAv,smul_comm (L x) lam]
      _ = lam • x := congrArg (fun z : X => lam • z) hx.symm

#print axioms real_eigenline_eq_of_codim_one_residual

#print axioms bounded_left_normal_of_dense_stable_residual
end
end FeigenbaumTangency
