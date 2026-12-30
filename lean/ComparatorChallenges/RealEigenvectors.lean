/- Frozen reference for family 001. Keep separate from the candidate import graph. -/
import NT.MultilinearAlgebra.RealEigenvectors.CriticalSet
import NT.MultilinearAlgebra.RealEigenvectors.TensorUniqueness

open Filter Set MvPolynomial
open scoped Topology BigOperators

namespace Qi.RealConstruction

private def dotLinear (a : R3) : R3 →ₗ[ℝ] ℝ where
  toFun := dot a
  map_add' := dot_add_r a
  map_smul' r x := dot_scale_r a x r

theorem plane_proper : plane ≠ ⊤ := by
  have ha : dot normalAxis axis=0 := by
    unfold dot normalAxis cross
    change (axis 1*planeAxis 2-axis 2*planeAxis 1)*axis 0+
      (axis 2*planeAxis 0-axis 0*planeAxis 2)*axis 1+
      (axis 0*planeAxis 1-axis 1*planeAxis 0)*axis 2=0
    ring
  have hb : dot normalAxis planeAxis=0 := by
    unfold dot normalAxis cross
    change (axis 1*planeAxis 2-axis 2*planeAxis 1)*planeAxis 0+
      (axis 2*planeAxis 0-axis 0*planeAxis 2)*planeAxis 1+
      (axis 0*planeAxis 1-axis 1*planeAxis 0)*planeAxis 2=0
    ring
  have hn : dot normalAxis normalAxis=1 := by
    simp [normalAxis,cross_sq,axis_unit,planeAxis_unit,axes_perp]
  have he : plane ≤ LinearMap.ker (dotLinear normalAxis) := by
    apply Submodule.span_le.mpr
    intro p hp
    change dot normalAxis p=0
    simp only [mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact ha
    · exact hb
  intro h
  have hp := he (h.symm ▸ (Submodule.mem_top : normalAxis ∈ (⊤ : Submodule ℝ R3)))
  change dot normalAxis normalAxis=0 at hp
  rw [hn] at hp
  norm_num at hp

theorem plane_finrank : Module.finrank ℝ plane=2 := by
  let a : Fin 2 → R3 := ![axis,planeAxis]
  have ha : a 0=axis := rfl
  have hb : a 1=planeAxis := rfl
  have hli : LinearIndependent ℝ a := by
    rw [Fintype.linearIndependent_iff]
    intro f h
    have he : f 0 • axis+f 1 • planeAxis=0 := by simpa [Fin.sum_univ_two,ha,hb] using h
    intro i
    fin_cases i
    · have h₀ : dot axis (f 0 • axis+f 1 • planeAxis)=0 := by rw [he]; simp [dot]
      simpa only [dot_add_r,dot_scale_r,axis_unit,axes_perp,mul_one,mul_zero,add_zero] using h₀
    · have h₁ : dot planeAxis (f 0 • axis+f 1 • planeAxis)=0 := by rw [he]; simp [dot]
      simpa only [dot_add_r,dot_scale_r,planeAxis_unit,dot_comm planeAxis axis,
        axes_perp,mul_one,mul_zero,zero_add] using h₁
  have hr : range a=({axis,planeAxis} : Set R3) := by
    ext x
    simp only [mem_range,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact Or.inl ha
      · exact Or.inr hb
    · rintro (rfl | rfl)
      · exact ⟨0,ha⟩
      · exact ⟨1,hb⟩
  have hplane : plane=Submodule.span ℝ (range a) := by rw [hr,plane]
  rw [hplane,finrank_span_eq_card hli,Fintype.card_fin]

theorem planePoint_span : Submodule.span ℝ (range planePoint)=plane := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact planePoint_mem i
  · let S := Submodule.span ℝ (range planePoint)
    have h₀ : planePoint 0 ∈ S := Submodule.subset_span ⟨0,rfl⟩
    have h₁ : planePoint 1 ∈ S := Submodule.subset_span ⟨1,rfl⟩
    let d := axial 0*radical 1-axial 1*radical 0
    have ht := (axial_positive 0).ne'
    have hd : d ≠ 0 := by
      intro he
      have hrad : radical 1=(axial 1/axial 0)*radical 0 := by
        field_simp [ht]
        have h := sub_eq_zero.mp he
        linarith only [h]
      have hp : planePoint 1=(axial 1/axial 0) • planePoint 0 := by
        funext j
        simp only [planePoint,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        rw [hrad]
        field_simp [ht]
      exact planePoint_nonscalar (by decide : (1:Fin 3) ≠ 0) _ hp
    have haxis : radical 1 • planePoint 0-radical 0 • planePoint 1=d • axis := by
      funext j
      simp only [planePoint,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,d]
      ring
    have hplane : axial 0 • planePoint 1-axial 1 • planePoint 0=d • planeAxis := by
      funext j
      simp only [planePoint,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,d]
      ring
    have hA := S.sub_mem (S.smul_mem (radical 1) h₀) (S.smul_mem (radical 0) h₁)
    have hB := S.sub_mem (S.smul_mem (axial 0) h₁) (S.smul_mem (axial 1) h₀)
    rw [haxis] at hA
    rw [hplane] at hB
    have hAm := S.smul_mem d⁻¹ hA
    have hBm := S.smul_mem d⁻¹ hB
    rw [smul_smul,inv_mul_cancel₀ hd,one_smul] at hAm hBm
    apply Submodule.span_le.mpr
    intro p hp
    simp only [mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact hAm
    · exact hBm

noncomputable def archivedTensor (k : ℕ) : Qi.RealTensor (k+1) 3 :=
  Qi.fromForm (correctedNumerator (k+1))

theorem archivedTensor_symmetric (k : ℕ) : Qi.Supersymmetric (archivedTensor k) :=
  Qi.fromForm_symmetric _

theorem archivedTensor_form (k : ℕ) (hhom : (correctedNumerator (k+1)).IsHomogeneous (k+1)) :
    Qi.form (archivedTensor k)=correctedNumerator (k+1) := by
  apply Qi.form_fromForm
  intro a ha
  have hh := (hhom.degree_eq_sum_deg_support (mem_support_iff.mpr ha)).symm
  rw [← Finsupp.degree_apply,Finsupp.degree_eq_sum] at hh
  exact hh

theorem archivedTensor_unique (k : ℕ) (hhom : (correctedNumerator (k+1)).IsHomogeneous (k+1))
    {B : Qi.RealTensor (k+1) 3} (hB : Qi.Supersymmetric B)
    (h : Qi.form B=correctedNumerator (k+1)) : B=archivedTensor k :=
  Qi.symmetric_form_injective hB (archivedTensor_symmetric k) (h.trans (archivedTensor_form k hhom).symm)

theorem archivedTensor_quotient (k : ℕ) (hhom : (correctedNumerator (k+1)).IsHomogeneous (k+1)) :
    Qi.quotient (archivedTensor k) = correctedQuotient (k+1) := by
  funext x
  unfold Qi.quotient correctedQuotient
  rw [← Qi.eval_form,archivedTensor_form k hhom]
  rfl

theorem archivedTensor_eigenvalue {k : ℕ} (hm : Even (k+1))
    (hhom : (correctedNumerator (k+1)).IsHomogeneous (k+1))
    {x : R3} (hx : x ≠ 0) {l : ℝ} (he : Qi.EigenEq ℝ (archivedTensor k) x l) :
    l=correctedQuotient (k+1) x := by
  rw [← archivedTensor_quotient k hhom,Qi.quotient,Qi.formValue_of_eigenEq he]
  exact (mul_div_cancel_right₀ _ (Qi.fermat_pos hm hx).ne').symm

theorem archivedTensor_eigenvector_iff_stationary {k : ℕ} (hm : Even (k+1))
    (hhom : (correctedNumerator (k+1)).IsHomogeneous (k+1))
    {x : R3} (hx : x ≠ 0) :
    Qi.Eigenvector ℝ (archivedTensor k) x ↔ fderiv ℝ (correctedQuotient (k+1)) x=0 := by
  let F := correctedQuotient (k+1)
  have hq := archivedTensor_quotient k hhom
  have hf : DifferentiableAt ℝ F x :=
    (correctedQuotient_smooth hm hx).differentiableAt (by norm_num)
  rw [Qi.h_eigenvector_iff (archivedTensor_symmetric k) hm hx,hq]
  have hd (v : R3) :
      HasDerivAt (fun t : ℝ => F (fun i => x i+t*v i)) (fderiv ℝ F x v) 0 := by
    have hl : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
    have ho : HasFDerivAt F (fderiv ℝ F x) (x+(0:ℝ) • v) := by simpa using hf.hasFDerivAt
    exact ho.comp_hasDerivAt 0 hl
  constructor
  · intro h
    ext v
    exact (hd v).unique (h v)
  · intro h v
    have h' := hd v
    rw [show fderiv ℝ F x = 0 from h,ContinuousLinearMap.zero_apply] at h'
    exact h'

/-- The actual quotient-construction tensor has exactly the three prescribed
real eigenvector directions for every sufficiently large even order. -/
theorem archivedTensor_exact_eigenvectors :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k+1 → Even (k+1) → ∀ x : R3,
      Qi.Eigenvector ℝ (archivedTensor k) x ↔
        ∃ i : Fin 3, ∃ c : ℝ, c ≠ 0 ∧ x=c • planePoint i := by
  have he := eventually_evenOrders.mp correctedQuotient_critical_iff
  have hm : ∀ᶠ m : ℕ in atTop, Even m →
      (correctedNumerator m).IsHomogeneous m ∧ ∀ x : R3, x ≠ 0 →
        (fderiv ℝ (correctedQuotient m) x=0 ↔
          ∃ i : Fin 3, ∃ c : ℝ, c ≠ 0 ∧ x=c • planePoint i) := by
    filter_upwards [he,correctedNumerator_homogeneous] with m hm hhom hEven
    exact ⟨hhom,hm hEven⟩
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hm
  refine ⟨N,?_⟩
  intro k hk heven x
  obtain ⟨hhom,hcrit⟩ := hN (k+1) hk heven
  by_cases hx : x=0
  · subst x
    simp only [Qi.Eigenvector,ne_eq,not_true_eq_false,false_and,false_iff]
    rintro ⟨i,c,hc,hx⟩
    exact smul_ne_zero hc (planePoint_ne_zero i) hx.symm
  · rw [archivedTensor_eigenvector_iff_stationary heven hhom hx,hcrit x hx]

theorem archivedTensor_eigenvector_span :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k+1 → Even (k+1) →
      Submodule.span ℝ {x | Qi.Eigenvector ℝ (archivedTensor k) x}=plane := by
  obtain ⟨N,hN⟩ := archivedTensor_exact_eigenvectors
  refine ⟨N,?_⟩
  intro k hk hm
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨i,c,_,rfl⟩ := (hN k hk hm x).mp hx
    exact plane.smul_mem c (planePoint_mem i)
  · rw [← planePoint_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ((hN k hk hm (planePoint i)).mpr
      ⟨i,1,one_ne_zero,(one_smul _ _).symm⟩)

/-- Qi's printed real H-eigenvector span conjecture is false. -/
theorem conjecture5_false : ¬ Qi.Conjecture5 := by
  obtain ⟨N,hN⟩ := archivedTensor_exact_eigenvectors
  let k := 2*N+1
  have hk : 1 ≤ k := by omega
  have hm : Even (k+1) := ⟨N+1,by omega⟩
  have hN' : N ≤ k+1 := by omega
  apply Qi.refute_conjecture5_of_subspace hk (show 2 ≤ 3 by decide)
    (archivedTensor_symmetric k) plane plane_proper
  intro x hx
  obtain ⟨i,c,_,rfl⟩ := (hN k hN' hm x).mp hx
  exact plane.smul_mem c (planePoint_mem i)

#print axioms archivedTensor_exact_eigenvectors
#print axioms archivedTensor_eigenvector_span
#print axioms plane_finrank
#print axioms archivedTensor_unique
#print axioms conjecture5_false

end Qi.RealConstruction
