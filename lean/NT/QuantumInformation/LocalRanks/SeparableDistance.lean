import NT.QuantumInformation.LocalRanks.SpectralWitness
import NT.QuantumInformation.LocalRanks.TraceGeometry

open Finset Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace SeparableVolume
noncomputable section
set_option linter.unusedSectionVars false

variable {A D J : Type*} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  [Fintype J] [DecidableEq J]

abbrev DensityMatrix (A D : Type*) := Matrix (A×D) (A×D) ℂ

lemma squaredSize_single {X : Type*} [Fintype X] [DecidableEq X] (x : X) :
    squaredSize (Pi.single x (1:ℂ))=1 := by
  simp only [squaredSize,Pi.single_apply,apply_ite (fun a : ℂ => ‖a‖^2),
    norm_one,norm_zero,one_pow,zero_pow (by decide : (2:ℕ)≠0),
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma separable_nonempty [Nonempty A] [Nonempty D] :
    (separableDensities : Set (DensityMatrix A D)).Nonempty := by
  let a : A→ℂ := Pi.single (Classical.choice ‹Nonempty A›) (1:ℂ)
  let b : D→ℂ := Pi.single (Classical.choice ‹Nonempty D›) (1:ℂ)
  refine ⟨_,subset_convexHull ℝ productPureDensities
    ⟨a,b,squaredSize_single _,squaredSize_single _,rfl⟩⟩

/-- Trace distance to the original convex set of separable densities. -/
def sepDistance (ρ : DensityMatrix A D) : ℝ :=
  sInf ((fun σ => traceNorm (ρ-σ)) '' separableDensities)

lemma sepDistance_bddBelow (ρ : DensityMatrix A D) :
    BddBelow ((fun σ => traceNorm (ρ-σ)) '' separableDensities) := by
  refine ⟨0,?_⟩
  rintro _ ⟨σ,_,rfl⟩
  exact traceNorm_nonneg _

lemma sepDistance_le (ρ σ : DensityMatrix A D) (hσ : σ∈separableDensities) :
    sepDistance ρ≤traceNorm (ρ-σ) :=
  csInf_le (sepDistance_bddBelow ρ) ⟨σ,hσ,rfl⟩

lemma sepDistance_lower [Nonempty A] [Nonempty D] (ρ : DensityMatrix A D)
    {c : ℝ} (h : ∀ σ∈separableDensities,c≤traceNorm (ρ-σ)) : c≤sepDistance ρ := by
  apply le_csInf ((separable_nonempty (A:=A) (D:=D)).image _)
  rintro _ ⟨σ,hσ,rfl⟩
  exact h σ hσ

theorem sepDistance_sub_le [Nonempty A] [Nonempty D] (ρ τ : DensityMatrix A D) :
    sepDistance ρ-sepDistance τ≤traceNorm (ρ-τ) := by
  apply (sub_le_comm).mp
  apply sepDistance_lower
  intro σ hσ
  apply (sub_le_iff_le_add).mpr
  have he : ρ-σ=(ρ-τ)+(τ-σ) := by abel
  calc
    _ ≤ traceNorm (ρ-σ) := sepDistance_le ρ σ hσ
    _ = traceNorm ((ρ-τ)+(τ-σ)) := congrArg traceNorm he
    _ ≤ traceNorm (ρ-τ)+traceNorm (τ-σ) := traceNorm_add_le _ _
    _ = _ := add_comm _ _

theorem sepDistance_abs_sub_le [Nonempty A] [Nonempty D] (ρ τ : DensityMatrix A D) :
    |sepDistance ρ-sepDistance τ|≤traceNorm (ρ-τ) := by
  rw [abs_le]
  refine ⟨?_,sepDistance_sub_le ρ τ⟩
  have h := sepDistance_sub_le τ ρ
  rw [traceNorm_sub_symm τ ρ] at h
  linarith only [h]

theorem sepDistance_eq_zero_on_separable [Nonempty A] [Nonempty D]
    (ρ : DensityMatrix A D) (hρ : ρ∈separableDensities) : sepDistance ρ=0 := by
  apply le_antisymm
  · have h := sepDistance_le ρ ρ hρ
    rw [sub_self] at h
    exact h.trans ((traceNorm_le_iff 0 0).mpr (by simp))
  · exact sepDistance_lower _ fun _ _ => traceNorm_nonneg _

lemma tailObservable_opNorm_le (B : Matrix (A×D) J ℂ) (hB : Bᴴ*B=1) (a : J→ℝ) :
    ‖tailObservable B a‖≤2 := by
  have hb := opNorm_of_gram B hB
  have hb' : ‖Bᴴ‖≤1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  unfold tailObservable
  calc
    _ ≤ (‖B‖*‖diagonalWitness a‖)*‖Bᴴ‖ := (Matrix.l2_opNorm_mul _ _).trans
       (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (1*2)*1 := mul_le_mul
      (mul_le_mul hb (diagonalWitness_opNorm_le a) (norm_nonneg _) zero_le_one)
      hb' (norm_nonneg _) (by positivity)
    _ = _ := by norm_num

lemma pairing_le_two_traceNorm (W M : DensityMatrix A D) (hW : ‖W‖≤2) :
    pairing W M≤2*traceNorm M := by
  have hW' : ‖(2:ℂ)⁻¹ • W‖≤1 := by
    rw [norm_smul]
    norm_num
    linarith only [hW]
  have h := (traceNorm_le_iff M _).mp le_rfl _ hW'
  rw [Matrix.smul_mul,Matrix.trace_smul,norm_smul] at h
  norm_num at h
  unfold pairing
  rw [Matrix.trace_mul_comm M W]
  exact (Complex.re_le_norm _).trans (by linarith only [h])

/-- The nonflat spectrum separates from the full convex hull by the
same normalized trace test used in the concentration argument. -/
theorem sepDistance_lower_from_spectral_witness [Nonempty A] [Nonempty D]
    (B : Matrix (A×D) J ℂ) (hB : Bᴴ*B=1)
    (Q : DensityMatrix A D) (hQ : Q*B=0) (a : J→ℝ) (s : ℝ)
    (h : ∀ M∈productPureDensities,pairing (tailObservable B a) M≤s) :
    ((∑ k,|a k-mean a|)-s)/2≤sepDistance (Q+tailSpectrum B a) := by
  apply sepDistance_lower
  intro σ hσ
  have hσ' := pairing_le_on_separable (tailObservable B a) s h hσ
  have hρ : pairing (tailObservable B a) (Q+tailSpectrum B a) = ∑ k,|a k-mean a| := by
    rw [pairing,tailObservable_pairing B hB Q hQ a,Complex.ofReal_re]
  have ht := pairing_le_two_traceNorm (tailObservable B a) (Q+tailSpectrum B a-σ)
    (tailObservable_opNorm_le B hB a)
  unfold pairing at ht hρ hσ'
  rw [Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,hρ] at ht
  linarith only [hσ',ht]

/-- The source uses the smaller trace-norm Lipschitz constant for the
distance to separability, with the outlier matrix held fixed. -/
theorem sepDistance_orbit_lipschitz [Nonempty A] [Nonempty D] (n : ℕ) (hn : 0<n)
    (E : Matrix (A×D) J ℂ) (hE : Eᴴ*E=1) (Q : DensityMatrix A D)
    (a : J→ℝ) (ha : (∑ i,(a i)^2)≤4/(n:ℝ))
    (U V : Matrix J J ℂ) (hU : Uᴴ*U=1) (hV : Vᴴ*V=1) :
    let L := Matrix.diagonal (fun i => (a i:ℂ))
    |sepDistance (Q+E*(U*L*Uᴴ)*Eᴴ)-sepDistance (Q+E*(V*L*Vᴴ)*Eᴴ)|≤
      (4/Real.sqrt (n:ℝ))*hs (U-V) := by
  dsimp only
  set L := Matrix.diagonal (fun i => (a i:ℂ)) with hL
  have he : (Q+E*(U*L*Uᴴ)*Eᴴ)-(Q+E*(V*L*Vᴴ)*Eᴴ)=E*(U*L*Uᴴ)*Eᴴ-E*(V*L*Vᴴ)*Eᴴ := by abel
  refine (sepDistance_abs_sub_le _ _).trans ?_
  rw [he]
  refine (traceNorm_orbit_sub_le _ hE _ _ L hU hV).trans ?_
  have hh : hs L≤2/Real.sqrt (n:ℝ) := by
    rw [hL,hs_diagonal]
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have h' := Real.sqrt_le_sqrt ha
    rw [Real.sqrt_div (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by norm_num] at h'
    exact h'
  calc
    _ ≤ (2*(2/Real.sqrt (n:ℝ)))*hs (U-V) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (hs_nonneg _)
    _ = _ := by ring

#print axioms sepDistance_lower_from_spectral_witness
#print axioms sepDistance_orbit_lipschitz
end
end SeparableVolume
