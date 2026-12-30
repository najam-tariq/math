import NT.QuantumInformation.LocalRanks.SpectralCubePairs

open Finset MeasureTheory Set
open scoped ENNReal BigOperators
namespace SeparableVolume
noncomputable section

def cubeBand (I : Type*) [Fintype I] (r : ℝ) : Set (I→ℝ) :=
  {x | x∈centeredCube I 1 ∧ |∑ i,x i|≤r}

lemma cubeBand_measurable (I : Type*) [Fintype I] (r : ℝ) :
    MeasurableSet (cubeBand I r) := by
  have h : Measurable (fun x : I→ℝ => ∑ i,x i) :=
    Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  exact (cube_measurable _ _).inter
    (measurableSet_le (continuous_abs.measurable.comp h) measurable_const)

lemma cubeBand_card_reindex {I J : Type*} [Fintype I] [Fintype J] (e : I≃J) (r : ℝ) :
    volume (cubeBand I r)=volume (cubeBand J r) := by
  let f : (I→ℝ) ≃ᵐ (J→ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have hf : MeasurePreserving f volume volume := volume_measurePreserving_piCongrLeft (fun _=>ℝ) e
  have he : f ⁻¹' cubeBand J r=cubeBand I r := by
    ext x
    have hv (j : J) : f x j=x (e.symm j) := by
      simpa only [Equiv.apply_symm_apply] using
        MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _=>ℝ) e x (e.symm j)
    simp only [Set.mem_preimage,cubeBand,Set.mem_setOf_eq,mem_centeredCube,hv,e.symm.sum_comp]
    constructor
    · rintro ⟨h,hs⟩
      exact ⟨fun i => by simpa only [Equiv.symm_apply_apply] using h (e i),hs⟩
    · rintro ⟨h,hs⟩
      exact ⟨fun j => h _,hs⟩
  rw [← he,hf.measure_preimage_equiv]

theorem cubeBand_two_blocks (k : ℕ) :
    (volume : Measure ((Fin k⊕Fin k)→ℝ)).real (cubeBand (Fin k⊕Fin k) (1/2))≥
      (2:ℝ)^(2*k)/(4*(k:ℝ)+1) := by
  let e : ((Fin k⊕Fin k)→ℝ) ≃ᵐ (Fin k→ℝ)×(Fin k→ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _=>ℝ)
  have he : MeasurePreserving e volume
    ((volume:Measure (Fin k→ℝ)).prod volume) :=
    volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin k⊕Fin k => ℝ)
  have hset : e ⁻¹' cubePairBand k = cubeBand (Fin k⊕Fin k) (1/2) := by
    ext x
    change ((fun i : Fin k => x (.inl i))∈centeredCube (Fin k) 1 ∧
      (fun i : Fin k => x (.inr i))∈centeredCube (Fin k) 1 ∧
      |(∑ i : Fin k,x (.inl i))+(∑ i : Fin k,x (.inr i))|≤1/2) ↔
      x∈cubeBand (Fin k⊕Fin k) (1/2)
    simp only [cubeBand,Set.mem_setOf_eq,mem_centeredCube,Fintype.sum_sum_type,Sum.forall]
    tauto
  rw [← hset,Measure.real,he.measure_preimage_equiv]
  exact cubePair_volume_lower k

/-- Two equal blocks control the total, and at most one leftover
coordinate contributes no more than one half. -/
theorem cubeBand_blocks (k l : ℕ) (hl : l≤1) :
    (volume : Measure (((Fin k⊕Fin k)⊕Fin l)→ℝ)).real
        (cubeBand ((Fin k⊕Fin k)⊕Fin l) 1)≥
      (2:ℝ)^(2*k)/(4*(k:ℝ)+1) := by
  let I := Fin k⊕Fin k
  let Q := Fin l
  let e : ((I⊕Q)→ℝ) ≃ᵐ (I→ℝ)×(Q→ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _=>ℝ)
  let S := cubeBand I (1/2) ×ˢ centeredCube Q (1/2)
  have he : MeasurePreserving e volume ((volume:Measure (I→ℝ)).prod volume) :=
    volume_measurePreserving_sumPiEquivProdPi (fun _ : I⊕Q => ℝ)
  have hsub : e ⁻¹' S ⊆ cubeBand (I⊕Q) 1 := by
    intro x hx
    change ((fun i : I => x (.inl i))∈cubeBand I (1/2) ∧
      (fun j : Q => x (.inr j))∈centeredCube Q (1/2)) at hx
    obtain ⟨⟨hL,hLsum⟩,hR⟩ := hx
    rw [mem_centeredCube] at hL hR
    refine ⟨mem_centeredCube.mpr (Sum.forall.mpr ⟨hL,fun i => (hR i).trans (by norm_num)⟩),?_⟩
    have hr : |∑ i : Q,x (.inr i)|≤1/2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h := Finset.sum_le_sum fun i (_ : i∈Finset.univ) => hR i
      have h₁ : (l:ℝ)≤1 := by exact_mod_cast hl
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
      rw [show Fintype.card Q=l from Fintype.card_fin l] at h
      exact h.trans (by linarith only [h₁])
    rw [Fintype.sum_sum_type]
    exact (abs_add_le _ _).trans (by linarith only [hLsum,hr])
  have hf : (volume : Measure ((I⊕Q)→ℝ)) (cubeBand (I⊕Q) 1)≠⊤ := by
    apply ne_top_of_le_ne_top _ (measure_mono fun _ h => h.1 : volume (cubeBand (I⊕Q) 1)≤_)
    rw [cube_volume]
    simp
  have h₁ := measureReal_mono hsub hf
  simp only [Measure.real] at h₁
  rw [he.measure_preimage_equiv] at h₁
  unfold S at h₁
  rw [Measure.prod_prod,cube_volume] at h₁
  have h₂ : ENNReal.ofReal (2*(1/2))=1 := by norm_num
  rw [h₂,one_pow,mul_one] at h₁
  exact (cubeBand_two_blocks k).trans h₁

theorem centeredCube_band_volume_lower (m : ℕ) :
    (volume : Measure (Fin m→ℝ)).real (cubeBand (Fin m) 1)≥
      (2:ℝ)^m/(2*(2*(m:ℝ)+1)) := by
  let k := m/2
  let l := m%2
  have hm : 2*k+l=m := by unfold k l; omega
  have hl : l≤1 := by unfold l; omega
  let I := (Fin k⊕Fin k)⊕Fin l
  let e : Fin m≃I := Fintype.equivOfCardEq (by simp [I,Fintype.card_sum,Fintype.card_fin]; omega)
  have hv := cubeBand_card_reindex e 1
  have hs := cubeBand_blocks k l hl
  have hm' : (2:ℝ)^m≤2*(2:ℝ)^(2*k) := by
    calc
      _ ≤ (2:ℝ)^(2*k+1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by rw [pow_succ,mul_comm]
  have hk : 0<4*(k:ℝ)+1 := by positivity
  have hkm : (4:ℝ)*(k:ℝ)+1≤2*m+1 := by
    have h : 2*(k:ℝ)≤m := by exact_mod_cast (by omega : 2*k≤m)
    linarith only [h]
  calc
    _ ≤ (2*(2:ℝ)^(2*k))/(2*(2*(m:ℝ)+1)) := div_le_div_of_nonneg_right hm' (by positivity)
    _ = (2:ℝ)^(2*k)/(2*(m:ℝ)+1) := by
      field_simp [(by positivity : (2*(m:ℝ)+1)≠0)]
    _ ≤ (2:ℝ)^(2*k)/(4*(k:ℝ)+1) := div_le_div_of_nonneg_left (by positivity) hk hkm
    _ ≤ _ := by unfold Measure.real; rw [hv]; exact hs

#print axioms centeredCube_band_volume_lower
end
end SeparableVolume
