import Mathlib

open Set Finset Filter
open scoped Topology BigOperators Matrix

namespace TSStack
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The expansion selects the rows in the perturbation rather than in
the identity. This retains an explicit power of the small parameter
per chosen row. -/
def rowPatch (s : Finset ι) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  s.piecewise A (1:Matrix ι ι ℝ)

theorem det_one_add_smul (A : Matrix ι ι ℝ) (t : ℝ) :
    Matrix.det (1+t • A) = ∑ s : Finset ι, t^s.card*Matrix.det (rowPatch s A) := by
  let D := (Matrix.detRowAlternating : (ι→ℝ) [⋀^ι]→ₗ[ℝ] ℝ).toMultilinearMap
  let Q : Matrix ι ι ℝ := 1
  have he := D.map_add_univ (t • A) Q
  have he' : Matrix.det ((t • A:Matrix ι ι ℝ)+Q) =
      ∑ s : Finset ι, Matrix.det (s.piecewise (t • A) Q) := by
    exact he
  change Matrix.det (Q+t • A) = _
  rw [add_comm,he']
  apply Finset.sum_congr rfl
  intro s _
  let c (i : ι) : ℝ := if i∈s then t else 1
  have hp : s.piecewise (t • A) (1:Matrix ι ι ℝ) = fun i => c i • rowPatch s A i := by
    funext i
    by_cases hi : i∈s
    · simp only [Finset.piecewise,rowPatch,c,if_pos hi]
      funext j
      rfl
    · simp [Finset.piecewise,rowPatch,c,hi]
  rw [hp]
  have hD := D.map_smul_univ c (rowPatch s A)
  change Matrix.det (fun i => c i • rowPatch s A i) =
    (∏ i, c i)*Matrix.det (rowPatch s A) at hD
  rw [hD]
  have hc : (∏ i, c i)=t^s.card := by
    unfold c
    rw [Finset.prod_ite]
    simp [Finset.filter_mem_eq_inter]
  rw [hc]

theorem rowPatch_singleton_det (A : Matrix ι ι ℝ) (i : ι) :
    Matrix.det (rowPatch {i} A)=A i i := by
  have he : rowPatch {i} A = Matrix.updateRow (1:Matrix ι ι ℝ) i (A i) := by
    ext j k
    by_cases h : j=i <;> simp [rowPatch,Finset.piecewise,Matrix.updateRow,h]
  have hrow : (∑ j : ι, (A i j) • (1 : Matrix ι ι ℝ) j) = A i := by
    funext k
    rw [Finset.sum_apply]
    simp [Matrix.one_apply, smul_eq_mul]
  have hh := Matrix.det_updateRow_sum (1:Matrix ι ι ℝ) i (A i)
  rw [hrow,Matrix.det_one,smul_eq_mul,mul_one] at hh
  exact he ▸ hh

theorem rowPatch_continuous (s : Finset ι) : Continuous (rowPatch s : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  apply continuous_pi
  intro i
  by_cases hi : i∈s
  · simpa only [rowPatch,Finset.piecewise,if_pos hi] using
      (continuous_apply i : Continuous (fun A : Matrix ι ι ℝ => A i))
  · simpa only [rowPatch,Finset.piecewise,if_neg hi] using
      (continuous_const : Continuous (fun _ : Matrix ι ι ℝ => (1 : Matrix ι ι ℝ) i))

theorem determinant_increment (A : Matrix ι ι ℝ) {t : ℝ} (ht : t≠0) :
    (Matrix.det (1+t • A)-1)/t =
       ∑ s ∈ (Finset.univ : Finset (Finset ι)).erase ∅, t^(s.card-1)*Matrix.det (rowPatch s A) := by
  classical
  rw [det_one_add_smul]
  have he : (∑ s : Finset ι, t^s.card*Matrix.det (rowPatch s A))-1 =
      ∑ s ∈ (Finset.univ : Finset (Finset ι)).erase ∅, t^s.card*Matrix.det (rowPatch s A) := by
    have h := Finset.sum_erase_add (s := (Finset.univ : Finset (Finset ι)))
      (fun s => t^s.card*Matrix.det (rowPatch s A)) (Finset.mem_univ ∅)
    have h0 : t^(∅ : Finset ι).card*Matrix.det (rowPatch ∅ A)=1 := by
      simp [rowPatch]
    change (∑ s ∈ (Finset.univ : Finset (Finset ι)).erase ∅, t^s.card*Matrix.det (rowPatch s A)) +
      t^(∅ : Finset ι).card*Matrix.det (rowPatch ∅ A) =
      (∑ s : Finset ι, t^s.card*Matrix.det (rowPatch s A)) at h
    rw [h0] at h
    exact sub_eq_of_eq_add h.symm
  rw [he,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s hs
  have h₁ : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hs))
  have hEq : s.card=s.card-1+1 := by omega
  conv_lhs => rw [hEq,pow_succ]
  field_simp [ht]

/-- The first-order determinant quotient for an arbitrary converging
sequence of normalized strain directions. Higher-order row terms
vanish uniformly along that sequence. -/
theorem tendsto_det_quotient {β : Type*} {l : Filter β} {t : β→ℝ}
    {A : β→Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ}
    (ht : Tendsto t l (𝓝 0)) (ht0 : ∀ᶠ k in l, t k≠0) (hA : Tendsto A l (𝓝 A₀)) :
    Tendsto (fun k => (Matrix.det (1+t k • A k)-1)/t k) l (𝓝 (Matrix.trace A₀)) := by
  classical
  let U := (Finset.univ : Finset (Finset ι)).erase ∅
  have hd : Continuous (Matrix.det : Matrix ι ι ℝ→ℝ) := by
    change Continuous (fun A : Matrix ι ι ℝ => A.det)
    simp only [Matrix.det_apply]
    apply continuous_finset_sum _
    intro σ _
    apply Continuous.const_smul
    exact continuous_finset_prod _ (fun i _ => (continuous_apply i).comp (continuous_apply (σ i)))
  have ht₁ : Tendsto (fun k => ∑ s ∈ U, (t k)^(s.card-1)*Matrix.det (rowPatch s (A k)))
      l (𝓝 (∑ s ∈ U, (0:ℝ)^(s.card-1)*Matrix.det (rowPatch s A₀))) := by
    exact tendsto_finset_sum _ (fun s _ => (ht.pow _).mul
      ((hd.comp (rowPatch_continuous s)).continuousAt.tendsto.comp hA))
  have hSum : (∑ s ∈ U, (0:ℝ)^(s.card-1)*Matrix.det (rowPatch s A₀)) = Matrix.trace A₀ := by
    let V := U.filter (fun s => s.card=1)
    have he : (∑ s ∈ U, (0:ℝ)^(s.card-1)*Matrix.det (rowPatch s A₀)) =
        ∑ s ∈ V, Matrix.det (rowPatch s A₀) := by
      rw [show V=U.filter (fun s => s.card=1) from rfl,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s hs
      by_cases h : s.card=1
      · simp [h]
      · have h₁ : 0 < s.card := Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hs))
        have hp : s.card-1≠0 := by omega
        simp [h,zero_pow hp]
    rw [he]
    have hV : V=(Finset.univ : Finset ι).image (fun i => {i}) := by
      ext s
      simp only [V,U,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_image,
        true_and]
      constructor
      · rintro ⟨_,hs⟩
        obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hs
        exact ⟨i,hi.symm⟩
      · rintro ⟨i,rfl⟩
        simp
    rw [hV,Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
    simp only [rowPatch_singleton_det,Matrix.trace,Matrix.diag_apply]
  rw [hSum] at ht₁
  apply ht₁.congr'
  filter_upwards [ht0] with k hk
  exact (determinant_increment (A k) hk).symm

#print axioms tendsto_det_quotient

end
end TSStack
