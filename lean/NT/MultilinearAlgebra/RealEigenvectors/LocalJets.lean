import NT.MultilinearAlgebra.RealEigenvectors.SmallCoordinate
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow

open Filter Set
open scoped BigOperators Topology

namespace Qi.RealConstruction

section Local

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_jet_comp_at {f : E → F} {g : F → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x))
    {C D : ℝ} {k : ℕ} (hk : k ≤ 2)
    (hC : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f x‖ ≤ D^i) :
    ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤ (k.factorial:ℝ)*C*D^k := by
  obtain ⟨u,hu,hxu,hfu⟩ := hf.contDiffOn' le_rfl (by norm_num)
  obtain ⟨v,hv,hxv,hgv⟩ := hg.contDiffOn' le_rfl (by norm_num)
  simp only [Set.insert_eq_of_mem (Set.mem_univ _),Set.univ_inter] at hfu hgv
  have hpre : f ⁻¹' v ∈ 𝓝 x := hf.continuousAt (hv.mem_nhds hxv)
  obtain ⟨s,hsub,hs,hxs⟩ := mem_nhds_iff.mp (inter_mem (hu.mem_nhds hxu) hpre)
  have hfs := hfu.mono (hsub.trans inter_subset_left)
  have hmaps : MapsTo f s v := hsub.trans inter_subset_right
  have hh i := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) i hs hxs
  have hh' i := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := g) i hv hxv
  have h := norm_iteratedFDerivWithin_comp_le hgv hfs (by exact_mod_cast hk)
    hv.uniqueDiffOn hs.uniqueDiffOn hmaps hxs
    (fun i hi => (hh' i).symm ▸ hC i hi)
    (fun i h₁ hi => (hh i).symm ▸ hD i h₁ hi)
  simpa only [iteratedFDerivWithin_of_isOpen k hs hxs] using h

theorem norm_jet_comp_two {f : E → F} {g : F → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x))
    {C D : ℝ} (hCn : 0 ≤ C) (hDn : 1 ≤ D) {k : ℕ} (hk : k ≤ 2)
    (hC : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i f x‖ ≤ D) :
    ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤ 2*C*D^2 := by
  apply (norm_jet_comp_at hf hg (C := C) (D := D) hk (fun i hi => hC i (hi.trans hk)) ?_).trans
  · have hfac : (k.factorial:ℝ) ≤ 2 := by interval_cases k <;> norm_num [Nat.factorial]
    have hpow := pow_le_pow_right₀ hDn hk
    gcongr
  · intro i hi hiv
    exact (hD i hi (hiv.trans hk)).trans (by simpa using pow_le_pow_right₀ hDn hi)

theorem norm_jet_mul_at {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfa : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k f x‖ ≤ a)
    (hgb : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k g x‖ ≤ b) {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun z => f z*g z) x‖ ≤ 4*a*b := by
  obtain ⟨u,hu,hxu,hfu⟩ := hf.contDiffOn' le_rfl (by norm_num)
  obtain ⟨v,hv,hxv,hgv⟩ := hg.contDiffOn' le_rfl (by norm_num)
  simp only [Set.insert_eq_of_mem (Set.mem_univ _),Set.univ_inter] at hfu hgv
  let s := u ∩ v
  have hs : IsOpen s := hu.inter hv
  have hx : x ∈ s := ⟨hxu,hxv⟩
  have h := norm_iteratedFDerivWithin_mul_le (hfu.mono (show s ⊆ u from inter_subset_left))
    (hgv.mono (show s ⊆ v from inter_subset_right)) hs.uniqueDiffOn hx (n := k) (by exact_mod_cast hk)
  have he (i : ℕ) (F : E → ℝ) :
      iteratedFDerivWithin ℝ i F s x=iteratedFDeriv ℝ i F x :=
    iteratedFDerivWithin_of_isOpen i hs hx
  simp only [he] at h
  apply h.trans
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)*a*b := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      gcongr
      · exact hfa i (hi'.trans hk)
      · exact hgb (k-i) ((Nat.sub_le _ _).trans hk)
    _ = (2:ℝ)^k*a*b := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      norm_num
    _ ≤ _ := by
      have h₂ : (2:ℝ)^k ≤ 4 := by interval_cases k <;> norm_num
      gcongr

theorem compact_local_derivative_bound {s : Set E} (hs : IsCompact s) {f : E → F}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 2 f x) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x ∈ s, ∀ k ≤ 2, ‖iteratedFDeriv ℝ k f x‖ ≤ A := by
  have ex (k : ℕ) (hk : k ≤ 2) :
      ∃ B : ℝ, ∀ x ∈ s, ‖iteratedFDeriv ℝ k f x‖ ≤ B := by
    apply hs.exists_bound_of_continuousOn
    intro x hx
    obtain ⟨u,hu,hxu,hfu⟩ := (hf x hx).contDiffOn' le_rfl (by norm_num)
    simp only [Set.insert_eq_of_mem (Set.mem_univ _),Set.univ_inter] at hfu
    have hc := hfu.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hu.uniqueDiffOn
    have heq := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) k hu
    exact ((hc.congr heq.symm).continuousAt (hu.mem_nhds hxu)).continuousWithinAt
  obtain ⟨a₀,h₀⟩ := ex 0 (by decide)
  obtain ⟨a₁,h₁⟩ := ex 1 (by decide)
  obtain ⟨a₂,h₂⟩ := ex 2 (by decide)
  refine ⟨max 1 (max a₀ (max a₁ a₂)),le_max_left _ _,?_⟩
  intro x hx k hk
  interval_cases k
  · exact (h₀ x hx).trans (le_max_of_le_right (le_max_left _ _))
  · exact (h₁ x hx).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  · exact (h₂ x hx).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

end Local

theorem jet_one_div_bound {y : ℝ} (hy : 1 ≤ y) {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun y : ℝ => 1/y) y‖ ≤ 2 := by
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  have h := iteratedDerivWithin_one_div (𝕜 := ℝ) k isOpen_univ (mem_univ y)
  rw [iteratedDerivWithin_univ] at h
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,h,Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,
    abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have hz : |y^(-1-(k:ℤ))| ≤ 1 := by
    have hpow : y^(-1-(k:ℤ)) ≤ y^(0:ℤ) := zpow_le_zpow_right₀ hy (by omega)
    simpa only [abs_of_nonneg (zpow_nonneg hy₀.le _),zpow_zero] using hpow
  have hfac : (k.factorial:ℝ) ≤ 2 := by interval_cases k <;> norm_num [Nat.factorial]
  exact (mul_le_mul hfac hz (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)

section Bounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_jet_inv_at {D : E → ℝ} {x : E}
    (hD : ContDiffAt ℝ 2 D x) (hx : 1 ≤ D x) {M : ℝ} (hM : 1 ≤ M)
    (hb : ∀ k, 1 ≤ k → k ≤ 2 → ‖iteratedFDeriv ℝ k D x‖ ≤ M) {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun y => 1/D y) x‖ ≤ 4*M^2 := by
  have houter : ContDiffAt ℝ 2 (fun y : ℝ => 1/y) (D x) :=
    contDiffAt_const.div contDiffAt_id (zero_lt_one.trans_le hx).ne'
  simpa only [Function.comp_def,show (2:ℝ)*2=4 by norm_num] using
    norm_jet_comp_two hD houter (by norm_num) hM hk (fun i hi => jet_one_div_bound hx hi) hb

end Bounded

#print axioms norm_jet_comp_at
#print axioms compact_local_derivative_bound
#print axioms norm_jet_inv_at

end Qi.RealConstruction
