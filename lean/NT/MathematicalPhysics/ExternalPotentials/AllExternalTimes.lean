import NT.MathematicalPhysics.ExternalPotentials.MixedTauIdentity
import Mathlib.RingTheory.MvPowerSeries.Basic

namespace KontsevichExternal

open KontsevichPotential PowerSeries
open scoped BigOperators PowerSeries NNReal

noncomputable section

/-- The variable of index j is the source's T_(2j+1). -/
def oddExternalWeight (d : ℕ →₀ ℕ) : ℕ :=
  ∑ j ∈ d.support, (2*j+1)*d j

theorem oddExternalWeight_low_support (d : ℕ →₀ ℕ) (h : oddExternalWeight d≤4)
    {j : ℕ} (hj : 2≤j) : d j=0 := by
  by_contra! hd
  have hmem : j ∈ d.support := Finsupp.mem_support_iff.mpr hd
  have hle : (2*j+1)*d j ≤ oddExternalWeight d := by
    unfold oddExternalWeight
    exact Finset.single_le_sum (f := fun i => (2*i+1)*d i) (fun _ _ => Nat.zero_le _) hmem
  have hg : 2*j+1 ≤ (2*j+1)*d j := Nat.le_mul_of_pos_right (2*j+1) (Nat.pos_of_ne_zero hd)
  omega

theorem oddExternalWeight_low (d : ℕ →₀ ℕ) (h : oddExternalWeight d≤4) :
    oddExternalWeight d=d 0+3*d 1 := by
  have hsub : d.support ⊆ ({0,1} : Finset ℕ) := by
    intro j hj
    have hg : j<2 := by
      by_contra! hx
      exact (Finsupp.mem_support_iff.mp hj) (oddExternalWeight_low_support d h hx)
    have he : j=0 ∨ j=1 := by omega
    rcases he with rfl | rfl <;> simp
  unfold oddExternalWeight
  calc
    _ = ∑ j ∈ ({0,1}:Finset ℕ), (2*j+1)*d j := by
      apply Finset.sum_subset hsub
      intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi,mul_zero]
    _ = _ := by norm_num [Finset.sum_pair]

/-- Restriction to T₁,T₃ by setting all higher hierarchy times to zero. -/
def independentTimeSlice (Z : MvPowerSeries ℕ ℂ) : Series :=
  PowerSeries.mk fun i => PowerSeries.mk fun j =>
    MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) Z

@[simp] theorem coefficient_independentTimeSlice (i j : ℕ) (Z : MvPowerSeries ℕ ℂ) :
    coefficient i j (independentTimeSlice Z)=
      MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) Z := by
  simp [coefficient,independentTimeSlice]

theorem oddExternalWeight_twoTime (i j : ℕ) :
    oddExternalWeight (Finsupp.single 0 i+Finsupp.single 1 j)=i+3*j := by
  let d : ℕ →₀ ℕ := Finsupp.single 0 i+Finsupp.single 1 j
  have hsub : d.support ⊆ ({0,1} : Finset ℕ) := by
    intro k hk
    by_contra h
    have h0 : (0:ℕ)≠k := by
      intro he
      exact h (by simp [← he])
    have h1 : (1:ℕ)≠k := by
      intro he
      exact h (by simp [← he])
    apply (Finsupp.mem_support_iff.mp hk)
    simp [d,h0,h1]
  change (∑ k ∈ d.support, (2*k+1)*d k)=_
  calc
    _ = ∑ k ∈ ({0,1}:Finset ℕ), (2*k+1)*d k := by
      apply Finset.sum_subset hsub
      intro k _ hk
      rw [Finsupp.notMem_support_iff.mp hk,mul_zero]
    _ = _ := by norm_num [Finset.sum_pair,d]

/-- Enumerating just these two times is exhaustive for the degrees used,
even when there are arbitrarily many independent hierarchy times. -/
theorem oddExternalWeight_low_iff (d : ℕ →₀ ℕ) {k : ℕ} (hk : k≤4) :
    oddExternalWeight d=k ↔
      ∃ j ∈ Finset.range (k/3+1), d=Finsupp.single 0 (k-3*j)+Finsupp.single 1 j := by
  constructor
  · intro h
    have hh : oddExternalWeight d≤4 := h.trans_le hk
    have he := oddExternalWeight_low d hh
    refine ⟨d 1,Finset.mem_range.mpr (by omega),?_⟩
    have h0 : k-3*d 1=d 0 := by omega
    rw [h0]
    ext q
    by_cases e0 : q=0
    · subst q
      simp
    by_cases e1 : q=1
    · subst q
      simp
    · have hq : 2≤q := by omega
      have hq0 := oddExternalWeight_low_support d hh hq
      simp [hq0,Ne.symm e0,Ne.symm e1]
  · rintro ⟨j,hj,rfl⟩
    rw [oddExternalWeight_twoTime]
    have hd : j<k/3+1 := Finset.mem_range.mp hj
    omega

/-- All independent-time coefficients of the true tau series of weights up
to four must pull back to the normalized matrix integral. -/
def AiryTauAgreement {n : ℕ} (lam : Fin n → ℝ≥0) (a u : ℂ)
    (Z : MvPowerSeries ℕ ℂ) : Prop :=
  ∀ k : ℕ, k≤4 →
    coeff k (airyTimeRay lam (independentTimeSlice Z))=coeff k (mixedWeightTau lam a u)

/-- A necessary part of the exact printed prediction: at the two fixed
potential coefficients s₀=s₂=1, with every other sⱼ=0, its first
bilinear identity must hold in the independent external times. -/
theorem conjecture31_fixed_mixed_specialization_false :
    ¬ ∃ Z : MvPowerSeries ℕ ℂ,
      (∀ (n : ℕ) (lam : Fin n → ℝ≥0), (∀ i, 0<lam i) → AiryTauAgreement lam 1 1 Z) ∧
      kdvResidual (independentTimeSlice Z)=0 := by
  rintro ⟨Z,hZ,h0⟩
  have h1 : MixedAiryTauJet 1 1 (independentTimeSlice Z) := hZ
  have ht := mixed_airy_bilinear_residual h1
  simp [h0,coefficient] at ht

#print axioms oddExternalWeight_low_iff
#print axioms conjecture31_fixed_mixed_specialization_false

end
end KontsevichExternal
