import NT.MathematicalPhysics.Aklt.SpinCasimir
import NT.MathematicalPhysics.Aklt.Singlet

open Finset Complex
open scoped BigOperators ComplexConjugate Matrix

namespace AKLT.SpinCasimir

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Number of down-spin tensor factors in a computational basis word. -/
def downCount (w : Word ι) : ℕ := (univ.filter (fun i => w i = true)).card

omit [DecidableEq ι] in
theorem downCount_perm (w : Word ι) (p : Equiv.Perm ι) :
    downCount (w ∘ p) = downCount w := by
  simpa only [downCount,card_eq_sum_ones,sum_filter,Function.comp_apply] using
    Equiv.sum_comp p (fun i => if w i = true then (1:ℕ) else 0)

private def downSet (w : Word ι) : Set ι := {i | w i = true}

private instance (w : Word ι) : DecidablePred (fun i => i ∈ downSet w) :=
  fun i => inferInstanceAs (Decidable (w i = true))

omit [DecidableEq ι] in
private theorem downSet_card (w : Word ι) : Fintype.card (downSet w) = downCount w := by
  classical
  let S := univ.filter (fun i => w i=true)
  have he : (↑S : Set ι) = downSet w := by ext i; simp [S,downSet]
  change Fintype.card (downSet w) = S.card
  have he' : (↑S : Set ι) ≃ downSet w := Equiv.setCongr he
  exact (Fintype.card_congr he').symm.trans (Fintype.card_coe _)

/-- Equal down counts describe exactly the orbits of words under
permutations of the factors. Match the true fibres and their complements. -/
theorem exists_perm_of_count_eq (u w : Word ι) (h : downCount u = downCount w) :
    ∃ p : Equiv.Perm ι, w ∘ p = u := by
  classical
  have hTrue : Fintype.card (downSet u) = Fintype.card (downSet w) := by
    rw [downSet_card,downSet_card,h]
  have hc (f : Word ι) :
      Fintype.card (downSet f) + Fintype.card ((downSet f)ᶜ : Set ι) = Fintype.card ι := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.Set.sumCompl (downSet f))
  have hFalse : Fintype.card ((downSet u)ᶜ : Set ι) = Fintype.card ((downSet w)ᶜ : Set ι) := by
    have h₁ := hc u
    have h₂ := hc w
    omega
  let a := Fintype.equivOfCardEq hTrue
  let b := Fintype.equivOfCardEq hFalse
  let p := (Equiv.Set.sumCompl (downSet u)).symm.trans ((a.sumCongr b).trans
    (Equiv.Set.sumCompl (downSet w)))
  refine ⟨p,?_⟩
  funext i
  by_cases hi : i ∈ downSet u
  · have hpi : p i ∈ downSet w := by
      change (Equiv.Set.sumCompl (downSet w))
        ((a.sumCongr b) ((Equiv.Set.sumCompl (downSet u)).symm i)) ∈ _
      rw [Equiv.Set.sumCompl_symm_apply_of_mem hi]
      exact (a ⟨i,hi⟩).property
    change w (p i)=u i
    exact (show w (p i)=true from hpi).trans (show u i=true from hi).symm
  · have hpi : p i ∉ downSet w := by
      change (Equiv.Set.sumCompl (downSet w))
        ((a.sumCongr b) ((Equiv.Set.sumCompl (downSet u)).symm i)) ∉ _
      rw [Equiv.Set.sumCompl_symm_apply_of_notMem hi]
      exact (b ⟨i,hi⟩).property
    change w (p i)=u i
    exact (Bool.eq_false_of_not_eq_true hpi).trans (Bool.eq_false_of_not_eq_true hi).symm

theorem perm_invariant_of_exchange (ψ : Amplitude ι)
    (h : ∀ i j w, ψ (exchange i j w) = ψ w) (g : Equiv.Perm ι) (w : Word ι) :
    ψ (w ∘ g) = ψ w := by
  induction g using Equiv.Perm.swap_induction_on generalizing w with
  | one => rfl
  | swap_mul g i j _ ih =>
    change ψ ((exchange i j w) ∘ g) = _
    rw [ih,h]

/-- The maximum total-spin subspace consists of functions constant
on each down-count fibre. -/
theorem maximum_sector_iff_downCount (ψ : Amplitude ι) :
    (∀ w, fourCasimir ψ w = maximumCasimir ι*ψ w) ↔
      ∀ u w, downCount u=downCount w → ψ u=ψ w := by
  rw [maximum_sector_iff]
  constructor
  · intro h u w hc
    obtain ⟨p,hp⟩ := exists_perm_of_count_eq u w hc
    rw [← hp]
    exact perm_invariant_of_exchange ψ h p w
  · intro h i j w
    exact h _ _ (downCount_perm w _)

def weightFiber (k : ℕ) : Finset (Word ι) := univ.filter (fun w => downCount w = k)

theorem mem_weightFiber (w : Word ι) (k : ℕ) : w ∈ weightFiber k ↔ downCount w=k := by
  simp [weightFiber]

theorem weightFiber_card_ne (w : Word ι) : ((weightFiber (ι:=ι) (downCount w)).card : ℂ) ≠ 0 := by
  exact_mod_cast (card_ne_zero.mpr ⟨w,(mem_weightFiber _ _).mpr rfl⟩)

/-- Matrix of the orthogonal projection onto the weight-constant
subspace, in the original orthonormal word basis. -/
noncomputable def maxSpinProjector : Matrix (Word ι) (Word ι) ℂ :=
  fun u w => if downCount w=downCount u then ((weightFiber (ι:=ι) (downCount u)).card : ℂ)⁻¹ else 0

theorem maxSpinProjector_mulVec (ψ : Amplitude ι) (u : Word ι) :
    (maxSpinProjector *ᵥ ψ) u =
      ((weightFiber (ι:=ι) (downCount u)).card : ℂ)⁻¹ * ∑ w ∈ weightFiber (ι:=ι) (downCount u), ψ w := by
  simp only [Matrix.mulVec, dotProduct,maxSpinProjector,ite_mul,zero_mul,
    ←sum_filter,←mul_sum,weightFiber]

theorem maxSpinProjector_hermitian : (maxSpinProjector : Matrix (Word ι) (Word ι) ℂ)ᴴ =
    maxSpinProjector := by
  ext u w
  rw [Matrix.conjTranspose_apply]
  by_cases h : downCount w=downCount u
  · rw [maxSpinProjector,maxSpinProjector,if_pos h.symm,if_pos h,← h]
    simp
  · simp [maxSpinProjector,h,Ne.symm h]

theorem maxSpinProjector_range (ψ : Amplitude ι) :
    ∀ w, fourCasimir (maxSpinProjector *ᵥ ψ) w =
      maximumCasimir ι * (maxSpinProjector *ᵥ ψ) w := by
  apply (maximum_sector_iff_downCount _).mpr
  intro u w h
  rw [maxSpinProjector_mulVec,maxSpinProjector_mulVec,h]

theorem maxSpinProjector_fixes (ψ : Amplitude ι)
    (hψ : ∀ w, fourCasimir ψ w = maximumCasimir ι*ψ w) :
    maxSpinProjector *ᵥ ψ = ψ := by
  have h := (maximum_sector_iff_downCount ψ).mp hψ
  funext w
  rw [maxSpinProjector_mulVec]
  have he : (∑ u ∈ weightFiber (ι:=ι) (downCount w), ψ u) =
      ((weightFiber (ι:=ι) (downCount w)).card : ℂ)*ψ w := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply sum_congr rfl
    exact fun u hu => h u w ((mem_weightFiber _ _).mp hu)
  rw [he,←mul_assoc,inv_mul_cancel₀ (weightFiber_card_ne w),one_mul]

theorem maxSpinProjector_idempotent : (maxSpinProjector : Matrix (Word ι) (Word ι) ℂ) *
    maxSpinProjector = maxSpinProjector := by
  apply Matrix.ext_of_mulVec_single
  intro ψ
  rw [← Matrix.mulVec_mulVec]
  exact maxSpinProjector_fixes _ (maxSpinProjector_range (Pi.single ψ 1))

theorem maxSpinProjector_kernel (ψ : Amplitude ι) :
    maxSpinProjector *ᵥ ψ = 0 ↔ ∀ k, ∑ w ∈ (weightFiber k : Finset (Word ι)), ψ w = 0 := by
  constructor
  · intro h k
    by_cases he : (weightFiber k : Finset (Word ι)).Nonempty
    · obtain ⟨w,hw⟩ := he
      have hwc := (mem_weightFiber w k).mp hw
      have hs := congrFun h w
      rw [maxSpinProjector_mulVec,Pi.zero_apply] at hs
      exact hwc ▸ (mul_eq_zero.mp hs).resolve_left (inv_ne_zero (weightFiber_card_ne w))
    · rw [Finset.not_nonempty_iff_eq_empty.mp he,sum_empty]
  · intro h
    funext w
    rw [maxSpinProjector_mulVec,h,mul_zero,Pi.zero_apply]

#print axioms maximum_sector_iff_downCount
#print axioms maxSpinProjector_hermitian
#print axioms maxSpinProjector_idempotent
#print axioms maxSpinProjector_kernel

end AKLT.SpinCasimir
