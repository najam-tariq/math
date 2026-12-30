import NT.MathematicalPhysics.Aklt.FiniteBondSlices

open Finset MvPolynomial
open scoped BigOperators Matrix

namespace AKLT.FiniteTensor

open SpinCasimir ManySite

variable {V : Type*} [Fintype V] [LinearOrder V]

def siteMerge (e : Bond V) (v : V) : V := if v=e.hi then e.lo else v

omit [Fintype V] in
theorem mergedVariable_eq (e : Bond V) (i : V × Bool) :
    mergedVariable e i = (siteMerge e i.1,i.2) := by
  rcases i with ⟨v,b⟩
  by_cases h : v=e.hi <;> simp [mergedVariable,siteMerge,h]

omit [Fintype V] in
theorem bondDiagonal_eq_rename (e : Bond V) :
    (bondDiagonal (K:=ℂ) e) = (rename (R:=ℂ) (mergedVariable e)).toRingHom := by
  apply ringHom_ext
  · intro r
    simp [bondDiagonal]
  · intro i
    simp [bondDiagonal]

noncomputable def mergedExponent (e : Bond V) {z : ℕ} (w : RawWord V z) :
    (V × Bool) →₀ ℕ := Finsupp.mapDomain (mergedVariable e) (wordExponent z w)

theorem mergedExponent_apply_sum (e : Bond V) {z : ℕ} (w : RawWord V z)
    (v : V) (b : Bool) :
    mergedExponent e w (v,b) =
      ∑ u, if siteMerge e u=v then bitCount z (occupation w u) b else 0 := by
  classical
  simp only [mergedExponent,wordExponent,Finsupp.mapDomain_finset_sum,Finsupp.mapDomain_add,
    Finsupp.mapDomain_single,Finsupp.finset_sum_apply,Finsupp.add_apply,mergedVariable_eq]
  apply sum_congr rfl
  intro u _
  rw [Finsupp.single_apply,Finsupp.single_apply]
  cases b <;> by_cases h : siteMerge e u=v <;> simp [h,bitCount]

theorem mergedExponent_lo (e : Bond V) {z : ℕ} (w : RawWord V z) (b : Bool) :
    mergedExponent e w (e.lo,b) =
      bitCount z (occupation w e.lo) b + bitCount z (occupation w e.hi) b := by
  classical
  rw [mergedExponent_apply_sum]
  have he (u : V) : (if siteMerge e u=e.lo then bitCount z (occupation w u) b else 0) =
      (if u=e.lo then bitCount z (occupation w u) b else 0) +
        (if u=e.hi then bitCount z (occupation w u) b else 0) := by
    by_cases hl : u=e.lo <;> by_cases hh : u=e.hi
    · exact (e.ne (hl.symm.trans hh)).elim
    · simp [siteMerge,hl,e.ne]
    · simp [siteMerge,hh,e.ne.symm]
    · simp [siteMerge,hl,hh]
  simp_rw [he,sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true]

theorem mergedExponent_hi (e : Bond V) {z : ℕ} (w : RawWord V z) (b : Bool) :
    mergedExponent e w (e.hi,b) = 0 := by
  rw [mergedExponent_apply_sum]
  have hn (u : V) : siteMerge e u ≠ e.hi := by
    by_cases h : u=e.hi <;> simp [siteMerge,h,e.ne]
  simp [hn]

theorem mergedExponent_other (e : Bond V) {z : ℕ} (w : RawWord V z)
    (v : V) (hl : v ≠ e.lo) (hh : v ≠ e.hi) (b : Bool) :
    mergedExponent e w (v,b) = bitCount z (occupation w v) b := by
  rw [mergedExponent_apply_sum]
  have he (u : V) : siteMerge e u=v ↔ u=v := by
    by_cases hu : u=e.hi
    · simp [siteMerge,hu,hl.symm,hh.symm]
    · simp [siteMerge,hu]
  simp_rw [he,Finset.sum_ite_eq',mem_univ,if_true]

omit [Fintype V] in
theorem pair_downCount (e : Bond V) {z : ℕ} (w : RawWord V z) :
    downCount (pair e w) = occupation w e.lo+occupation w e.hi := by
  have hL : (pair e w ∘ Sum.inl : Word (Fin z)) = w e.lo := by funext k; rfl
  have hR : (pair e w ∘ Sum.inr : Word (Fin z)) = w e.hi := by funext k; rfl
  rw [downCount_sum,hL,hR]
  rfl

/-- Merging the endpoint spinors identifies only their combined
occupation. The spectator occupation at every remaining vertex
can still be read separately. -/
theorem mergedExponent_eq_iff (e : Bond V) {z : ℕ} (w u : RawWord V z) :
    mergedExponent e w=mergedExponent e u ↔
      downCount (pair e w)=downCount (pair e u) ∧
        ∀ v : Outside e, downCount (outside e w v)=downCount (outside e u v) := by
  constructor
  · intro h
    constructor
    · rw [pair_downCount,pair_downCount]
      have he := DFunLike.congr_fun h (e.lo,false)
      rwa [mergedExponent_lo,mergedExponent_lo,show
        bitCount z (occupation w e.lo) false=occupation w e.lo from rfl] at he
    · intro v
      have hv := DFunLike.congr_fun h (v.val,false)
      rw [mergedExponent_other e w v v.property.1 v.property.2,
        mergedExponent_other e u v v.property.1 v.property.2] at hv
      exact hv
  · rintro ⟨hp,hq⟩
    rw [pair_downCount,pair_downCount] at hp
    ext j
    rcases j with ⟨v,b⟩
    by_cases hl : v=e.lo
    · subst v
      rw [mergedExponent_lo,mergedExponent_lo]
      cases b
      · exact hp
      · change z-occupation w e.lo+(z-occupation w e.hi) =
          z-occupation u e.lo+(z-occupation u e.hi)
        have h₁ := occupation_le w e.lo
        have h₂ := occupation_le w e.hi
        have h₃ := occupation_le u e.lo
        have h₄ := occupation_le u e.hi
        omega
    · by_cases hh : v=e.hi
      · subst v
        rw [mergedExponent_hi,mergedExponent_hi]
      · rw [mergedExponent_other e w v hl hh,mergedExponent_other e u v hl hh]
        exact congrArg (fun n => bitCount z n b) (hq ⟨v,hl,hh⟩)

theorem diagonal_tensorForm_eq_monomialSum (e : Bond V) {z : ℕ} (ψ : State V z) :
    bondDiagonal e (tensorForm z ψ) =
      ∑ w, monomial (mergedExponent e w) (ψ w) := by
  simp only [bondDiagonal_eq_rename,tensorForm,map_sum]
  apply sum_congr rfl
  intro w _
  exact rename_monomial _ _ _

theorem coeff_diagonal_tensorForm (e : Bond V) {z : ℕ} (ψ : State V z)
    (d : (V × Bool) →₀ ℕ) :
    coeff d (bondDiagonal e (tensorForm z ψ)) =
      ∑ w ∈ univ.filter (fun w => mergedExponent e w=d), ψ w := by
  classical
  rw [diagonal_tensorForm_eq_monomialSum]
  simp only [coeff_sum,coeff_monomial,Finset.sum_filter]

noncomputable def spectatorBucket (e : Bond V) {z : ℕ} (a : Spectators e z) :
    Finset (Spectators e z) := by
  classical
  exact univ.filter (fun b => ∀ v : Outside e, downCount (b v)=downCount (a v))

theorem mem_spectatorBucket (e : Bond V) {z : ℕ} (a b : Spectators e z) :
    b ∈ spectatorBucket e a ↔ ∀ v : Outside e, downCount (b v)=downCount (a v) := by
  classical
  simp [spectatorBucket]

theorem coeff_diagonal_occupied (e : Bond V) {z : ℕ} (ψ : State V z)
    (a : Spectators e z) (p : Word (PairSlots z)) :
    coeff (mergedExponent e (glue e a p)) (bondDiagonal e (tensorForm z ψ)) =
      ∑ b ∈ spectatorBucket e a, ∑ q ∈ SpinCasimir.weightFiber (downCount p),
        sectionState e ψ b q := by
  classical
  rw [coeff_diagonal_tensorForm,Finset.sum_filter,← (bondSplit e z).sum_comp]
  simp only [Fintype.sum_prod_type,bondSplit,Equiv.coe_fn_mk,mergedExponent_eq_iff,
    pair_glue,outside_glue,spectatorBucket,weightFiber,Finset.sum_filter,sectionState]
  apply sum_congr rfl
  intro b _
  by_cases hb : ∀ v : Outside e, downCount (b v)=downCount (a v)
  · simp only [hb,forall_true_iff,and_true,if_true]
  · simp only [hb,and_false,if_false,sum_const_zero]

/-- The full finite tensor's bond projector vanishes exactly when
the literal many-variable bond diagonal vanishes. A realized
spectator occupation has a positive multiplicity, and local
symmetry makes the projected pair bucket constant across it. -/
theorem fullBondMatrix_kernel_iff_diagonal (e : Bond V) {z : ℕ} (ψ : State V z)
    (hψ : LocalSymmetry ψ) :
    fullBondMatrix e z *ᵥ ψ = 0 ↔ bondDiagonal e (tensorForm z ψ)=0 := by
  classical
  rw [fullBondMatrix_kernel_iff_sections]
  constructor
  · intro h
    ext d
    rw [coeff_zero]
    by_cases hd : ∃ w : RawWord V z, mergedExponent e w=d
    · obtain ⟨w,rfl⟩ := hd
      rw [← glue_split e w,coeff_diagonal_occupied]
      apply sum_eq_zero
      intro b _
      exact (maxSpinProjector_kernel _).mp (h b) _
    · rw [coeff_diagonal_tensorForm]
      refine sum_eq_zero (fun w hw => ?_)
      exact (hd ⟨w,(mem_filter.mp hw).2⟩).elim
  · intro h a
    apply (maxSpinProjector_kernel _).mpr
    intro k
    by_cases hk : (weightFiber k : Finset (Word (PairSlots z))).Nonempty
    · obtain ⟨q,hq⟩ := hk
      have hqk := (mem_weightFiber q k).mp hq
      have he := coeff_diagonal_occupied e ψ a q
      rw [h,coeff_zero,hqk] at he
      have hm : a ∈ spectatorBucket e a := (mem_spectatorBucket e a a).mpr (fun _ => rfl)
      have hconst (b : Spectators e z) (hb : b ∈ spectatorBucket e a) :
          sectionState e ψ b=sectionState e ψ a :=
        spectators_count_constant e hψ b a ((mem_spectatorBucket e a b).mp hb)
      have hterm (b : Spectators e z) (hb : b ∈ spectatorBucket e a) :
          (∑ q ∈ weightFiber k, sectionState e ψ b q) =
            ∑ q ∈ weightFiber k, sectionState e ψ a q := by rw [hconst b hb]
      rw [sum_congr rfl hterm,sum_const,nsmul_eq_mul] at he
      have hn : ((spectatorBucket e a).card:ℂ)≠0 := by
        exact_mod_cast card_ne_zero.mpr (⟨a,hm⟩ : (spectatorBucket e a).Nonempty)
      exact (mul_eq_zero.mp he.symm).resolve_left hn
    · rw [Finset.not_nonempty_iff_eq_empty.mp hk,sum_empty]

theorem fullBondMatrix_kernel_iff_singlet (e : Bond V) {z : ℕ} (ψ : State V z)
    (hψ : LocalSymmetry ψ) :
    fullBondMatrix e z *ᵥ ψ = 0 ↔ singlet e ∣ tensorForm z ψ :=
  (fullBondMatrix_kernel_iff_diagonal e ψ hψ).trans
    (bondDiagonal_kernel_iff e (tensorForm_site_degree ψ e.hi))

#print axioms mergedExponent_eq_iff
#print axioms coeff_diagonal_occupied
#print axioms fullBondMatrix_kernel_iff_diagonal
#print axioms fullBondMatrix_kernel_iff_singlet

end AKLT.FiniteTensor
