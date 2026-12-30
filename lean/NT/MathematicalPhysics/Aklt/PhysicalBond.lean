import NT.MathematicalPhysics.Aklt.WordProjector
import NT.MathematicalPhysics.Aklt.LatticeDiagonal

open Finset MvPolynomial
open scoped BigOperators Matrix

namespace AKLT.SpinCasimir

abbrev PairSlots (z : ℕ) := Fin z ⊕ Fin z

theorem downCount_sum {z : ℕ} (w : Word (PairSlots z)) :
    downCount w = downCount (w ∘ Sum.inl) + downCount (w ∘ Sum.inr) := by
  simp only [downCount,card_eq_sum_ones,sum_filter,Function.comp_apply,Fintype.sum_sum_type]
  rfl

theorem downCount_le_card {ι : Type*} [Fintype ι] (w : Word ι) :
    downCount w ≤ Fintype.card ι := by
  unfold downCount
  exact card_le_univ _

/-- Symmetrized spin-half realization of the two local spin-z/2
factors. The two conditions are independent left and right exchanges. -/
def LocallySymmetric {z : ℕ} (ψ : Amplitude (PairSlots z)) : Prop :=
  (∀ i j : Fin z, ∀ w, ψ (exchange (Sum.inl i) (Sum.inl j) w)=ψ w) ∧
  (∀ i j : Fin z, ∀ w, ψ (exchange (Sum.inr i) (Sum.inr j) w)=ψ w)

theorem pairCasimir_value (z : ℕ) :
    maximumCasimir (PairSlots z) = 4*(z:ℂ)*((z:ℂ)+1) := by
  simp only [maximumCasimir,Fintype.card_sum,Fintype.card_fin,Nat.cast_add]
  ring

theorem exchange_pair_left {z : ℕ} (a b : Word (Fin z)) (i j : Fin z) :
    exchange (Sum.inl i) (Sum.inl j) (Sum.elim a b) = Sum.elim (exchange i j a) b := by
  funext k
  cases k with
  | inl k => by_cases h : k=i <;> by_cases h' : k=j <;>
      simp [exchange,Equiv.swap_apply_def,Function.comp_apply,h,h']
  | inr k => simp [exchange,Equiv.swap_apply_def,Function.comp_apply]

theorem exchange_pair_right {z : ℕ} (a b : Word (Fin z)) (i j : Fin z) :
    exchange (Sum.inr i) (Sum.inr j) (Sum.elim a b) = Sum.elim a (exchange i j b) := by
  funext k
  cases k with
  | inl k => simp [exchange,Equiv.swap_apply_def,Function.comp_apply]
  | inr k => by_cases h : k=i <;> by_cases h' : k=j <;>
      simp [exchange,Equiv.swap_apply_def,Function.comp_apply,h,h']

/-- The two separate symmetry conditions are exactly the local
spin-z/2 Casimir conditions on all slices of the pair wavefunction. -/
theorem locallySymmetric_iff_local_maximum {z : ℕ} (ψ : Amplitude (PairSlots z)) :
    LocallySymmetric ψ ↔
      (∀ b a : Word (Fin z), fourCasimir (fun u => ψ (Sum.elim u b)) a =
        maximumCasimir (Fin z)*ψ (Sum.elim a b)) ∧
      (∀ a b : Word (Fin z), fourCasimir (fun u => ψ (Sum.elim a u)) b =
        maximumCasimir (Fin z)*ψ (Sum.elim a b)) := by
  constructor
  · rintro ⟨hl,hr⟩
    constructor
    · intro b
      apply (maximum_sector_iff _).mpr
      intro i j a
      rw [← exchange_pair_left]
      exact hl i j _
    · intro a
      apply (maximum_sector_iff _).mpr
      intro i j b
      rw [← exchange_pair_right]
      exact hr i j _
  · rintro ⟨hl,hr⟩
    have he (w : Word (PairSlots z)) : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by
      funext k
      cases k <;> rfl
    constructor
    · intro i j w
      nth_rewrite 1 2 [← he w]
      rw [exchange_pair_left]
      exact (maximum_sector_iff _).mp (hl _) i j _
    · intro i j w
      nth_rewrite 1 2 [← he w]
      rw [exchange_pair_right]
      exact (maximum_sector_iff _).mp (hr _) i j _

theorem maxSpinProjector_locally_symmetric {z : ℕ} (ψ : Amplitude (PairSlots z)) :
    LocallySymmetric (maxSpinProjector *ᵥ ψ) := by
  have h := (maximum_sector_iff _).mp (maxSpinProjector_range ψ)
  exact ⟨fun i j w => h _ _ w,fun i j w => h _ _ w⟩

variable {V : Type*} [LinearOrder V]

noncomputable def pairMonomial (e : ManySite.Bond V) (z a b : ℕ) :
    ManySite.SpinPoly V ℂ :=
  X (e.lo,false)^a * X (e.lo,true)^(z-a) * X (e.hi,false)^b * X (e.hi,true)^(z-b)

noncomputable def mergedMonomial (e : ManySite.Bond V) (z k : ℕ) :
    ManySite.SpinPoly V ℂ :=
  X (e.lo,false)^k * X (e.lo,true)^(2*z-k)

/-- The binary form obtained by contracting the computational-basis
amplitudes with a spinor in every slot of its site. Identical words
within a count fibre contribute to the same actual monomial. -/
noncomputable def physicalBondForm (e : ManySite.Bond V) (z : ℕ)
    (ψ : Amplitude (PairSlots z)) : ManySite.SpinPoly V ℂ :=
  ∑ w, C (ψ w) * pairMonomial e z (downCount (w ∘ Sum.inl)) (downCount (w ∘ Sum.inr))

theorem diagonal_pairMonomial (e : ManySite.Bond V) (z a b : ℕ) (ha : a≤z) (hb : b≤z) :
    ManySite.bondDiagonal e (pairMonomial e z a b) = mergedMonomial e z (a+b) := by
  have he : z-a+(z-b)=2*z-(a+b) := by omega
  simp only [pairMonomial,mergedMonomial,ManySite.bondDiagonal,map_mul,map_pow,
    eval₂Hom_X',ManySite.mergedVariable,e.ne,if_false,if_pos,←he,pow_add]
  ac_rfl

theorem diagonal_physicalBondForm (e : ManySite.Bond V) (z : ℕ)
    (ψ : Amplitude (PairSlots z)) :
    ManySite.bondDiagonal e (physicalBondForm e z ψ) =
      ∑ w, C (ψ w)*mergedMonomial e z (downCount w) := by
  unfold physicalBondForm
  simp only [map_sum,map_mul]
  apply sum_congr rfl
  intro w _
  have ha : downCount (w ∘ Sum.inl) ≤ z :=
    (downCount_le_card _).trans_eq (Fintype.card_fin z)
  have hb : downCount (w ∘ Sum.inr) ≤ z :=
    (downCount_le_card _).trans_eq (Fintype.card_fin z)
  rw [diagonal_pairMonomial e z _ _ ha hb,← downCount_sum]
  rw [ManySite.bondDiagonal,eval₂Hom_C]

/-- The affine chart is used only to read coefficients of the
already homogeneous diagonal, not to restrict admissible spinors. -/
noncomputable def coefficientChart (e : ManySite.Bond V) :
    ManySite.SpinPoly V ℂ →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i => if i=(e.lo,false) then Polynomial.X else 1)

theorem chart_mergedMonomial (e : ManySite.Bond V) (z k : ℕ) :
    coefficientChart e (mergedMonomial e z k) = Polynomial.X^k := by
  simp [coefficientChart,mergedMonomial]

theorem chart_physical_coeff (e : ManySite.Bond V) (z k : ℕ)
    (ψ : Amplitude (PairSlots z)) :
    (coefficientChart e (ManySite.bondDiagonal e (physicalBondForm e z ψ))).coeff k =
      ∑ w ∈ (weightFiber k : Finset (Word (PairSlots z))), ψ w := by
  rw [diagonal_physicalBondForm]
  have hC (r : ℂ) : coefficientChart e (C r) = Polynomial.C r := eval₂Hom_C _ _ _
  simp only [map_sum,map_mul,hC,Polynomial.finset_sum_coeff,
    chart_mergedMonomial,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow,mul_ite,mul_one,mul_zero,weightFiber,sum_filter]
  apply sum_congr rfl
  intro w _
  by_cases h : downCount w=k
  · simp [h]
  · simp [h,Ne.symm h]

/-- The physical maximum-spin projector on the two spin-z/2 factors
vanishes exactly when the literal bond diagonal polynomial vanishes.
The equivalence actually holds before restricting to the locally
symmetric subspace, and so holds on that subspace in particular. -/
theorem physical_projector_kernel_iff (e : ManySite.Bond V) (z : ℕ)
    (ψ : Amplitude (PairSlots z)) :
    maxSpinProjector *ᵥ ψ = 0 ↔ ManySite.bondDiagonal e (physicalBondForm e z ψ) = 0 := by
  rw [maxSpinProjector_kernel]
  constructor
  · intro hc
    rw [diagonal_physicalBondForm]
    let fs := range (2*z+1)
    have hm : ∀ w ∈ (univ : Finset (Word (PairSlots z))), downCount w ∈ fs := by
      intro w _
      apply mem_range.mpr
      have h := downCount_le_card w
      rw [Fintype.card_sum,Fintype.card_fin] at h
      omega
    rw [← sum_fiberwise_of_maps_to hm]
    apply sum_eq_zero
    intro k hk
    have he : ∀ w ∈ (univ : Finset (Word (PairSlots z))).filter (fun w => downCount w=k),
          C (ψ w)*mergedMonomial e z (downCount w) = C (ψ w)*mergedMonomial e z k := by
      intro w hw
      rw [(mem_filter.mp hw).2]
    rw [sum_congr rfl he,←sum_mul,←map_sum]
    change C (∑ w ∈ (weightFiber k : Finset (Word (PairSlots z))), ψ w) * _ = _
    rw [hc,map_zero,zero_mul]
  · intro h k
    have he := chart_physical_coeff e z k ψ
    rw [h,map_zero,Polynomial.coeff_zero] at he
    exact he.symm

/-- Two physical pair words with equal separate left and right
occupations have the same amplitude in the locally symmetric space. -/
theorem locallySymmetric_counts {z : ℕ} {ψ : Amplitude (PairSlots z)}
    (hψ : LocallySymmetric ψ) (u w : Word (PairSlots z))
    (hl : downCount (u ∘ Sum.inl)=downCount (w ∘ Sum.inl))
    (hr : downCount (u ∘ Sum.inr)=downCount (w ∘ Sum.inr)) :
    ψ u=ψ w := by
  obtain ⟨hL,hR⟩ := (locallySymmetric_iff_local_maximum ψ).mp hψ
  have he (a : Word (PairSlots z)) : Sum.elim (a ∘ Sum.inl) (a ∘ Sum.inr) = a := by
    funext k
    cases k <;> rfl
  calc
    ψ u = ψ (Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr)) := by rw [he]
    _ = ψ (Sum.elim (w ∘ Sum.inl) (u ∘ Sum.inr)) :=
      (maximum_sector_iff_downCount _).mp (hL (u ∘ Sum.inr)) _ _ hl
    _ = ψ (Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr)) :=
      (maximum_sector_iff_downCount _).mp (hR (w ∘ Sum.inl)) _ _ hr
    _ = ψ w := by rw [he]

noncomputable def pairExponent (e : ManySite.Bond V) (z a b : ℕ) : (V × Bool) →₀ ℕ :=
  Finsupp.single (e.lo,false) a + Finsupp.single (e.lo,true) (z-a) +
    Finsupp.single (e.hi,false) b + Finsupp.single (e.hi,true) (z-b)

theorem pairMonomial_as_monomial (e : ManySite.Bond V) (z a b : ℕ) :
    pairMonomial e z a b = monomial (pairExponent e z a b) 1 := by
  simp only [pairMonomial,pairExponent,X_pow_eq_monomial,monomial_mul,one_mul]

theorem pairExponent_eq_iff (e : ManySite.Bond V) (z a b a' b' : ℕ) :
    pairExponent e z a b = pairExponent e z a' b' ↔ a=a' ∧ b=b' := by
  constructor
  · intro h
    exact ⟨by simpa [pairExponent,Finsupp.add_apply,e.ne,e.ne.symm] using
              DFunLike.congr_fun h (e.lo,false),
      by simpa [pairExponent,Finsupp.add_apply,e.ne,e.ne.symm] using
              DFunLike.congr_fun h (e.hi,false)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def pairFiber (z a b : ℕ) : Finset (Word (PairSlots z)) :=
  univ.filter (fun w => downCount (w ∘ Sum.inl)=a ∧ downCount (w ∘ Sum.inr)=b)

theorem coeff_physicalBondForm (e : ManySite.Bond V) (z a b : ℕ)
    (ψ : Amplitude (PairSlots z)) :
    coeff (pairExponent e z a b) (physicalBondForm e z ψ) =
      ∑ w ∈ pairFiber z a b, ψ w := by
  classical
  simp only [physicalBondForm,coeff_sum,coeff_C_mul,pairMonomial_as_monomial,
    coeff_monomial,pairExponent_eq_iff,pairFiber,sum_filter]
  apply sum_congr rfl
  intro w _
  by_cases hl : downCount (w ∘ Sum.inl)=a <;> by_cases hr : downCount (w ∘ Sum.inr)=b <;>
    simp [hl,hr]

/-- The binary-form representation loses no physical pair state:
within each occupied weight fibre the amplitudes are constant, and
each represented coefficient is the amplitude times a positive count. -/
theorem physicalBondForm_zero_iff_of_local {z : ℕ} (e : ManySite.Bond V)
    (ψ : Amplitude (PairSlots z)) (hψ : LocallySymmetric ψ) :
    physicalBondForm e z ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro hp
    funext w
    let a := downCount (w ∘ Sum.inl)
    let b := downCount (w ∘ Sum.inr)
    let F := pairFiber z a b
    have hm : w ∈ F := by simp [F,pairFiber,a,b]
    have hz := coeff_physicalBondForm e z a b ψ
    rw [hp,coeff_zero] at hz
    have hterm (u : Word (PairSlots z)) (hu : u ∈ F) : ψ u=ψ w := by
      have hs : downCount (u ∘ Sum.inl)=a ∧ downCount (u ∘ Sum.inr)=b := by
        simpa [F,pairFiber] using hu
      exact locallySymmetric_counts hψ u w hs.1 hs.2
    rw [sum_congr rfl hterm,sum_const,nsmul_eq_mul] at hz
    have hcard : (F.card:ℂ) ≠ 0 := by
      exact_mod_cast (card_ne_zero.mpr ⟨w,hm⟩)
    exact (mul_eq_zero.mp hz.symm).resolve_left hcard
  · rintro rfl
    simp [physicalBondForm]

theorem downCount_threshold (z a : ℕ) (h : a≤z) :
    downCount (fun i : Fin z => decide (i.val<a)) = a := by
  by_cases he : a=z
  · subst a
    simp [downCount]
  · have hl : a<z := lt_of_le_of_ne h he
    have hs : (univ.filter (fun i : Fin z => decide (i.val<a)=true)) =
        Iio (⟨a,hl⟩ : Fin z) := by
      ext i
      simp [Fin.lt_def]
    exact (congrArg Finset.card hs).trans (Fin.card_Iio _)

theorem pairFiber_nonempty (z a b : ℕ) (ha : a≤z) (hb : b≤z) :
    (pairFiber z a b).Nonempty := by
  let u : Word (Fin z) := fun i => decide (i.val<a)
  let v : Word (Fin z) := fun i => decide (i.val<b)
  refine ⟨Sum.elim u v,?_⟩
  change (Sum.elim u v) ∈ pairFiber z a b
  simp only [pairFiber,mem_filter,mem_univ,true_and]
  exact ⟨downCount_threshold z a ha,downCount_threshold z b hb⟩

theorem locallySymmetric_of_counts {z : ℕ} {ψ : Amplitude (PairSlots z)}
    (h : ∀ u w, downCount (u ∘ Sum.inl)=downCount (w ∘ Sum.inl) →
      downCount (u ∘ Sum.inr)=downCount (w ∘ Sum.inr) → ψ u=ψ w) :
    LocallySymmetric ψ := by
  have he (w : Word (PairSlots z)) : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by
    funext k
    cases k <;> rfl
  have hL (a b : Word (Fin z)) : (Sum.elim a b ∘ Sum.inl : Word (Fin z)) = a := by
    funext i
    rfl
  have hR (a b : Word (Fin z)) : (Sum.elim a b ∘ Sum.inr : Word (Fin z)) = b := by
    funext i
    rfl
  constructor
  · intro i j w
    have hw := exchange_pair_left (w ∘ Sum.inl) (w ∘ Sum.inr) i j
    rw [he] at hw
    apply h
    · rw [hw,hL]
      exact downCount_perm (w ∘ Sum.inl) (Equiv.swap i j)
    · rw [hw,hR]
  · intro i j w
    have hw := exchange_pair_right (w ∘ Sum.inl) (w ∘ Sum.inr) i j
    rw [he] at hw
    apply h
    · rw [hw,hL]
    · rw [hw,hR]
      exact downCount_perm (w ∘ Sum.inr) (Equiv.swap i j)

/-- Every bidegree-(z,z) coefficient array is realized by the
two symmetric spin factors, with the exact fibre multiplicities
absorbed in the raw tensor amplitudes. -/
theorem physicalBondForm_coefficients_surjective (e : ManySite.Bond V) (z : ℕ)
    (c : ℕ → ℕ → ℂ) :
    ∃ ψ : Amplitude (PairSlots z), LocallySymmetric ψ ∧
      ∀ a b : ℕ, a≤z → b≤z →
        coeff (pairExponent e z a b) (physicalBondForm e z ψ) = c a b := by
  let f (a b : ℕ) : ℂ := c a b / ((pairFiber z a b).card:ℂ)
  let ψ (w : Word (PairSlots z)) := f (downCount (w ∘ Sum.inl)) (downCount (w ∘ Sum.inr))
  refine ⟨ψ,locallySymmetric_of_counts (fun u w hl hr => by simp [ψ,hl,hr]),?_⟩
  intro a b ha hb
  rw [coeff_physicalBondForm]
  have ht (w : Word (PairSlots z)) (hw : w ∈ pairFiber z a b) : ψ w=f a b := by
    have hs := (mem_filter.mp hw).2
    simp [ψ,hs.1,hs.2]
  rw [sum_congr rfl ht,sum_const,nsmul_eq_mul]
  unfold f
  have hne : ((pairFiber z a b).card:ℂ)≠0 := by
    exact_mod_cast card_ne_zero.mpr (pairFiber_nonempty z a b ha hb)
  rw [mul_comm,div_mul_cancel₀ _ hne]

/-- The physical two-site contraction is homogeneous of degree z
in the high endpoint variables, including the zero vector. -/
theorem physicalBondForm_hi_degree (e : ManySite.Bond V) (z : ℕ)
    (ψ : Amplitude (PairSlots z)) :
    IsWeightedHomogeneous (ManySite.siteWeight e.hi) (physicalBondForm e z ψ) z := by
  unfold physicalBondForm
  apply IsWeightedHomogeneous.sum
  intro w _
  let a := downCount (w ∘ Sum.inl)
  let b := downCount (w ∘ Sum.inr)
  have hb : b ≤ z := (downCount_le_card _).trans_eq (Fintype.card_fin z)
  have hL :=
    ((isWeightedHomogeneous_X ℂ (ManySite.siteWeight e.hi) (e.lo,false)).pow a).mul
      ((isWeightedHomogeneous_X ℂ (ManySite.siteWeight e.hi) (e.lo,true)).pow (z-a))
  have hR :=
    ((isWeightedHomogeneous_X ℂ (ManySite.siteWeight e.hi) (e.hi,false)).pow b).mul
      ((isWeightedHomogeneous_X ℂ (ManySite.siteWeight e.hi) (e.hi,true)).pow (z-b))
  have ht : IsWeightedHomogeneous (ManySite.siteWeight e.hi) (pairMonomial e z a b) z := by
    simpa [pairMonomial,ManySite.siteWeight,e.ne,nsmul_eq_mul,Nat.add_sub_of_le hb,mul_assoc]
      using hL.mul hR
  exact ht.C_mul (ψ w)

/-- In the physical two-spin space, zero maximum-spin projection is
exactly the singlet divisibility condition used in the many-site
polynomial reduction. -/
theorem physical_projector_singlet_iff (e : ManySite.Bond V) (z : ℕ)
    (ψ : Amplitude (PairSlots z)) :
    maxSpinProjector *ᵥ ψ = 0 ↔ ManySite.singlet e ∣ physicalBondForm e z ψ :=
  (physical_projector_kernel_iff e z ψ).trans
    (ManySite.bondDiagonal_kernel_iff e (physicalBondForm_hi_degree e z ψ))

#print axioms locallySymmetric_iff_local_maximum
#print axioms maxSpinProjector_locally_symmetric
#print axioms physical_projector_kernel_iff
#print axioms physicalBondForm_zero_iff_of_local
#print axioms physicalBondForm_coefficients_surjective
#print axioms physical_projector_singlet_iff

end AKLT.SpinCasimir
