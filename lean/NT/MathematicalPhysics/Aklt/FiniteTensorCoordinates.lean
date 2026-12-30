import NT.MathematicalPhysics.Aklt.PhysicalBond
import NT.MathematicalPhysics.Aklt.BoundaryPhase

open Finset MvPolynomial
open scoped BigOperators

namespace AKLT.FiniteTensor

open SpinCasimir ManySite

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The product basis of all physical spin-half slots, organized
as one word of length z at each vertex. -/
abbrev RawWord (V : Type*) (z : ℕ) := V → Word (Fin z)
abbrev State (V : Type*) (z : ℕ) := RawWord V z → ℂ

def occupation {z : ℕ} (w : RawWord V z) (v : V) : ℕ := downCount (w v)

omit [Fintype V] [LinearOrder V] in
theorem occupation_le {z : ℕ} (w : RawWord V z) (v : V) : occupation w v ≤ z :=
  (downCount_le_card _).trans_eq (Fintype.card_fin z)

/-- The local spin-z/2 condition on individual sites of the full
tensor: all swaps of that site's binary factors leave amplitudes fixed. -/
def LocalSymmetry {z : ℕ} (ψ : State V z) : Prop :=
  ∀ (w : RawWord V z) (v : V) (i j : Fin z),
    ψ (Function.update w v (exchange i j (w v))) = ψ w

omit [Fintype V] in
theorem update_site_occupation {z : ℕ} (w : RawWord V z) (v : V) (a : Word (Fin z))
    (ha : downCount a = occupation w v) :
    occupation (Function.update w v a) = occupation w := by
  funext u
  by_cases h : u=v
  · subst u
    simpa only [occupation,Function.update_self] using ha
  · simp only [occupation,Function.update_of_ne h]

omit [Fintype V] in
theorem localSymmetry_update {z : ℕ} {ψ : State V z} (hψ : LocalSymmetry ψ)
    (w : RawWord V z) (v : V) (a b : Word (Fin z)) (h : downCount a = downCount b) :
    ψ (Function.update w v a)=ψ (Function.update w v b) := by
  let f (u : Word (Fin z)) := ψ (Function.update w v u)
  have hf : ∀ i j u, f (exchange i j u)=f u := by
    intro i j u
    have he := hψ (Function.update w v u) v i j
    simpa only [f,Function.update_self,Function.update_idem] using he
  exact (maximum_sector_iff_downCount f).mp ((maximum_sector_iff f).mpr hf) a b h

/-- Independent site permutations leave no additional quantum labels
besides the vector of occupation counts. -/
theorem localSymmetry_iff_counts {z : ℕ} (ψ : State V z) :
    LocalSymmetry ψ ↔ ∀ u w, occupation u=occupation w → ψ u=ψ w := by
  classical
  constructor
  · intro hψ u w he
    let patch (S : Finset V) (v : V) := if v ∈ S then w v else u v
    have hpatch : ∀ S : Finset V, ψ (patch S)=ψ u := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [patch]
      | @insert v S hv ih =>
        have hp : patch (insert v S)=Function.update (patch S) v (w v) := by
          funext a
          by_cases h : a=v
          · subst a
            simp [patch]
          · simp [patch,h]
        rw [hp,← ih]
        have hcounts : downCount (w v)=downCount (patch S v) := by
          simpa only [patch,if_neg hv,occupation] using (congrFun he v).symm
        exact (localSymmetry_update hψ (patch S) v (w v) (patch S v) hcounts).trans
          (congrArg ψ (Function.update_eq_self v (patch S)))
    simpa [patch] using (hpatch univ).symm
  · intro h w v i j
    apply h
    exact update_site_occupation w v _ (downCount_perm _ _)

def bitCount (z a : ℕ) (b : Bool) : ℕ := if b then z-a else a

/-- A spin polynomial exponent records the down count in the first
variable and its complement in the second variable at every site. -/
noncomputable def wordExponent (z : ℕ) (w : RawWord V z) : (V × Bool) →₀ ℕ :=
  ∑ v, (Finsupp.single (v,false) (occupation w v) +
    Finsupp.single (v,true) (z-occupation w v))

theorem wordExponent_apply {z : ℕ} (w : RawWord V z) (v : V) (b : Bool) :
    wordExponent z w (v,b) = bitCount z (occupation w v) b := by
  classical
  simp only [wordExponent,Finsupp.finset_sum_apply,Finsupp.add_apply]
  have ht (u : V) :
      Finsupp.single (u,false) (occupation w u) (v,b) +
        Finsupp.single (u,true) (z-occupation w u) (v,b) =
      if u=v then bitCount z (occupation w u) b else 0 := by
    cases b <;> by_cases h : u=v <;>
      simp [bitCount,h,Ne.symm]
  simp_rw [ht,Finset.sum_ite_eq',mem_univ,if_true]

theorem wordExponent_eq_iff {z : ℕ} (u w : RawWord V z) :
    wordExponent z u=wordExponent z w ↔ occupation u=occupation w := by
  constructor
  · intro h
    funext v
    simpa only [wordExponent_apply,bitCount,if_false] using DFunLike.congr_fun h (v,false)
  · intro h
    ext i
    rcases i with ⟨v,b⟩
    simp only [wordExponent_apply,congrFun h v]

/-- The full physical binary form: contract every word amplitude
with a spinor in each slot, retaining every site variable. -/
noncomputable def tensorForm (z : ℕ) (ψ : State V z) : SpinPoly V ℂ :=
  ∑ w, monomial (wordExponent z w) (ψ w)

theorem tensorForm_eq_product (z : ℕ) (ψ : State V z) :
    tensorForm z ψ =
      ∑ w, C (ψ w)*(∏ v, X (v,false)^(occupation w v)*X (v,true)^(z-occupation w v)) := by
  classical
  unfold tensorForm
  apply sum_congr rfl
  intro w _
  have h (S : Finset V) :
      (∏ v ∈ S, (X (v,false)^(occupation w v)*X (v,true)^(z-occupation w v) : SpinPoly V ℂ)) =
        monomial (∑ v ∈ S, (Finsupp.single (v,false) (occupation w v) +
          Finsupp.single (v,true) (z-occupation w v))) 1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v S hv ih =>
      rw [prod_insert hv,sum_insert hv,ih]
      simp only [X_pow_eq_monomial,monomial_mul,one_mul]
  rw [h univ]
  simp only [wordExponent,C_mul_monomial,mul_one]

theorem wordExponent_siteWeight {z : ℕ} (w : RawWord V z) (v : V) :
    Finsupp.weight (siteWeight v) (wordExponent z w) = z := by
  classical
  simp only [wordExponent,map_sum,map_add,Finsupp.weight_single,siteWeight,Nat.nsmul_eq_mul,←add_mul]
  have h (u : V) : (occupation w u+(z-occupation w u))*(if u=v then 1 else 0) =
      if u=v then z else 0 := by
    by_cases he : u=v
    · subst u
      simp [Nat.add_sub_of_le (occupation_le w v)]
    · simp [he]
  simp_rw [h,Finset.sum_ite_eq',mem_univ,if_true]

theorem tensorForm_site_degree {z : ℕ} (ψ : State V z) (v : V) :
    IsWeightedHomogeneous (siteWeight v) (tensorForm z ψ) z := by
  unfold tensorForm
  apply IsWeightedHomogeneous.sum
  intro w _
  exact isWeightedHomogeneous_monomial _ _ _ (wordExponent_siteWeight w v)

theorem coeff_tensorForm {z : ℕ} (ψ : State V z) (w : RawWord V z) :
    coeff (wordExponent z w) (tensorForm z ψ) =
      ∑ u ∈ univ.filter (fun u => occupation u=occupation w), ψ u := by
  classical
  simp only [tensorForm,coeff_sum,coeff_monomial,wordExponent_eq_iff,sum_filter]

/-- The contraction is faithful on the actual independently
symmetric site spaces. Every realised occupation has a nonempty
bucket and the represented coefficient is its amplitude times
the bucket size. -/
theorem tensorForm_zero_iff {z : ℕ} (ψ : State V z) (hψ : LocalSymmetry ψ) :
    tensorForm z ψ=0 ↔ ψ=0 := by
  classical
  constructor
  · intro hz
    funext w
    let F : Finset (RawWord V z) := univ.filter (fun u => occupation u=occupation w)
    have hm : w ∈ F := by simp [F]
    have hcard : (F.card:ℂ)≠0 := by
      exact_mod_cast card_ne_zero.mpr (⟨w,hm⟩ : F.Nonempty)
    have he := coeff_tensorForm ψ w
    rw [hz,coeff_zero] at he
    have hc (u : RawWord V z) (hu : u ∈ F) : ψ u=ψ w :=
      (localSymmetry_iff_counts ψ).mp hψ u w (mem_filter.mp hu).2
    change 0 = ∑ u ∈ F, ψ u at he
    rw [sum_congr rfl hc,sum_const,nsmul_eq_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hcard
  · rintro rfl
    simp [tensorForm]

omit [Fintype V] in
theorem siteWeight_exponent (d : (V × Bool) →₀ ℕ) (v : V) :
    Finsupp.weight (siteWeight v) d = d (v,false)+d (v,true) := by
  classical
  rw [Finsupp.weight_apply,Finsupp.sum]
  have ht (i : V × Bool) : d i • siteWeight v i =
      (if i=(v,false) then d i else 0)+(if i=(v,true) then d i else 0) := by
    rcases i with ⟨u,b⟩
    cases b <;> by_cases h : u=v <;> simp [siteWeight,h]
  have hd (i : V × Bool) : (if i∈d.support then d i else 0)=d i := by
    by_cases h : i∈d.support
    · simp [h]
    · simp [h,Finsupp.notMem_support_iff.mp h]
  simp_rw [ht,sum_add_distrib,Finset.sum_ite_eq',hd]

theorem wordExponent_realizes (z : ℕ) (d : (V × Bool) →₀ ℕ)
    (h : ∀ v, Finsupp.weight (siteWeight v) d=z) :
    ∃ w : RawWord V z, wordExponent z w=d := by
  have hc (v : V) : d (v,false)+d (v,true)=z := (siteWeight_exponent d v).symm.trans (h v)
  let w (v : V) : Word (Fin z) := fun i => decide (i.val<d (v,false))
  have hw (v : V) : occupation w v=d (v,false) :=
    downCount_threshold z _ (by have hv := hc v; omega)
  refine ⟨w,?_⟩
  ext i
  rcases i with ⟨v,b⟩
  rw [wordExponent_apply,hw]
  cases b
  · rfl
  · change z-d (v,false)=d (v,true)
    have hv := hc v
    omega

/-- Every globally site-homogeneous polynomial of the physical degree
is represented by a locally symmetric tensor. Coefficients are divided
by their realized occupation multiplicity, so the encoding is exact. -/
theorem tensorForm_surjective (z : ℕ) (P : SpinPoly V ℂ)
    (hP : ∀ v, IsWeightedHomogeneous (siteWeight v) P z) :
    ∃ ψ : State V z, LocalSymmetry ψ ∧ tensorForm z ψ=P := by
  classical
  let F (w : RawWord V z) : Finset (RawWord V z) := univ.filter (fun u => occupation u=occupation w)
  let ψ (w : RawWord V z) := coeff (wordExponent z w) P / ((F w).card:ℂ)
  have hψ : LocalSymmetry ψ := (localSymmetry_iff_counts ψ).mpr (by
    intro u w h
    have he := (wordExponent_eq_iff u w).mpr h
    simp only [ψ,he,F,h])
  refine ⟨ψ,hψ,?_⟩
  ext d
  by_cases hd : ∃ w : RawWord V z, wordExponent z w=d
  · obtain ⟨w,rfl⟩ := hd
    rw [coeff_tensorForm]
    have ht (u : RawWord V z) (hu : u ∈ F w) : ψ u=ψ w := by
      exact (localSymmetry_iff_counts ψ).mp hψ u w (mem_filter.mp hu).2
    change (∑ u ∈ F w, ψ u) = _
    rw [sum_congr rfl ht,sum_const,nsmul_eq_mul]
    have hw : w∈F w := by simp [F]
    have hc : ((F w).card:ℂ)≠0 := by
      exact_mod_cast card_ne_zero.mpr (⟨w,hw⟩ : (F w).Nonempty)
    unfold ψ
    rw [mul_comm,div_mul_cancel₀ _ hc]
  · have hc : coeff d P=0 := by
      by_contra hn
      exact hd (wordExponent_realizes z d (fun v => hP v hn))
    rw [hc]
    simp only [tensorForm,coeff_sum,coeff_monomial]
    apply sum_eq_zero
    intro w _
    rw [if_neg (fun h => hd ⟨w,h⟩)]

#print axioms localSymmetry_iff_counts
#print axioms tensorForm_eq_product
#print axioms tensorForm_site_degree
#print axioms tensorForm_zero_iff
#print axioms tensorForm_surjective

end AKLT.FiniteTensor
