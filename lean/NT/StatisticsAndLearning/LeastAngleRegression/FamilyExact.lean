import NT.StatisticsAndLearning.LeastAngleRegression.FamilySelect
import NT.StatisticsAndLearning.LeastAngleRegression.AffineGaussian
import Mathlib.Topology.Order.DenselyOrdered

namespace LastLasso

open Finset Set Filter MeasureTheory Matrix
open scoped BigOperators Topology Matrix

noncomputable section

set_option maxHeartbeats 1500000

/-- Exact last-size-two semantics, at an arbitrary full-rank design. -/
structure FamilyFirstTwo (x : FamilyPoint) (lam : ℝ) (b : Four) : Prop where
  nonneg : 0≤lam
  fit : IsLassoFit x.1.1 x.2 lam b
  size : modelSize b=2
  before : ∀ u, 0≤u → u<lam → ∀ d : Four, IsLassoFit x.1.1 x.2 u d → 3≤modelSize d
  unique : ∀ d : Four, IsLassoFit x.1.1 x.2 lam d → d=b

structure FamilyRegular (x : FamilyPoint) : Prop where
  full : ∀ i : Fin 4, principalAt x.1.1 univ (familyScores x) i ≠ 0
  no_pair : ∀ (p : Signature) {i j : Fin 4}, i∈mask p → j∈mask p → i≠j →
    ∀ lam : ℝ, familyBranch p x lam i≠0 ∨ familyBranch p x lam j≠0

private theorem beforeFamily {x : FamilyPoint} {u : ℝ} (hu : 0≤u)
    (hlt : u<familyPenalty x) {b : Four} (hb : IsLassoFit x.1.1 x.2 u b) :
    3≤modelSize b := by
  by_contra! h
  have h' : modelSize b≤2 := by omega
  exact (not_le_of_gt hlt) ((familyPenalty_least x).2 (familySmall_of_fit hu hb h'))

private theorem family_unique (x : FamilyPoint) (d : Four)
    (hd : IsLassoFit x.1.1 x.2 (familyPenalty x) d) : d=familySelected x :=
  kkt_unique _ _ _ _ x.1.2 (familyPenalty_nonneg x)
    (minimizer_kkt_for _ _ _ _ (familySelected_fit x)) _ hd

private theorem familyPos {x : FamilyPoint} (h : FamilyRegular x) : 0<familyPenalty x := by
  refine lt_of_le_of_ne (familyPenalty_nonneg x) ?_
  intro hzero
  let b := principalAt x.1.1 univ (familyScores x)
  have hk : KKT x.1.1 x.2 0 b := by
    intro i
    rw [familyResidual_eq,(principalAt_solves x.1.2 univ (familyScores x)).1 i (mem_univ i)]
    simp [KKTCoord]
  have he : familySelected x=b := by
    apply kkt_unique _ _ _ _ x.1.2 le_rfl hk
    rw [hzero]
    exact familySelected_fit x
  have hs : active (familySelected x)=Finset.univ := by
    ext i
    simp [he,b,active,h.full]
  have hn := familySelected_size_le x
  norm_num [modelSize,hs] at hn

private def highFamily (x : FamilyPoint) : Set ℝ :=
  ⋃ p : Signature, {u : ℝ | FamilyFeasible p x u} ∩ {_u : ℝ | 3≤(mask p).card}

private theorem highFamily_closed (x : FamilyPoint) : IsClosed (highFamily x) := by
  apply isClosed_iUnion_of_finite
  intro p
  have h : IsClosed {u : ℝ | FamilyFeasible p x u} :=
    (familyFeasible_closed p).preimage (continuous_const.prodMk continuous_id)
  by_cases hc : 3≤(mask p).card
  · simpa [hc] using h
  · simp [hc]

private theorem highFamily_below (x : FamilyPoint) :
    Ioo 0 (familyPenalty x)⊆highFamily x := by
  intro u hu
  obtain ⟨b,hb⟩ := minimizer_for_exists_pos x.1.1 x.2 hu.1
  have hs := beforeFamily hu.1.le hu.2 hb
  have hk := minimizer_kkt_for _ _ _ _ hb
  exact Set.mem_iUnion.mpr ⟨signatureOf b,(familyKkt_branch hu.1.le hk).2,
    by rwa [signatureOf_mask]⟩

private theorem highFamily_at {x : FamilyPoint} (h : FamilyRegular x) :
    familyPenalty x∈highFamily x := by
  have he : closure (Ioo 0 (familyPenalty x))⊆highFamily x :=
    closure_minimal (highFamily_below x) (highFamily_closed x)
  rw [closure_Ioo (familyPos h).ne] at he
  exact he ⟨(familyPos h).le,le_rfl⟩

theorem familySelected_exact {x : FamilyPoint} (h : FamilyRegular x) :
    FamilyFirstTwo x (familyPenalty x) (familySelected x) := by
  refine ⟨familyPenalty_nonneg _,familySelected_fit _,?_,fun _ h0 hl _ hb => beforeFamily h0 hl hb,family_unique _⟩
  have hle := familySelected_size_le x
  suffices hge : 2≤modelSize (familySelected x) by omega
  by_contra! hlt
  obtain ⟨p,hp,hpc⟩ := Set.mem_iUnion.mp (highFamily_at h)
  have hb := family_unique x _ (familyFeasible_min hp)
  have hsub : active (familySelected x)⊆mask p := by
    rw [← hb]
    exact familyActive_subset _ _ _
  have hn := Finset.card_sdiff_add_card_eq_card hsub
  have hdiff : 1<((mask p) \ active (familySelected x)).card := by
    change 3≤(mask p).card at hpc
    unfold modelSize at hlt
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hdiff
  have he := h.no_pair p (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 hij (familyPenalty x)
  rw [hb] at he
  have hzi : familySelected x i=0 := by simpa [active] using (mem_sdiff.mp hi).2
  have hzj : familySelected x j=0 := by simpa [active] using (mem_sdiff.mp hj).2
  simp [hzi,hzj] at he

def principalAtLinear (X : Predictors) (S : Finset (Fin 4)) : Four→ₗ[ℝ] Four where
  toFun := principalAt X S
  map_add' u v := by
    have h : masked S (u+v)=masked S u+masked S v := by
      funext i
      by_cases hi : i∈S <;> simp [masked,hi]
    simp [principalAt,h,Matrix.mulVec_add]
  map_smul' a u := by
    have h : masked S (a•u)=a•masked S u := by
      funext i
      by_cases hi : i∈S <;> simp [masked,hi]
    simp [principalAt,h,Matrix.mulVec_smul]

def familyScoreLinear (X : Predictors) : Five→ₗ[ℝ] Four where
  toFun := correlation X
  map_add' y z := by
    funext i
    simp [correlation,mul_add,Finset.sum_add_distrib]
  map_smul' a y := by
    funext i
    simp only [correlation,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

private def familyCoord (X : Predictors) (S : Finset (Fin 4)) (i : Fin 4) : Five→ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp ((principalAtLinear X S).comp (familyScoreLinear X))

private theorem familyCoord_apply (X : Ranked) (y : Five) (S : Finset (Fin 4)) (i : Fin 4) :
    familyCoord X.1 S i y=principalAt X.1 S (familyScores (X,y)) i := rfl

private theorem familyScores_surj (X : Ranked) : Function.Surjective (correlation X.1) := by
  intro u
  refine ⟨fit X.1 (principalAt X.1 univ u),?_⟩
  funext i
  exact (principalAt_solves X.2 _ _).1 i (mem_univ i)

private theorem family_isolate (X : Ranked) {S : Finset (Fin 4)} {i : Fin 4} (hi : i∈S) :
    ∃ y, principalAt X.1 S (familyScores (X,y))=Pi.single i 1 := by
  let b : Four := Pi.single i 1
  obtain ⟨y,hy⟩ := familyScores_surj X (gramFor X.1 b)
  have he : PrincipalFor X.1 S (familyScores (X,y)) b := by
    refine ⟨fun j _ => (congrFun hy j).symm,fun j hj => ?_⟩
    have hji : j≠i := by intro h; subst j; exact hj hi
    exact (Pi.single_eq_of_ne hji _ : (Pi.single i (1:ℝ) : Four) j=0)
  exact ⟨y,principalFor_unique X.2 (principalAt_solves X.2 _ _) he⟩

private theorem familyCoord_nonzero (X : Ranked) {S : Finset (Fin 4)} {i : Fin 4} (hi : i∈S) :
    familyCoord X.1 S i≠0 := by
  obtain ⟨y,hy⟩ := family_isolate X hi
  intro he
  have h := congrArg (fun f : Five→ₗ[ℝ] ℝ => f y) he
  change familyCoord X.1 S i y=0 at h
  rw [familyCoord_apply X] at h
  simp [hy] at h

private def familyForbidden (X : Ranked) (p : Signature) (i j : Fin 4) : Five→ₗ[ℝ] ℝ :=
  let v := principalAt X.1 (mask p) (signs p)
  if v j=0 then familyCoord X.1 (mask p) j
  else v j • familyCoord X.1 (mask p) i - v i • familyCoord X.1 (mask p) j

private theorem familyForbidden_nonzero (X : Ranked) {p : Signature} {i j : Fin 4}
    (hi : i∈mask p) (hj : j∈mask p) (hij : i≠j) :
    familyForbidden X p i j≠0 := by
  let v := principalAt X.1 (mask p) (signs p)
  change (if v j=0 then _ else _)≠0
  by_cases h : v j=0
  · rw [if_pos h]
    exact familyCoord_nonzero X hj
  · rw [if_neg h]
    obtain ⟨y,hy⟩ := family_isolate X hi
    intro he
    have he' := congrArg (fun f : Five→ₗ[ℝ] ℝ => f y) he
    have hv : v j*(principalAt X.1 (mask p) (familyScores (X,y)) i) -
        v i*(principalAt X.1 (mask p) (familyScores (X,y)) j)=0 := he'
    rw [hy,Pi.single_eq_same,Pi.single_eq_of_ne (Ne.symm hij),mul_zero,sub_zero,mul_one] at hv
    exact h hv

private theorem familyBranch_affine (p : Signature) (x : FamilyPoint) (lam : ℝ) :
    familyBranch p x lam=principalAt x.1.1 (mask p) (familyScores x)-
      lam•principalAt x.1.1 (mask p) (signs p) := by
  change principalAtLinear _ _ (familyScores x-lam•signs p)=
    principalAtLinear _ _ (familyScores x)-lam•principalAtLinear _ _ (signs p)
  rw [map_sub,map_smul]

private theorem familyForbidden_of_pair (X : Ranked) {p : Signature} {i j : Fin 4}
    {y : Five} {lam : ℝ}
    (hi : familyBranch p (X,y) lam i=0) (hj : familyBranch p (X,y) lam j=0) :
    familyForbidden X p i j y=0 := by
  let v := principalAt X.1 (mask p) (signs p)
  rw [familyBranch_affine,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hi hj
  change (if v j=0 then familyCoord X.1 (mask p) j
    else v j • familyCoord X.1 (mask p) i - v i • familyCoord X.1 (mask p) j) y=0
  by_cases h : v j=0
  · rw [if_pos h,familyCoord_apply X]
    change principalAt X.1 (mask p) (familyScores (X,y)) j-lam*v j=0 at hj
    rwa [h,mul_zero,sub_zero] at hj
  · rw [if_neg h]
    change v j*principalAt X.1 (mask p) (familyScores (X,y)) i-
      v i*principalAt X.1 (mask p) (familyScores (X,y)) j=0
    linear_combination v j*hi-v i*hj

theorem familyRegular_gaussian_ae (X : Ranked) (μ : Five) {σ : ℝ} (hσ : 0<σ) :
    ∀ᵐ z ∂gaussianNoise, FamilyRegular (X,μ+σ•z) := by
  have hfull : ∀ᵐ z ∂gaussianNoise, ∀ i : Fin 4,
      principalAt X.1 univ (familyScores (X,μ+σ•z)) i≠0 := by
    rw [ae_all_iff]
    intro i
    exact affine_gaussian_linear_ae (familyCoord_nonzero X (mem_univ i)) μ hσ 0
  have hpair : ∀ᵐ z ∂gaussianNoise, ∀ (p : Signature) (i j : Fin 4),
      i∈mask p → j∈mask p → i≠j → familyForbidden X p i j (μ+σ•z)≠0 := by
    simp only [ae_all_iff]
    intro p i j hi hj hij
    exact affine_gaussian_linear_ae (familyForbidden_nonzero X hi hj hij) μ hσ 0
  filter_upwards [hfull,hpair] with z hz hne
  refine ⟨hz,fun p i j hi hj hij lam => ?_⟩
  by_contra! h
  exact hne p i j hi hj hij (familyForbidden_of_pair X h.1 h.2)

/-- Every full-rank design and every positive-variance affine Gaussian
experiment have an exact last-size-two estimator almost surely. -/
theorem familySelected_exact_ae (X : Ranked) (μ : Five) {σ : ℝ} (hσ : 0<σ) :
    ∀ᵐ z ∂gaussianNoise,
      FamilyFirstTwo (X,μ+σ•z) (familyPenalty (X,μ+σ•z)) (familySelected (X,μ+σ•z)) :=
  (familyRegular_gaussian_ae X μ hσ).mono (fun _ h => familySelected_exact h)

#print axioms familySelected_exact
#print axioms familySelected_exact_ae

end
end LastLasso
