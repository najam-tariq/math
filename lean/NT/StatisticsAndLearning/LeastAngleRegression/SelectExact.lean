import NT.StatisticsAndLearning.LeastAngleRegression.GlobalSelect
import Mathlib.Topology.Order.DenselyOrdered

namespace LastLasso

open Finset Set Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

private theorem zero_fit (y : Five) : IsLassoFit design y 0 (principal univ (scores y)) := by
  apply kkt_is_minimizer _ _ _ _ le_rfl
  apply (design_kkt_iff _ _ _).mpr
  intro i
  have he := (principal_solves univ (scores y)).1 i (mem_univ i)
  simp [KKTCoord,he]

private theorem zero_kkt (y : Five) : KKT design y 0 (principal univ (scores y)) := by
  exact minimizer_kkt _ _ _ (zero_fit y)

theorem selected_unique (y : Five) (b : Four)
    (h : IsLassoFit design y (selectedPenalty (scores y)) b) :
    b=selectedCoefficients (scores y) :=
  kkt_unique _ _ _ _ design_full_rank (selected_nonneg y) (minimizer_kkt _ _ _ (selected_fit y)) _ h

theorem selected_before {y : Five} {u : ℝ} (hu : 0≤u)
    (hl : u<selectedPenalty (scores y)) {d : Four} (hd : IsLassoFit design y u d) :
    3≤modelSize d := by
  by_contra! h
  have he : modelSize d≤2 := by omega
  exact (not_le_of_gt hl) (selected_minimal hu hd he)

/-- A fixed generic response has a full unpenalized model, and no two
active coordinates can vanish together on one of its affine branches. -/
structure RegularResponse (y : Five) : Prop where
  full : ∀ i : Fin 4, principal univ (scores y) i ≠ 0
  no_pair : ∀ (p : Signature) {i j : Fin 4}, i∈mask p → j∈mask p → i≠j →
    ∀ lam : ℝ, branch p (scores y) lam i ≠ 0 ∨ branch p (scores y) lam j ≠ 0

theorem selected_pos {y : Five} (hy : RegularResponse y) :
    0 < selectedPenalty (scores y) := by
  refine lt_of_le_of_ne (selected_nonneg y) ?_
  intro h
  have he : selectedCoefficients (scores y)=principal univ (scores y) := by
    apply kkt_unique _ _ _ _ design_full_rank le_rfl (zero_kkt y)
    rw [h]
    exact selected_fit y
  have ha : active (selectedCoefficients (scores y))=Finset.univ := by
    ext i
    simp [he,active,hy.full]
  have hb := selected_size_le y
  norm_num [modelSize,ha] at hb

private def highFeasible (t : Four) : Set ℝ :=
  ⋃ p : Signature, ({u : ℝ | Feasible p t u} ∩ {_u : ℝ | 3≤(mask p).card})

private theorem high_closed (t : Four) : IsClosed (highFeasible t) := by
  apply isClosed_iUnion_of_finite
  intro p
  have h : IsClosed {u : ℝ | Feasible p t u} :=
    (feasible_closed p).preimage (continuous_const.prodMk continuous_id)
  by_cases hc : 3≤(mask p).card
  · simpa [hc] using h
  · simp [hc]

private theorem high_below (y : Five) :
    Ioo 0 (selectedPenalty (scores y)) ⊆ highFeasible (scores y) := by
  intro u hu
  obtain ⟨d,hd⟩ := minimizer_exists_pos y hu.1
  have hs := selected_before hu.1.le hu.2 hd
  have hk := (design_kkt_iff _ _ _).mp (minimizer_kkt _ _ _ hd)
  have he := (kkt_on_branch hu.1.le hk).2
  exact Set.mem_iUnion.mpr ⟨signatureOf d,he,by rwa [signatureOf_mask]⟩

private theorem high_at {y : Five} (hy : RegularResponse y) :
    selectedPenalty (scores y)∈highFeasible (scores y) := by
  have hh : closure (Ioo 0 (selectedPenalty (scores y))) ⊆ highFeasible (scores y) :=
    closure_minimal (high_below _) (high_closed _)
  rw [closure_Ioo (selected_pos hy).ne] at hh
  exact hh ⟨(selected_pos hy).le,le_rfl⟩

/-- The first fit with at most two active coefficients is exactly the
last size-two Lasso fit along decreasing penalties, for a regular response. -/
theorem selected_exact_two {y : Five} (hy : RegularResponse y) :
    FirstTwoFit y (selectedPenalty (scores y)) (selectedCoefficients (scores y)) := by
  refine ⟨selected_nonneg _,selected_fit _,?_,fun _ hu hu' _ h => selected_before hu hu' h,selected_unique _⟩
  have hle := selected_size_le y
  suffices hge : 2≤modelSize (selectedCoefficients (scores y)) by omega
  by_contra! hlt
  let lam := selectedPenalty (scores y)
  obtain ⟨p,hp,hc⟩ := Set.mem_iUnion.mp (high_at hy)
  have hb : branch p (scores y) lam=selectedCoefficients (scores y) :=
    selected_unique y _ (kkt_is_minimizer _ _ _ _ hp.1 ((design_kkt_iff _ _ _).mpr (feasible_kkt hp)))
  have hsub : active (selectedCoefficients (scores y)) ⊆ mask p := by
    rw [← hb]
    exact branch_active_subset _ _ _
  have hn := Finset.card_sdiff_add_card_eq_card hsub
  have hsize : 1 < ((mask p) \ active (selectedCoefficients (scores y))).card := by
    change modelSize (selectedCoefficients (scores y)) < 2 at hlt
    change 3≤(mask p).card at hc
    unfold modelSize at hlt
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hsize
  have he := hy.no_pair p (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 hij lam
  rw [hb] at he
  have hzi : selectedCoefficients (scores y) i=0 := by simpa [active] using (mem_sdiff.mp hi).2
  have hzj : selectedCoefficients (scores y) j=0 := by simpa [active] using (mem_sdiff.mp hj).2
  simp [hzi,hzj] at he

private theorem principal_zero (S : Finset (Fin 4)) : principal S 0=0 := by
  have hz : PrincipalSystem S 0 0 := by
    refine ⟨fun i _ => ?_,fun _ _ => rfl⟩
    fin_cases i <;> simp [gramMul]
  exact principal_unique (principal_solves _ _) hz

private theorem principal_smul (S : Finset (Fin 4)) (u : Four) (a : ℝ) :
    principal S (a•u)=a•principal S u := by
  have h := principal_linearity S 0 u (-a)
  simpa [principal_zero] using h

private theorem principal_add (S : Finset (Fin 4)) (u v : Four) :
    principal S (u+v)=principal S u+principal S v := by
  simpa using principal_linearity S u v (-1)

def principalLinear (S : Finset (Fin 4)) : Four →ₗ[ℝ] Four where
  toFun := principal S
  map_add' := principal_add S
  map_smul' a v := principal_smul S v a

def scoreLinear : Five →ₗ[ℝ] Four where
  toFun := scores
  map_add' x y := by
    funext i
    simp [scores,correlation,mul_add,Finset.sum_add_distrib]
  map_smul' a y := by
    funext i
    simp only [scores,correlation,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro j _
    ring

def coordinateMap (S : Finset (Fin 4)) (i : Fin 4) : Five →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp ((principalLinear S).comp scoreLinear)

theorem score_surjective : Function.Surjective scores := by
  intro u
  refine ⟨fit design (principal univ u),?_⟩
  funext i
  change correlation design (fit design (principal univ u)) i=u i
  rw [design_gram]
  exact (principal_solves _ _).1 i (mem_univ i)

private theorem coordinate_isolation {S : Finset (Fin 4)} {i : Fin 4} (hi : i∈S) :
    ∃ y : Five, principal S (scores y)=Pi.single i 1 := by
  let b : Four := Pi.single i 1
  obtain ⟨y,hy⟩ := score_surjective (gramMul b)
  have hb : PrincipalSystem S (scores y) b := by
    refine ⟨fun _ _ => by rw [hy], fun j hj => ?_⟩
    have hji : j≠i := fun h => hj (h.symm ▸ hi)
    exact (Pi.single_eq_of_ne hji _ : (Pi.single i (1:ℝ) : Four) j=0)
  exact ⟨y,principal_unique (principal_solves _ _) hb⟩

private theorem coordinate_apply (S : Finset (Fin 4)) (i : Fin 4) (y : Five) :
    coordinateMap S i y=principal S (scores y) i := rfl

private theorem coordinate_nonzero {S : Finset (Fin 4)} {i : Fin 4} (hi : i∈S) :
    coordinateMap S i≠0 := by
  obtain ⟨y,hy⟩ := coordinate_isolation hi
  intro h
  have he := congrArg (fun L : Five→ₗ[ℝ] ℝ => L y) h
  simp [coordinate_apply,hy] at he

private def forbiddenMap (p : Signature) (i j : Fin 4) : Five→ₗ[ℝ] ℝ :=
  let v := principal (mask p) (signs p)
  if v j=0 then coordinateMap (mask p) j
    else v j • coordinateMap (mask p) i - v i • coordinateMap (mask p) j

private theorem forbidden_nonzero {p : Signature} {i j : Fin 4} (hi : i∈mask p)
    (hj : j∈mask p) (hij : i≠j) : forbiddenMap p i j≠0 := by
  let v := principal (mask p) (signs p)
  change (if v j=0 then _ else _) ≠ 0
  by_cases h : v j=0
  · rw [if_pos h]
    exact coordinate_nonzero hj
  · rw [if_neg h]
    obtain ⟨y,hy⟩ := coordinate_isolation hi
    intro he
    have he' := congrArg (fun L : Five→ₗ[ℝ] ℝ => L y) he
    have hr : v j * (principal (mask p) (scores y) i) -
        v i * (principal (mask p) (scores y) j)=0 := he'
    rw [hy,Pi.single_eq_same,Pi.single_eq_of_ne hij.symm,mul_zero,sub_zero,mul_one] at hr
    exact h hr

private theorem forbidden_when_two {p : Signature} {i j : Fin 4} {y : Five} {lam : ℝ}
    (hi : branch p (scores y) lam i=0) (hj : branch p (scores y) lam j=0) :
    forbiddenMap p i j y=0 := by
  let v := principal (mask p) (signs p)
  rw [branch_affine,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hi hj
  change (if v j=0 then coordinateMap (mask p) j
    else v j • coordinateMap (mask p) i - v i • coordinateMap (mask p) j) y=0
  by_cases h : v j=0
  · rw [if_pos h,coordinate_apply]
    change principal (mask p) (scores y) j-lam*v j=0 at hj
    rwa [h,mul_zero,sub_zero] at hj
  · rw [if_neg h]
    change v j*principal (mask p) (scores y) i-v i*principal (mask p) (scores y) j=0
    linear_combination v j*hi-v i*hj

private theorem linear_eq_dot (L : Five→ₗ[ℝ] ℝ) (y : Five) :
    L y=dot5 (fun j => L (Pi.single j 1)) y := by
  have he : (∑ j : Fin 5, y j • (Pi.single j 1 : Five))=y := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji.symm]
    · simp
  conv_lhs => rw [← he]
  simp only [map_sum, map_smul, smul_eq_mul,dot5]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem proper_linear_ae {L : Five→ₗ[ℝ] ℝ} (hL : L≠0) {σ : ℝ} (hσ : 0<σ) :
    ∀ᵐ z ∂gaussianNoise, L (shifted σ z) ≠ 0 := by
  let w : Five := fun j => L (Pi.single j 1)
  have h : w ≠ 0 := by
    intro hw
    apply hL
    apply LinearMap.ext
    intro y
    rw [linear_eq_dot]
    change dot5 w y=0
    simp [hw,dot5]
  have he (z : Five) : L (shifted σ z)=dot5 w (shifted σ z) := linear_eq_dot _ _
  simp_rw [he]
  exact shifted_dot_ne_zero_ae h hσ

theorem regular_response_ae {σ : ℝ} (hσ : 0<σ) :
    ∀ᵐ z ∂gaussianNoise, RegularResponse (shifted σ z) := by
  have hfull : ∀ᵐ z ∂gaussianNoise, ∀ i : Fin 4, principal univ (scores (shifted σ z)) i ≠ 0 := by
    rw [ae_all_iff]
    intro i
    exact proper_linear_ae (coordinate_nonzero (mem_univ i)) hσ
  have hpair : ∀ᵐ z ∂gaussianNoise, ∀ (p : Signature) (i j : Fin 4),
      i∈mask p → j∈mask p → i≠j → forbiddenMap p i j (shifted σ z) ≠ 0 := by
    simp only [ae_all_iff]
    intro p i j
    by_cases hi : i∈mask p
    · by_cases hj : j∈mask p
      · by_cases hij : i≠j
        · simpa [hi,hj,hij] using proper_linear_ae (forbidden_nonzero hi hj hij) hσ
        · simp [hij]
      · simp [hj]
    · simp [hi]
  filter_upwards [hfull,hpair] with z hz hz'
  refine ⟨hz,fun p i j hi hj hij lam => ?_⟩
  by_contra! hb
  exact hz' p i j hi hj hij (forbidden_when_two hb.1 hb.2)

/-- In each positive-noise experiment, the globally selected coefficients
are almost surely the genuine last exactly-two Lasso model. -/
theorem globallySelected_exact_ae {σ : ℝ} (hσ : 0<σ) :
    ∀ᵐ z ∂gaussianNoise,
      FirstTwoFit (shifted σ z) (selectedPenalty (scores (shifted σ z)))
        (selectedCoefficients (scores (shifted σ z))) :=
  (regular_response_ae hσ).mono fun _ h => selected_exact_two h

/-- The same measurable estimator is the exact last size-two fit almost
surely at every positive variance, and its covariance degrees of freedom
grow without bound in the archived family of Gaussian experiments. -/
theorem lastTwo_global_divergence :
    (∀ σ : ℝ, 0<σ → ∀ᵐ z ∂gaussianNoise,
      FirstTwoFit (shifted σ z) (selectedPenalty (scores (shifted σ z)))
        (selectedCoefficients (scores (shifted σ z)))) ∧
    Tendsto (covarianceDegrees globallySelectedFit) (𝓝[>] (0:ℝ)) atTop := by
  exact ⟨fun _ hσ => globallySelected_exact_ae hσ, global_atMostTwo_degrees_diverge⟩

#print axioms lastTwo_global_divergence

#print axioms selected_exact_two
#print axioms regular_response_ae
#print axioms globallySelected_exact_ae

end
end LastLasso
