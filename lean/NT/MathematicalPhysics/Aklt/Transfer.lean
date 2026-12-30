import NT.MathematicalPhysics.Aklt.Bloch

namespace AKLT

open MeasureTheory Filter Set
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Rotations of the block law needed in the transfer calculation: the
three coordinate half-turns and the cyclic permutation of the axes.
These act on all spins of a block simultaneously. -/
structure PortLaw (μ : Measure Ω) where
  L : Ω → Vec3
  R : Ω → Vec3
  measurable_L : ∀ i, Measurable (fun t => L t i)
  measurable_R : ∀ i, Measurable (fun t => R t i)
  unit_L : ∀ t, dot (L t) (L t)=1
  unit_R : ∀ t, dot (R t) (R t)=1
  halfTurn : Fin 3 → Ω ≃ᵐ Ω
  halfInvariant : ∀ i, MeasurePreserving (halfTurn i) μ μ
  halfL : ∀ i t j, L (halfTurn i t) j = if j=i then L t j else -L t j
  halfR : ∀ i t j, R (halfTurn i t) j = if j=i then R t j else -R t j
  cycle : Ω ≃ᵐ Ω
  cycleInvariant : MeasurePreserving cycle μ μ
  cycleL : ∀ t i, L (cycle t) i=L t (i+1)
  cycleR : ∀ t i, R (cycle t) i=R t (i+1)

namespace PortLaw

variable {μ : Measure Ω} (P : PortLaw μ)

noncomputable def coeff : ℝ := ∫ t, P.L t 0*P.R t 0 ∂μ

theorem intL_zero (i : Fin 3) : (∫ t, P.L t i ∂μ)=0 := by
  have hi : i≠i+1 := by fin_cases i <;> decide
  have h := (P.halfInvariant (i+1)).integral_comp' (fun t => P.L t i)
  simp_rw [P.halfL,if_neg hi,integral_neg] at h
  linarith only [h]

theorem intR_zero (i : Fin 3) : (∫ t, P.R t i ∂μ)=0 := by
  have hi : i≠i+1 := by fin_cases i <;> decide
  have h := (P.halfInvariant (i+1)).integral_comp' (fun t => P.R t i)
  simp_rw [P.halfR,if_neg hi,integral_neg] at h
  linarith only [h]

theorem intLR (i j : Fin 3) :
    (∫ t, P.L t i*P.R t j ∂μ)=if i=j then P.coeff else 0 := by
  split
  · rename_i hij
    subst j
    have h (k : Fin 3) := P.cycleInvariant.integral_comp' (fun t => P.L t k*P.R t k)
    simp_rw [P.cycleL,P.cycleR] at h
    have h₁ := h 0
    have h₂ := h 1
    change (∫ t,P.L t 1*P.R t 1 ∂μ)=P.coeff at h₁
    change (∫ t,P.L t 2*P.R t 2 ∂μ)=(∫ t,P.L t 1*P.R t 1 ∂μ) at h₂
    fin_cases i
    · rfl
    · exact h₁
    · exact h₂.trans h₁
  · rename_i hij
    have h := (P.halfInvariant i).integral_comp' (fun t => P.L t i*P.R t j)
    have hji : j≠i := fun e => hij e.symm
    simp [P.halfL,P.halfR,hji,integral_neg] at h
    linarith only [h]

variable [IsProbabilityMeasure μ]

theorem intL (i : Fin 3) : Integrable (fun t => P.L t i) μ :=
  Integrable.of_bound (P.measurable_L i).aestronglyMeasurable 1
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact component_bound_unit (P.unit_L t) _)

theorem intR (i : Fin 3) : Integrable (fun t => P.R t i) μ :=
  Integrable.of_bound (P.measurable_R i).aestronglyMeasurable 1
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact component_bound_unit (P.unit_R t) _)

theorem intProduct (i j : Fin 3) : Integrable (fun t => P.L t i*P.R t j) μ :=
  Integrable.of_bound ((P.measurable_L i).mul (P.measurable_R j)).aestronglyMeasurable 1
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul_of_nonneg_right (component_bound_unit (P.unit_L t) i)
        (abs_nonneg _)).trans (by simpa only [one_mul] using component_bound_unit (P.unit_R t) j))

theorem mean_dot : (∫ t, dot (P.L t) (P.R t) ∂μ)=3*P.coeff := by
  unfold dot
  rw [integral_finset_sum _ (fun i _ => P.intProduct i i)]
  simp [P.intLR]

theorem coeff_bound : |P.coeff|≤1/3 := by
  have h := norm_integral_le_of_norm_le_const (μ:=μ) (C:=1)
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]
      exact dot_bound_unit (P.unit_L t) (P.unit_R t))
  rw [P.mean_dot,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3)] at h
  have hs : μ.real univ=1 := by simp
  rw [hs] at h
  linarith only [h]

theorem intDotL (u : Vec3) : Integrable (fun t => dot u (P.L t)) μ :=
  integrable_finset_sum _ (fun i _ => (P.intL i).const_mul _)

theorem intDotR (v : Vec3) : Integrable (fun t => dot (P.R t) v) μ :=
  integrable_finset_sum _ (fun i _ => (P.intR i).mul_const _)

theorem mean_dotL (u : Vec3) : (∫ t, dot u (P.L t) ∂μ)=0 := by
  unfold dot
  rw [integral_finset_sum _ (fun i _ => (P.intL i).const_mul _)]
  simp [integral_const_mul,P.intL_zero]

theorem mean_dotR (v : Vec3) : (∫ t, dot (P.R t) v ∂μ)=0 := by
  unfold dot
  rw [integral_finset_sum _ (fun i _ => (P.intR i).mul_const _)]
  simp [integral_mul_const,P.intR_zero]

omit [IsProbabilityMeasure μ] in
theorem dot_product_expansion (u v : Vec3) (t : Ω) :
    dot u (P.L t)*dot (P.R t) v =
      ∑ i, ∑ j, (u i*v j)*(P.L t i*P.R t j) := by
  unfold dot
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem intDotProduct (u v : Vec3) : Integrable (fun t => dot u (P.L t)*dot (P.R t) v) μ := by
  simp_rw [P.dot_product_expansion u v]
  exact integrable_finset_sum _ fun i _ =>
    integrable_finset_sum _ fun j _ => (P.intProduct i j).const_mul _

theorem mean_dotProduct (u v : Vec3) :
    (∫ t, dot u (P.L t)*dot (P.R t) v ∂μ)=P.coeff*dot u v := by
  simp_rw [P.dot_product_expansion u v]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _
    fun j _ => (P.intProduct i j).const_mul _)]
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => (P.intProduct i j).const_mul _)]
  simp_rw [integral_const_mul,P.intLR,mul_ite,mul_zero]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hj
    rw [if_neg (Ne.symm hj)]
  · simp

/-- Integrate one two-port block with its incoming and outgoing bonds.
There is no assumption that the block's internal correlations are small. -/
theorem transfer_exact (b : ℝ) (u v : Vec3) :
    (∫ t, (1+b*dot u (P.L t))*(1+dot (P.R t) v) ∂μ)=1+(b*P.coeff)*dot u v := by
  have hpoly : (fun t => (1+b*dot u (P.L t))*(1+dot (P.R t) v)) =
      fun t => (1+b*dot u (P.L t)) + (dot (P.R t) v + b*(dot u (P.L t)*dot (P.R t) v)) := by
    funext t
    ring
  have hL' : Integrable (fun t => b*dot u (P.L t)) μ := (P.intDotL u).const_mul _
  have hR' : Integrable (fun t => b*(dot u (P.L t)*dot (P.R t) v)) μ := (P.intDotProduct u v).const_mul _
  have hA : Integrable (fun t => 1+b*dot u (P.L t)) μ := (integrable_const (1:ℝ)).add hL'
  have hB : Integrable (fun t => dot (P.R t) v + b*(dot u (P.L t)*dot (P.R t) v)) μ :=
    (P.intDotR v).add hR'
  rw [hpoly,integral_add hA hB,
    integral_add (integrable_const (1:ℝ)) hL', integral_add (P.intDotR v) hR',
    integral_const_mul,integral_const_mul,P.mean_dotL,P.mean_dotR,P.mean_dotProduct]
  simp
  ring

/-- Iterated integration of normalized block laws along the chain,
with the unintegrated right endpoint left as a function of its direction. -/
noncomputable def chainKernel (u : Vec3) : ℕ → Vec3 → ℝ
  | 0, v => 1+dot u v
  | n+1, v => ∫ t, chainKernel u n (P.L t)*(1+dot (P.R t) v) ∂μ

theorem chain_exact (r : ℕ) (u v : Vec3) :
    P.chainKernel u r v=1+P.coeff^r*dot u v := by
  induction r generalizing v with
  | zero => simp [chainKernel]
  | succ r ih =>
    simp only [chainKernel,ih]
    rw [P.transfer_exact,pow_succ]

theorem chain_bound (r : ℕ) (u v : Vec3) (hu : dot u u=1) (hv : dot v v=1) :
    |P.chainKernel u r v-1|≤(1/3:ℝ)^r := by
  rw [P.chain_exact,add_sub_cancel_left,abs_mul,abs_pow]
  exact (mul_le_mul_of_nonneg_left (dot_bound_unit hu hv) (pow_nonneg (abs_nonneg _) _)).trans
    (by rw [mul_one]; exact pow_le_pow_left₀ (abs_nonneg _) P.coeff_bound _)

end PortLaw

/-- The dimension/chain-length inequality on the paper's parameters
is enough for a Dobrushin row-sum upper bound of one half. -/
theorem influence_row_sum {d r : ℕ} {γ : ℝ} (hr : 8*d+1≤3^r)
    (hd : 0<d) (hγ : |γ|≤(1/3:ℝ)^r) :
    (2*(d:ℝ))*(2*|γ|/(1-|γ|))≤1/2 := by
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hrR : (8:ℝ)*d+1 ≤ (3:ℝ)^r := by exact_mod_cast hr
  have hpos : 0<(3:ℝ)^r := by positivity
  rw [div_pow,one_pow] at hγ
  have hmul : |γ| *(3:ℝ)^r≤1 := (le_div_iff₀ hpos).mp hγ
  have hγ' : |γ| *((8:ℝ)*d+1)≤1 :=
    (mul_le_mul_of_nonneg_left hrR (abs_nonneg _)).trans hmul
  have hlt : |γ|<1 := by
    by_contra! hh
    have hh' := mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ)≤8*d+1)
    nlinarith only [hh',hγ',hdR]
  rw [← mul_div_assoc,div_le_iff₀ (sub_pos.mpr hlt)]
  nlinarith only [hγ']

#print axioms PortLaw.transfer_exact
#print axioms PortLaw.chain_exact
#print axioms PortLaw.chain_bound
#print axioms influence_row_sum

end AKLT
