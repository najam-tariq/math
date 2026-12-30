import NT.NetworkScience.DeletionOrdering.SampledPhaseTransfer
import NT.NetworkScience.DeletionOrdering.MovingInternalDegree
import NT.NetworkScience.DeletionOrdering.MovingSubcriticalRows

open Filter Finset
open scoped Topology Classical BigOperators
namespace Newman
noncomputable section
namespace Pairing

open Match SubsetSample FiniteAverage

abbrev SampledClass {A : Type*} (τ : A→ Type3) (i : Type3) := {v : A // τ v=i}

def sampledVertexLabels {A : Type*} (τ : A→ Type3) {i : Type3} (v : SampledClass τ i) :
    Fin (degree i) ↪ Row (sampledStubColor τ) i where
  toFun a := ⟨⟨v.1,Fin.cast (congrArg degree v.2).symm a⟩,v.2⟩
  inj' := fun _ _ h => Fin.ext (congrArg (fun x : Row (sampledStubColor τ) i => x.1.2.val) h)

def sampledTwoVertexLabels {A : Type*} (τ : A→ Type3) {i : Type3}
    (v w : SampledClass τ i) (hv : v≠w) :
    Fin (degree i) ⊕ Fin (degree i) ↪ Row (sampledStubColor τ) i where
  toFun := Sum.elim (sampledVertexLabels τ v) (sampledVertexLabels τ w)
  inj' := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl ((sampledVertexLabels τ v).injective h)
      | inr b => exact (hv (Subtype.ext (congrArg (fun x : Row (sampledStubColor τ) i => x.1.1) h))).elim
    | inr a =>
      cases b with
      | inl b => exact (hv (Subtype.ext (congrArg (fun x : Row (sampledStubColor τ) i => x.1.1) h.symm))).elim
      | inr b => exact congrArg Sum.inr ((sampledVertexLabels τ w).injective h)

def sampledInternalDegree {A : Type*} [Fintype A] {τ : A→ Type3} {M : Counts} {i : Type3}
    (p : Full (sampledStubColor τ) M) (v : SampledClass τ i) : ℕ :=
  yesCount (readMask (sampledVertexLabels τ v) (rowInternal p i))

def sampledDegreeIndicator {A : Type*} [Fintype A] {τ : A→ Type3} {M : Counts} {i : Type3}
    (k : ℕ) (p : Full (sampledStubColor τ) M) (v : SampledClass τ i) : ℝ :=
  if sampledInternalDegree p v=k then 1 else 0

lemma sampledDegreeIndicator_nonneg {A : Type*} [Fintype A] {τ : A→ Type3} {M : Counts} {i : Type3}
    (k : ℕ) (p : Full (sampledStubColor τ) M) (v : SampledClass τ i) : 0≤ sampledDegreeIndicator k p v := by
  unfold sampledDegreeIndicator
  split_ifs <;> norm_num

lemma sampledDegreeIndicator_le_one {A : Type*} [Fintype A] {τ : A→ Type3} {M : Counts} {i : Type3}
    (k : ℕ) (p : Full (sampledStubColor τ) M) (v : SampledClass τ i) : sampledDegreeIndicator k p v≤1 := by
  unfold sampledDegreeIndicator
  split_ifs <;> norm_num

private theorem readMask_congr_decidable {L R : Type*} (d : DecidableEq R)
    (e : L ↪ R) (S : Finset R) : @readMask L R d e S = @readMask L R (Classical.decEq R) e S :=
  congrArg (fun d => @readMask L R d e S) (Subsingleton.elim _ _)

lemma sampled_degree_mean_repr {A : Type*} [Fintype A] {τ : A→ Type3} {M : Counts} {i : Type3}
    (k : ℕ) (v : SampledClass τ i) :
    FiniteAverage.mean (fun p : Full (sampledStubColor τ) M => sampledDegreeIndicator k p v) =
      tableObservable (sampledStubColor τ) M i (sampledVertexLabels τ v)
        (countIndicator (L := Fin (degree i)) k) := by
  simp only [FiniteAverage.mean,tableObservable,sampledDegreeIndicator,sampledInternalDegree,countIndicator,readMask_congr_decidable]

lemma sampled_degree_pair_mean_repr {A : Type*} [Fintype A] {τ : A→ Type3} {M : Counts} {i : Type3}
    (k : ℕ) (v w : SampledClass τ i) (h : v≠w) :
    FiniteAverage.mean (fun p : Full (sampledStubColor τ) M => sampledDegreeIndicator k p v*sampledDegreeIndicator k p w) =
      tableObservable (sampledStubColor τ) M i (sampledTwoVertexLabels τ v w h)
        (fun mask => countIndicator k (mask ∘ Sum.inl)*countIndicator k (mask ∘ Sum.inr)) := by
  simp only [FiniteAverage.mean,tableObservable,sampledDegreeIndicator,sampledInternalDegree,countIndicator,readMask_congr_decidable]
  rfl

lemma sampledClass_card {A : Type*} [Fintype A] (τ : A→ Type3) (i : Type3) :
    Fintype.card (SampledClass τ i)=sampledClassCount τ i := by
  rw [sampledClassCount,← Fintype.card_subtype]

lemma sampledRow_card_class {A : Type*} [Fintype A] (τ : A→ Type3) (i : Type3) :
    Fintype.card (Row (sampledStubColor τ) i)=Fintype.card (SampledClass τ i)*degree i := by
  rw [sampledRow_card,sampledClass_card]

lemma endpoint_internalParameter (plus : Bool) (i : Type3) :
    endpointTable plus i i/marginal i=internalParameter plus i := by
  cases plus <;> fin_cases i <;>
    norm_num [endpointTable,disassortative,assortative,minusNumerator,plusNumerator,
      marginal,internalParameter,diagonalRate,rowRate,poolCounts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

lemma endpoint_diag_lt_marginal (plus : Bool) (i : Type3) :
    endpointTable plus i i< marginal i := by
  cases plus <;> fin_cases i <;>
    norm_num [endpointTable,disassortative,assortative,minusNumerator,plusNumerator,
      marginal,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

lemma normalized_incidence_cell_limit {N : ℕ→ℕ} (plus : Bool) (M : ℕ→ Counts)
    (h : Tendsto (fun n => ‖normalizedIncidence (M n) (N n)-
      (fun z => endpointTable plus z.1 z.2)‖) atTop (𝓝 0)) (i j : Type3) :
    Tendsto (fun n => (M n i j:ℝ)/(N n:ℝ)) atTop (𝓝 (endpointTable plus i j)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    norm_le_pi_norm (normalizedIncidence (M n) (N n)-(fun z => endpointTable plus z.1 z.2)) (i,j)) h

lemma sampled_row_fraction_limit (plus : Bool) (size : ℕ→ℕ) (τ : ∀ n,DegreeSample (size n))
    (M : ℕ→ Counts) [∀ n,Nonempty (Full (sampledStubColor (τ n)) (M n))]
    (hNear : Tendsto (fun n => ‖normalizedIncidence (M n) (Fintype.card (SampledStubs (τ n)))-
      (fun z => endpointTable plus z.1 z.2)‖) atTop (𝓝 0)) (i : Type3) :
    Tendsto (fun n => sampledStubFraction (τ n) i) atTop (𝓝 (marginal i)) := by
  have hE : jointLaw (endpointTable plus) := by cases plus <;> first | exact disassortative_law | exact assortative_law
  have h := tendsto_finset_sum (Finset.univ : Finset Type3) (fun j _ =>
    normalized_incidence_cell_limit plus M hNear i j)
  rw [hE.2.2 i] at h
  apply h.congr
  intro n
  let p : Full (sampledStubColor (τ n)) (M n) := Classical.choice inferInstance
  have hr := (feasible_table_constraints _ _ p).1 i
  unfold sampledStubFraction
  rw [← Finset.sum_div,hr,Nat.cast_sum]

lemma sampled_class_card_diverges (plus : Bool) (size : ℕ→ℕ) (τ : ∀ n,DegreeSample (size n))
    (M : ℕ→ Counts) [∀ n,Nonempty (Full (sampledStubColor (τ n)) (M n))]
    (hsize : Tendsto size atTop atTop)
    (hNear : Tendsto (fun n => ‖normalizedIncidence (M n) (Fintype.card (SampledStubs (τ n)))-
      (fun z => endpointTable plus z.1 z.2)‖) atTop (𝓝 0)) (i : Type3) :
    Tendsto (fun n => (Fintype.card (SampledClass (τ n) i):ℝ)) atTop atTop := by
  have hp : 0< marginal i := marginal_pos i
  have hN := sampledStub_count_diverges size hsize τ
  have hRow := sampled_row_fraction_limit plus size τ M hNear i
  have hd (r : ℕ) := eventually_le_of_ratio_size_pos
    (fun n => Fintype.card (SampledStubs (τ n)))
    (fun n => Fintype.card (Row (sampledStubColor (τ n)) i))
    (marginal i) hp hN hRow r
  apply tendsto_atTop.mpr
  intro t
  obtain ⟨r,hr⟩ := exists_nat_ge t
  filter_upwards [hd (r*degree i)] with n hn
  rw [sampledRow_card_class] at hn
  have hdeg : 0< degree i := Nat.zero_lt_succ _
  exact hr.trans (Nat.cast_le.mpr (Nat.le_of_mul_le_mul_right hn hdeg))

set_option maxHeartbeats 2500000 in
/-- The empirical internal degree law along moving sampled class
populations. The two-vertex mask controls covariance directly. -/
theorem sampled_empirical_internal_degree (plus : Bool) (i : Type3) (k : ℕ)
    (size : ℕ→ℕ) (τ : ∀ n,DegreeSample (size n)) (M : ℕ→ Counts)
    [∀ n,Nonempty (Full (sampledStubColor (τ n)) (M n))]
    (hsize : Tendsto size atTop atTop)
    (hNear : Tendsto (fun n => ‖normalizedIncidence (M n) (Fintype.card (SampledStubs (τ n)))-
      (fun z => endpointTable plus z.1 z.2)‖) atTop (𝓝 0))
    (hv : ∀ n,2≤ Fintype.card (SampledClass (τ n) i)) {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n => FiniteAverage.mean (fun p : Full (sampledStubColor (τ n)) (M n) =>
        if ε≤ |FiniteAverage.mean (fun v : SampledClass (τ n) i => sampledDegreeIndicator k p v)-
          binomialMass (degree i) k (internalParameter plus i)| then 1 else 0)) atTop (𝓝 0) := by
  let Ω (n : ℕ) := Full (sampledStubColor (τ n)) (M n)
  let V (n : ℕ) := SampledClass (τ n) i
  let enum (n : ℕ) := Fintype.equivFin (V n)
  let u (n : ℕ) : V n := (enum n).symm ⟨0,by have h : 2≤Fintype.card (V n) := hv n; omega⟩
  let v (n : ℕ) : V n := (enum n).symm ⟨1,by have h : 2≤Fintype.card (V n) := hv n; omega⟩
  have huv (n : ℕ) : u n≠v n := by
    intro h
    have hh := (enum n).symm.injective h
    exact Nat.zero_ne_one (congrArg Fin.val hh)
  letI (n : ℕ) : Nonempty (V n) := ⟨u n⟩
  let N (n : ℕ) := Fintype.card (SampledStubs (τ n))
  let f (n : ℕ) (p : Ω n) (w : V n) := sampledDegreeIndicator k p w
  let m := binomialMass (degree i) k (internalParameter plus i)
  let g := countIndicator (L := Fin (degree i)) k
  let g₂ (mask : Fin (degree i) ⊕ Fin (degree i)→ Bool) := g (mask ∘ Sum.inl)*g (mask ∘ Sum.inr)
  let p₁ (n : ℕ) := tableObservable (sampledStubColor (τ n)) (M n) i
    (sampledVertexLabels (τ n) (u n)) g
  let p₂ (n : ℕ) := tableObservable (sampledStubColor (τ n)) (M n) i
    (sampledTwoVertexLabels (τ n) (u n) (v n) (huv n)) g₂
  have hE : jointLaw (endpointTable plus) := by cases plus <;> first | exact disassortative_law | exact assortative_law
  have hle : ∀ᶠ n in atTop, M n i i ≤ Fintype.card (Row (sampledStubColor (τ n)) i) := by
    exact Eventually.of_forall fun n => by
      let p : Ω n := Classical.choice inferInstance
      rw [← rowInternal_card p i]
      exact Finset.card_le_univ _
  have hObs {L : Type} [Fintype L] [DecidableEq L]
      (e : ∀ n,L ↪ Row (sampledStubColor (τ n)) i) (a : (L→ Bool)→ℝ) :
      Tendsto (fun n => tableObservable (sampledStubColor (τ n)) (M n) i (e n) a) atTop
        (𝓝 (iidExpectation (internalParameter plus i) a)) := by
    rw [← endpoint_internalParameter]
    exact tableObservable_sizes N _ M i e (endpointTable plus i i) (marginal i)
      (hE.2.1 i i) (endpoint_diag_lt_marginal plus i) (sampledStub_count_diverges size hsize τ)
      hle (normalized_incidence_cell_limit plus M hNear i i) (sampled_row_fraction_limit plus size τ M hNear i) a
  have h₁ : Tendsto p₁ atTop (𝓝 m) := by
    simpa only [p₁,g,iid_countIndicator,Fintype.card_fin,m] using
      hObs (fun n => sampledVertexLabels (τ n) (u n)) g
  have h₂ : Tendsto p₂ atTop (𝓝 (m^2)) := by
    have h := hObs (fun n => sampledTwoVertexLabels (τ n) (u n) (v n) (huv n)) g₂
    simpa only [p₂,g₂,iidExpectation_sum_product,g,iid_countIndicator,Fintype.card_fin,m,pow_two] using h
  have hp (n : ℕ) (w : V n) : FiniteAverage.mean (fun p : Ω n => f n p w)=p₁ n := by
    dsimp only [f,p₁]
    rw [sampled_degree_mean_repr]
    exact tableObservable_binding_independent (sampledStubColor (τ n)) (M n) i
      (sampledVertexLabels (τ n) w) (sampledVertexLabels (τ n) (u n)) g
  have hq (n : ℕ) (w z : V n) (h : w≠z) : FiniteAverage.mean (fun p : Ω n => f n p w*f n p z)=p₂ n := by
    dsimp only [f,p₂]
    rw [sampled_degree_pair_mean_repr k w z h]
    exact tableObservable_binding_independent (sampledStubColor (τ n)) (M n) i
      (sampledTwoVertexLabels (τ n) w z h) (sampledTwoVertexLabels (τ n) (u n) (v n) (huv n)) g₂
  have hq₀ (n : ℕ) : 0≤ p₂ n := by
    rw [← hq n (u n) (v n) (huv n)]
    exact div_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (sampledDegreeIndicator_nonneg _ _ _)
      (sampledDegreeIndicator_nonneg _ _ _)) (Nat.cast_nonneg _)
  exact empirical_probability_tendsto f m
    (empirical_error_tendsto f (fun _ _ _ => sampledDegreeIndicator_nonneg _ _ _)
      (fun _ _ _ => sampledDegreeIndicator_le_one _ _ _) p₁ p₂ m hq₀ hp hq
      (sampled_class_card_diverges plus size τ M hsize hNear i) h₁ h₂) ε hε

#print axioms sampled_empirical_internal_degree

end Pairing
end
end Newman
