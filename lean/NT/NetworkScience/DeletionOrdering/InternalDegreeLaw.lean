import NT.NetworkScience.DeletionOrdering.InternalObservables
import NT.NetworkScience.DeletionOrdering.EmpiricalConcentration

open Finset Filter
open scoped Topology BigOperators Classical

namespace Newman
noncomputable section

namespace SubsetSample

variable {L : Type*} [Fintype L] [DecidableEq L]

lemma noCount_eq (mask : L→Bool) : noCount mask=Fintype.card L-yesCount mask := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset L)) (fun l => mask l)
  change yesCount mask+noCount mask=(Finset.univ : Finset L).card at h
  rw [Finset.card_univ] at h
  omega

def maskOfCountEquiv (k : ℕ) : {mask : L→Bool // yesCount mask=k} ≃ Sized L k where
  toFun m := ⟨Finset.univ.filter (fun l => m.1 l),m.2⟩
  invFun S :=
    ⟨fun l => decide (l∈S.1), by
      have h : (Finset.univ.filter (fun l => decide (l∈S.1)))=S.1 := by ext l; simp
      unfold yesCount
      exact (congrArg Finset.card h).trans S.2⟩
  left_inv m := Subtype.ext (by funext l; cases h : m.1 l <;> simp [h])
  right_inv S := Subtype.ext (by ext l; simp)

def countIndicator {L : Type*} [Fintype L] (k : ℕ) (mask : L→Bool) : ℝ :=
  if yesCount mask=k then 1 else 0

def binomialMass (d k : ℕ) (p : ℝ) : ℝ :=
  (d.choose k:ℝ)*p^k*(1-p)^(d-k)

/-- The number of internal selected stubs at a named vertex has the
usual binomial mass under the independent limiting mask. -/
theorem iid_countIndicator (p : ℝ) (k : ℕ) :
    iidExpectation p (countIndicator (L := L) k) = binomialMass (Fintype.card L) k p := by
  unfold iidExpectation countIndicator binomialMass
  simp_rw [bernoulliWeight_eq_powers,noCount_eq,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
  have hs : (∑ mask∈(Finset.univ.filter (fun m : L→Bool => yesCount m=k)),
      p^yesCount mask*(1-p)^(Fintype.card L-yesCount mask)) =
        ∑ _mask∈(Finset.univ.filter (fun m : L→Bool => yesCount m=k)),
          p^k*(1-p)^(Fintype.card L-k) := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [(Finset.mem_filter.mp hm).2]
  rw [hs,Finset.sum_const,nsmul_eq_mul,← Fintype.card_subtype,
    Fintype.card_congr (maskOfCountEquiv (L := L) k),sized_card]
  ring

end SubsetSample

namespace Pairing
open Match SubsetSample FiniteAverage

abbrev TypeVertices (n : ℕ) (i : Type3) := Fin (vertices n i)

def vertexLabels {n : ℕ} {i : Type3} (v : TypeVertices n i) :
    Fin (degree i) ↪ Row (stubColor (n := n)) i where
  toFun a := ⟨⟨i,v,a⟩,rfl⟩
  inj' := fun a b h => Fin.ext (congrArg (fun x : Row (stubColor (n := n)) i => x.1.2.2.val) h)

def twoVertexLabels {n : ℕ} {i : Type3} (v w : TypeVertices n i) (hv : v ≠ w) :
    Fin (degree i) ⊕ Fin (degree i) ↪ Row (stubColor (n := n)) i where
  toFun := Sum.elim (vertexLabels v) (vertexLabels w)
  inj' := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl ((vertexLabels v).injective h)
      | inr b =>
        exact (hv (Fin.ext (congrArg (fun x : Row (stubColor (n := n)) i => x.1.2.1.val) h))).elim
    | inr a =>
      cases b with
      | inl b =>
        exact (hv (Fin.ext (congrArg (fun x : Row (stubColor (n := n)) i => x.1.2.1.val) h.symm))).elim
      | inr b => exact congrArg Sum.inr ((vertexLabels w).injective h)

def internalDegree {n : ℕ} {M : Counts} {i : Type3}
    (p : Full (stubColor (n := n)) M) (v : TypeVertices n i) : ℕ :=
  yesCount (readMask (vertexLabels v) (rowInternal p i))

def degreeIndicator {n : ℕ} {M : Counts} {i : Type3} (k : ℕ)
    (p : Full (stubColor (n := n)) M) (v : TypeVertices n i) : ℝ :=
  if internalDegree p v=k then 1 else 0

lemma degreeIndicator_nonneg {n : ℕ} {M : Counts} {i : Type3} (k : ℕ)
    (p : Full (stubColor (n := n)) M) (v : TypeVertices n i) :
    0 ≤ degreeIndicator k p v := by unfold degreeIndicator; split_ifs <;> norm_num

lemma degreeIndicator_le_one {n : ℕ} {M : Counts} {i : Type3} (k : ℕ)
    (p : Full (stubColor (n := n)) M) (v : TypeVertices n i) :
    degreeIndicator k p v ≤ 1 := by unfold degreeIndicator; split_ifs <;> norm_num

def leftVertex (n : ℕ) (i : Type3) : TypeVertices (n+1) i := ⟨0,by
  have h (j : Type3) : 2 ≤ (![120000,55000,3000] : Type3→ℕ) j := by fin_cases j <;> decide
  unfold vertices
  have h' := Nat.mul_le_mul_left (n+1) (h i)
  omega⟩

def rightVertex (n : ℕ) (i : Type3) : TypeVertices (n+1) i := ⟨1,by
  have h (j : Type3) : 2 ≤ (![120000,55000,3000] : Type3→ℕ) j := by fin_cases j <;> decide
  unfold vertices
  have h' := Nat.mul_le_mul_left (n+1) (h i)
  omega⟩

lemma distinct_vertices (n : ℕ) (i : Type3) : leftVertex n i ≠ rightVertex n i := by
  intro h
  exact Nat.zero_ne_one (congrArg Fin.val h)

lemma internal_label_budget (plus : Bool) (n : ℕ) (i : Type3) :
    2*degree i ≤ diagonalRate plus i*(n+1) := by
  have h : 2*degree i ≤ diagonalRate plus i := by cases plus <;> fin_cases i <;> decide
  apply h.trans
  have hh := Nat.mul_le_mul_left (diagonalRate plus i) (show 1 ≤ n+1 by omega)
  simpa only [mul_one] using hh

def internalParameter (plus : Bool) (i : Type3) : ℝ := (diagonalRate plus i:ℝ)/rowRate i

/-- Under the exact finite mixed matching law, the empirical fraction
of each internal degree class converges in probability to its
binomial mass. The covariance is controlled by the two distinct
vertex mask law, rather than by assuming the vertices independent. -/
theorem empirical_internal_degree (plus : Bool) (i : Type3) (k : ℕ) {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n : ℕ =>
      FiniteAverage.mean (fun p : Full (stubColor (n := n+1)) (poolCounts plus (n+1)) =>
        if ε ≤ |FiniteAverage.mean (fun v : TypeVertices (n+1) i => degreeIndicator k p v) -
          binomialMass (degree i) k (internalParameter plus i)| then 1 else 0)) atTop (𝓝 0) := by
  let Ω (n : ℕ) := Full (stubColor (n := n+1)) (poolCounts plus (n+1))
  let V (n : ℕ) := TypeVertices (n+1) i
  letI (n : ℕ) : Nonempty (V n) := ⟨leftVertex n i⟩
  let f (n : ℕ) (p : Ω n) (v : V n) := degreeIndicator k p v
  let m := binomialMass (degree i) k (internalParameter plus i)
  let g := countIndicator (L := Fin (degree i)) k
  let g₂ (mask : Fin (degree i) ⊕ Fin (degree i) → Bool) :=
    g (mask ∘ Sum.inl)*g (mask ∘ Sum.inr)
  let p₁ (n : ℕ) := matchingObservable plus i (vertexLabels (leftVertex n i)) g
  let p₂ (n : ℕ) := matchingObservable plus i
    (twoVertexLabels (leftVertex n i) (rightVertex n i) (distinct_vertices n i)) g₂
  have h₁ : Tendsto p₁ atTop (𝓝 m) := by
    have he := matchingObservable_tendsto plus i (fun n => vertexLabels (leftVertex n i)) g
    simpa only [p₁,g,iid_countIndicator,Fintype.card_fin,m,internalParameter] using he
  have h₂ : Tendsto p₂ atTop (𝓝 (m^2)) := by
    have he := matchingObservable_tendsto plus i
      (fun n => twoVertexLabels (leftVertex n i) (rightVertex n i) (distinct_vertices n i)) g₂
    simpa only [p₂,g₂,iidExpectation_sum_product,g,iid_countIndicator,Fintype.card_fin,m,internalParameter,pow_two] using he
  have hV : Tendsto (fun n => (Fintype.card (V n):ℝ)) atTop atTop := by
    have hc (j : Type3) : 0 < ((![120000,55000,3000] : Type3→ℕ) j:ℝ) := by
      fin_cases j <;> norm_num
    have he (n : ℕ) : (Fintype.card (V n):ℝ)=((n:ℝ)+1) * ((![120000,55000,3000] : Type3→ℕ) i:ℝ) := by
      have hcard : Fintype.card (V n)=vertices (n+1) i := Fintype.card_fin _
      rw [hcard,vertices]
      push_cast
      rfl
    simp_rw [he]
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds (x := (1:ℝ)))).atTop_mul_const (hc i)
  have hp (n : ℕ) (v : V n) : FiniteAverage.mean (fun p : Ω n => f n p v)=p₁ n := by
    change matchingObservable plus i (vertexLabels v) g = _
    apply matchingObservable_embedding_independent
    rw [Fintype.card_fin]
    have hh := internal_label_budget plus n i
    omega
  have hq (n : ℕ) (v w : V n) (h : v ≠ w) : FiniteAverage.mean (fun p : Ω n => f n p v*f n p w)=p₂ n := by
    change matchingObservable plus i (twoVertexLabels v w h) g₂ = _
    apply matchingObservable_embedding_independent
    simpa only [Fintype.card_sum,Fintype.card_fin,two_mul] using internal_label_budget plus n i
  have hq₀ (n : ℕ) : 0 ≤ p₂ n := by
    rw [← hq n (leftVertex n i) (rightVertex n i) (distinct_vertices n i)]
    exact div_nonneg (Finset.sum_nonneg fun p _ =>
      mul_nonneg (degreeIndicator_nonneg _ _ _) (degreeIndicator_nonneg _ _ _)) (Nat.cast_nonneg _)
  exact empirical_probability_tendsto f m
    (empirical_error_tendsto f (fun n p v => degreeIndicator_nonneg _ _ _)
      (fun n p v => degreeIndicator_le_one _ _ _) p₁ p₂ m hq₀ hp hq hV h₁ h₂) ε hε

#print axioms SubsetSample.iid_countIndicator
#print axioms empirical_internal_degree

end Pairing
end
end Newman
