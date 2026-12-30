import NT.NetworkScience.DeletionOrdering.SampledStubMargins
import NT.NetworkScience.DeletionOrdering.PathCuts

open Filter Finset
open scoped Topology Classical BigOperators
namespace Newman
noncomputable section

/-- The uniform neighborhood criterion with observations whose sample
space depends on population size. -/
theorem local_uniform_of_dependent_sequences {T : ℕ→Type*}
    (D f : ∀ n,T n→ℝ) (hD : ∀ n x,0≤D n x)
    (hseq : ∀ (size : ℕ→ℕ) (x : ∀ k,T (size k)), Tendsto size atTop atTop →
      Tendsto (fun k => D (size k) (x k)) atTop (𝓝 0) →
      Tendsto (fun k => f (size k) (x k)) atTop (𝓝 0)) {b : ℝ} (hb : 0<b) :
    ∃ r>0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x, D n x<r → f n x≤b := by
  by_contra! hn
  have he (k : ℕ) : ∃ n ≥ k, ∃ x, D n x<((k:ℝ)+1)⁻¹ ∧ b<f n x :=
    hn _ (inv_pos.mpr (by positivity)) k
  choose size hs x hx using he
  have hsize : Tendsto size atTop atTop := tendsto_atTop_mono hs tendsto_id
  have hInv : Tendsto (fun k : ℕ => ((k:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds (x := (1:ℝ))))
  have hd : Tendsto (fun k => D (size k) (x k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => hD _ _) (fun k => (hx k).1.le) hInv
  have hf := hseq size x hsize hd
  obtain ⟨k,hk⟩ := ((tendsto_order.1 hf).2 _ hb).exists
  exact hk.not_gt (hx k).2

namespace Pairing
open Match

abbrev EvenVertices (n : ℕ) := Fin (2*(n+1))
abbrev DegreeSample (n : ℕ) := EvenVertices n→Type3

lemma evenVertices_card_even (n : ℕ) : Fintype.card (EvenVertices n)%2=0 := by
  rw [Fintype.card_fin]
  omega

lemma evenVertices_card_diverges :
    Tendsto (fun n : ℕ => (Fintype.card (EvenVertices n):ℝ)) atTop atTop := by
  simp only [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  exact ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).const_mul_atTop
    (by norm_num)

lemma sampledStub_count_diverges (k : ℕ→ℕ) (hk : Tendsto k atTop atTop)
    (τ : ∀ n,DegreeSample (k n)) :
    Tendsto (fun n => (Fintype.card (SampledStubs (τ n)):ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (evenVertices_card_diverges.comp hk)
  change (Fintype.card (EvenVertices (k n)):ℝ)≤_
  exact_mod_cast sampledStub_card_ge (τ n)

def sampledMarginFailure (n : ℕ) (ε : ℝ) : ℝ :=
  degreeSampleMean (fun τ : DegreeSample n =>
    if ε≤‖sampledStubFraction τ-marginal‖ then 1 else 0)

theorem sampledMarginFailure_tendsto (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n => sampledMarginFailure n ε) atTop (𝓝 0) := by
  let C := ∑ i,vertex i*(1-vertex i)
  have hDen : Tendsto (fun n => (Fintype.card (EvenVertices n):ℝ)*(ε/14)^2) atTop atTop :=
    evenVertices_card_diverges.atTop_mul_const (by positivity)
  have h := (tendsto_inv_atTop_zero.comp hDen).const_mul C
  have hh : Tendsto (fun n => C/((Fintype.card (EvenVertices n):ℝ)*(ε/14)^2)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using h
  refine squeeze_zero (fun n => degreeSampleMean_nonneg _ (fun τ => by split_ifs <;> norm_num))
    (fun n => sampledStubMargins_deviation (by rw [Fintype.card_fin]; omega) hε) hh

def sampledTableFailure {n : ℕ} (plus : Bool) (τ : DegreeSample n) (ε : ℝ) : ℝ :=
  weightedTableProbability (sampledStubColor τ) (endpointTable plus) (fun M =>
    ε≤‖normalizedIncidence M (Fintype.card (SampledStubs τ))-
      (fun z => endpointTable plus z.1 z.2)‖)

lemma sampledTableFailure_nonneg {n : ℕ} (plus : Bool) (τ : DegreeSample n) (ε : ℝ) :
    0≤ sampledTableFailure plus τ ε :=
  weightedTableProbability_nonneg _ _ _

lemma sampledTableFailure_le_one {n : ℕ} (plus : Bool) (τ : DegreeSample n) (ε : ℝ) :
    sampledTableFailure plus τ ε≤1 := by
  unfold sampledTableFailure weightedTableProbability
  let color := sampledStubColor τ
  let S := feasibleTables color
  let w := unnormalizedTableMass color (endpointTable plus)
  let P (M : Counts) := ε≤‖normalizedIncidence M (Fintype.card (SampledStubs τ))-
    (fun z => endpointTable plus z.1 z.2)‖
  change (∑ M ∈ S.filter P,w M)/(∑ M ∈ S,w M)≤1
  have hw (M : Counts) : 0≤w M := tableMass_nonneg _ _ _
  have hW : 0≤∑ M ∈ S,w M := Finset.sum_nonneg fun M _ => hw M
  rcases hW.eq_or_lt with h|h
  · rw [← h,div_zero]
    exact zero_le_one
  · exact (div_le_one h).mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun M _ _ => hw M))

lemma sampledTableFailure_locally_uniform (plus : Bool) {ε b : ℝ} (hε : 0<ε) (hb : 0<b) :
    ∃ r>0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ τ : DegreeSample n,
      ‖sampledStubFraction τ-marginal‖<r → sampledTableFailure plus τ ε≤b := by
  apply local_uniform_of_dependent_sequences
    (fun n (τ : DegreeSample n) => ‖sampledStubFraction τ-marginal‖)
    (fun n (τ : DegreeSample n) => sampledTableFailure plus τ ε) (fun _ _ => norm_nonneg _) ?_ hb
  intro size τ hsize hNorm
  have hE : jointLaw (endpointTable plus) := by
    cases plus <;> first | exact disassortative_law | exact assortative_law
  have hRow (i : Type3) : Tendsto (fun n => sampledStubFraction (τ n) i) atTop (𝓝 (marginal i)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_le_pi_norm (sampledStubFraction (τ n)-marginal) i) hNorm
  exact weighted_tables_concentrate_moving_rows
    (fun n => sampledStubColor (τ n)) (endpointTable plus) hE
    (sampledStub_count_diverges size hsize τ) hRow
    (Eventually.of_forall fun n => sampledStub_even (τ n) (evenVertices_card_even (size n))) hε

/-- Under the independent input degree sampling followed by the
normalized Eq. (29) matching law, the incidence table converges in
probability to the target at both endpoints. -/
theorem sampled_mixing_tables_concentrate (plus : Bool) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n => degreeSampleMean (fun τ : DegreeSample n => sampledTableFailure plus τ ε)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro t ht
    exact Eventually.of_forall fun _ => ht.trans_le (degreeSampleMean_nonneg _ (fun τ =>
      sampledTableFailure_nonneg plus τ ε))
  · intro t ht
    obtain ⟨r,hr,n₀,hh⟩ := sampledTableFailure_locally_uniform plus hε (show 0<t/2 by linarith)
    have hMargin := sampledMarginFailure_tendsto r hr
    filter_upwards [eventually_ge_atTop n₀,(tendsto_order.1 hMargin).2 _ (show 0<t/2 by linarith)]
      with n hn hsmall
    have hpoint (τ : DegreeSample n) :
        sampledTableFailure plus τ ε≤t/2+(if r≤‖sampledStubFraction τ-marginal‖ then 1 else 0) := by
      by_cases h : r≤‖sampledStubFraction τ-marginal‖
      · rw [if_pos h]
        exact (sampledTableFailure_le_one plus τ ε).trans (by linarith)
      · rw [if_neg h,add_zero]
        exact hh n hn τ (lt_of_not_ge h)
    have hmean : degreeSampleMean (fun τ : DegreeSample n => sampledTableFailure plus τ ε)≤
        t/2+sampledMarginFailure n r := by
      refine (degreeSampleMean_mono hpoint).trans_eq ?_
      rw [degreeSampleMean_add,degreeSampleMean_const]
      rfl
    exact hmean.trans_lt (by linarith)

#print axioms sampledMarginFailure_tendsto
#print axioms sampled_mixing_tables_concentrate

end Pairing
end
end Newman
