import NT.NetworkScience.DeletionOrdering.WeightedPhaseAverage

open Finset Filter
open scoped Topology BigOperators Classical

namespace Newman
noncomputable section

/-- Sequence-wise convergence on all feasible tables approaching
an endpoint is enough for a uniform neighborhood estimate at any
fixed error tolerance. No compactness assumption on the table indices
is needed. -/
theorem local_uniform_of_sequences {T : Type*}
    (D f : ℕ→T→ℝ) (feasible : ℕ→T→Prop) (hD : ∀ n x,0 ≤ D n x)
    (hseq : ∀ (size : ℕ→ℕ) (x : ℕ→T), Tendsto size atTop atTop →
      (∀ k, feasible (size k) (x k)) →
      Tendsto (fun k => D (size k) (x k)) atTop (𝓝 0) →
      Tendsto (fun k => f (size k) (x k)) atTop (𝓝 0)) {b : ℝ} (hb : 0<b) :
    ∃ r>0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x, feasible n x → D n x<r → f n x ≤ b := by
  by_contra! hn
  have he (k : ℕ) : ∃ n ≥ k, ∃ x, feasible n x ∧ D n x<((k:ℝ)+1)⁻¹ ∧ b<f n x :=
    hn _ (inv_pos.mpr (by positivity)) k
  choose size hs x hx using he
  have hsize : Tendsto size atTop atTop :=
    tendsto_atTop_mono hs tendsto_id
  have hInv : Tendsto (fun k : ℕ => ((k:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds (x := (1:ℝ))))
  have hd : Tendsto (fun k => D (size k) (x k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => hD _ _) (fun k => (hx k).2.1.le) hInv
  have hf := hseq size x hsize (fun k => (hx k).1) hd
  obtain ⟨k,hk⟩ := ((tendsto_order.1 hf).2 _ hb).exists
  exact hk.not_gt (hx k).2.2

namespace Pairing
open Match

/-- Transfer a uniform nearby-table bound across the Eq. (29) table
mixture. A Boolean failure event can be replaced by any conditional
expected loss between zero and one. -/
theorem weighted_phase_transfer (plus : Bool) (f : ℕ → Counts → ℝ)
    (h₀ : ∀ n M, M ∈ feasibleTables (stubColor (n := n+1)) → 0 ≤ f n M)
    (h₁ : ∀ n M, M ∈ feasibleTables (stubColor (n := n+1)) → f n M ≤ 1)
    (hnear : ∀ b>0, ∃ r>0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ M,
      M ∈ feasibleTables (stubColor (n := n+1)) →
        ‖normalizedIncidence M (Fintype.card (Stub (n+1))) -
          (fun z => endpointTable plus z.1 z.2)‖<r → f n M ≤ b) :
    Tendsto (fun n => weightedTableMean (stubColor (n := n+1)) (endpointTable plus) (f n))
      atTop (𝓝 0) := by
  have hE : jointLaw (endpointTable plus) := by
    cases plus
    · exact disassortative_law
    · exact assortative_law
  apply tendsto_order.2
  constructor
  · intro t ht
    exact Eventually.of_forall fun n => ht.trans_le
      (weightedTableMean_nonneg _ _ _ (h₀ n))
  · intro t ht
    obtain ⟨r,hr,n₀,hh⟩ := hnear (t/2) (by linarith)
    have hconc := newman_weighted_tables_concentrate plus r hr
    filter_upwards [eventually_ge_atTop n₀,(tendsto_order.1 hconc).2 _ (show 0<t/2 by linarith)]
      with n hn hsmall
    have hb := weightedTableMean_le_bad (stubColor (n := n+1)) (endpointTable plus) hE.2.1
      (poolCounts plus (n+1)) (exactFull plus (n+1)) (f n)
      (fun M => r ≤ ‖normalizedIncidence M (Fintype.card (Stub (n+1)))-
        (fun z => endpointTable plus z.1 z.2)‖) (t/2) (by linarith)
      (h₁ n) (fun M hM hbad => hh n hn M hM (lt_of_not_ge hbad))
    exact hb.trans_lt (by linarith only [hsmall])

/-- The sequential criterion used by the positive cuts with moving
row sizes. -/
theorem weighted_phase_transfer_sequential (plus : Bool) (f : ℕ → Counts → ℝ)
    (h₀ : ∀ n M, M ∈ feasibleTables (stubColor (n := n+1)) → 0 ≤ f n M)
    (h₁ : ∀ n M, M ∈ feasibleTables (stubColor (n := n+1)) → f n M ≤ 1)
    (hseq : ∀ (size : ℕ→ℕ) (M : ℕ → Counts), Tendsto size atTop atTop →
      (∀ k, M k ∈ feasibleTables (stubColor (n := size k+1))) →
      Tendsto (fun k => ‖normalizedIncidence (M k) (Fintype.card (Stub (size k+1))) -
        (fun z => endpointTable plus z.1 z.2)‖) atTop (𝓝 0) →
      Tendsto (fun k => f (size k) (M k)) atTop (𝓝 0)) :
    Tendsto (fun n => weightedTableMean (stubColor (n := n+1)) (endpointTable plus) (f n))
      atTop (𝓝 0) :=
  weighted_phase_transfer plus f h₀ h₁ (fun b hb =>
    local_uniform_of_sequences
      (fun n M => ‖normalizedIncidence M (Fintype.card (Stub (n+1)))-
        (fun z => endpointTable plus z.1 z.2)‖) f
      (fun n M => M ∈ feasibleTables (stubColor (n := n+1))) (fun _ _ => norm_nonneg _) hseq hb)

#print axioms weighted_phase_transfer_sequential

end Pairing
end
end Newman
