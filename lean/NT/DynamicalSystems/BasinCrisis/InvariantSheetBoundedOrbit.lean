import NT.DynamicalSystems.BasinCrisis.ExpandingSheetTransform

namespace BasinCrisis

open Filter Set Function
open scoped Topology

noncomputable section

/-- A bounded forward orbit of the true branch belongs to the
fixed sheet. The expanding coordinate amplifies the actual
distance to the graph even if its center coordinate changes. -/
theorem ExpandingSheetBounds.bounded_orbit_on_sheet {Z : Type*} [MetricSpace Z]
    {X : ℝ→Z→ℝ} {Y : ℝ→Z→Z} {Λ A B a w τ k : ℝ}
    (h : ExpandingSheetBounds X Y Λ A B) {g : Z→ℝ} (hg : SmallSheet g a w τ)
    (hτ : 0 ≤ τ) (hP : 1 < Λ-τ*B)
    (hGraph : ∀ z, sheetResidual X Y k g z (g z)=0)
    (x : ℕ→ℝ) (z : ℕ→Z)
    (hx : ∀ n, x (n+1)=X (x n) (z n)-k)
    (hz : ∀ n, z (n+1)=Y (x n) (z n))
    {C : ℝ} (hBound : ∀ n, |x n-a| ≤ C) : ∀ n, x n=g (z n) := by
  let p := Λ-τ*B
  let d (n : ℕ) := |x n-g (z n)|
  have hStep (n : ℕ) : p*d n ≤ d (n+1) := by
    have hh := h.residual_dist_lower (k:=k) hg hτ (z n) (x n) (g (z n))
    rw [hGraph,sub_zero] at hh
    exact hh.trans_eq (by simp only [d,hx,hz,sheetResidual])
  have hAll (n i : ℕ) : p^i*d n ≤ d (n+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      have h := mul_le_mul_of_nonneg_left ih (show 0 ≤ p by linarith)
      calc
        _ = p*(p^i*d n) := by ring
        _ ≤ _ := h.trans (hStep (n+i))
  have hCap (n : ℕ) : d n ≤ C+w := by
    dsimp only [d]
    rw [show x n-g (z n)=(x n-a)-(g (z n)-a) by ring]
    exact (abs_sub _ _).trans (add_le_add (hBound n) (hg.1 (z n)))
  intro n
  by_contra hn
  have hd : 0 < d n := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hTop : Tendsto (fun i : ℕ => p^i) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hP
  have hc : ∀ᶠ i : ℕ in atTop, (C+w)/d n < p^i := hTop.eventually (eventually_gt_atTop _)
  obtain ⟨i,hi⟩ := hc.exists
  exact ((div_lt_iff₀ hd).mp hi).not_ge ((hAll n i).trans (hCap (n+i)))

#print axioms ExpandingSheetBounds.bounded_orbit_on_sheet

end
end BasinCrisis
