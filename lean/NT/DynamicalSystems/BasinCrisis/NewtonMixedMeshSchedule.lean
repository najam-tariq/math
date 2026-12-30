import NT.DynamicalSystems.BasinCrisis.NewtonChooseMeshBudgets

namespace BasinCrisis
namespace CoupledNewtonData

open Filter NewtonOldState
open scoped Topology

noncomputable section

/-- Numeric room for both the centered-state comparison and the
difference of the paired residuals. The mixed exponent can be larger
than the original one-angle exponent. -/
structure NewtonAngleMeshBudgets (q p : ℝ) (m : ℕ) (K E move : ℕ → ℝ) : Prop where
  cap : 0 ≤ q
  cap_small : q < 1
  p_nonneg : 0 ≤ p
  errors : ∀ i, 0 ≤ E i
  moves : ∀ i, 0 ≤ move i
  summable_moves : Summable move
  room : (∑' i, move i) ≤ q
  mixed_move : ∀ i, 3*(p*K i^m)*E i ≤ move i
  mixed_restart : ∀ i, 3*(p*K i^m)*(E i)^2 ≤ E (i+1)

set_option maxHeartbeats 850000 in
/-- A double-exponential envelope absorbs any prescribed fixed power
of the geometric mesh cost, with a common summable movement room. -/
theorem newton_mixed_padded_schedule {D K₀ a p : ℝ} (hD : 0 < D) (hK₀ : 2 ≤ K₀)
    (ha : 1 ≤ a) (hp : 0 ≤ p) (m : ℕ) :
    ∃ σ₀ : ℝ, ∃ E move : ℕ → ℝ, 0 < σ₀ ∧ σ₀ ≤ 1/8 ∧ 2*σ₀ ≤ E 0 ∧
      Tendsto E atTop (𝓝 0) ∧ (∑' i, move i) ≤ D ∧
      (∀ i, (K₀*a^i)^50*E i ≤ move i) ∧
      (∀ i, 2*((K₀*a^i)^114*(E i)^2) ≤ E (i+1)) ∧
      NewtonAngleMeshBudgets (1/2) p m (fun i => K₀*a^i) E move := by
  let n := max 114 m
  let L := max 2 (3*p)
  let A := L*K₀^n
  let b := a^n
  let D' := min D (1/2)
  have hn₁ : 50 ≤ n := (by decide : (50:ℕ) ≤ 114).trans (le_max_left _ _)
  have hn₂ : 114 ≤ n := le_max_left _ _
  have hnm : m ≤ n := le_max_right _ _
  have hL : 2 ≤ L := le_max_left _ _
  have hL₀ : 0 < L := (by norm_num : (0:ℝ) < 2).trans_le hL
  have hK : 0 < K₀ := by linarith
  have hA : 0 < A := mul_pos hL₀ (pow_pos hK n)
  have hb : 1 ≤ b := one_le_pow₀ ha
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hD' : 0 < D' := lt_min hD (by norm_num)
  obtain ⟨q,σ,hq,hq₁,hσ,hσ₁,hroom,hInit⟩ := newton_room_for_seed hD' hA hb hA.le
  let E := newtonTolerance A b q
  let move (i : ℕ) := (A/(A*b))*q^(i+1)
  have hq₂ : q < 1 := by linarith
  have hE (i : ℕ) : 0 ≤ E i := by unfold E newtonTolerance; positivity
  have hm (i : ℕ) : 0 ≤ move i := by unfold move; positivity
  have hSum := newtonGeometric_displacement_sum (div_nonneg hA.le (mul_pos hA hb₀).le) hq.le hq₂
  have hTot : (∑' i, move i) ≤ D' := hSum.tsum_eq.trans_le hroom
  have hES (i : ℕ) : A*b^i*(E i)^2 = E (i+1) := newtonTolerance_succ hA hb₀ i
  have hMu (i : ℕ) : A*b^i*E i ≤ move i := newtonTolerance_correction hA hb₀ hA.le hq.le hq₂.le i
  have huv (i j : ℕ) (hj : j ≤ n) {c : ℝ} (hc : 0 ≤ c) (hcL : c ≤ L) :
      c*(K₀*a^i)^j ≤ A*b^i := by
    have hbase : 1 ≤ K₀*a^i := by
      have h := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=i) ha) hK.le
      linarith
    have hv := mul_le_mul hcL (pow_le_pow_right₀ hbase hj) (pow_nonneg (zero_le_one.trans hbase) _) hL₀.le
    exact hv.trans_eq (by unfold A b; rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm i n]; ring)
  have hGeo : Tendsto (fun i : ℕ => (1/A)*q^(i+1)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq₂).const_mul ((1/A)*q)
    convert h using 1
    · funext i
      rw [pow_succ]
      ring
    · rw [mul_zero]
  refine ⟨σ,E,move,hσ,hσ₁,hInit,squeeze_zero hE (newtonTolerance_geometric hA hb hq.le hq₂.le) hGeo,
    hTot.trans (min_le_left _ _),?_,?_,?_⟩
  · intro i
    have h := huv i 50 hn₁ (c:=1) (by norm_num) (by linarith)
    rw [one_mul] at h
    exact (mul_le_mul_of_nonneg_right h (hE i)).trans (hMu i)
  · intro i
    have h := mul_le_mul_of_nonneg_right (huv i 114 hn₂ (by norm_num : (0:ℝ) ≤ 2) hL) (sq_nonneg (E i))
    exact ((by ring : 2*((K₀*a^i)^114*(E i)^2) = (2*(K₀*a^i)^114)*(E i)^2).le.trans h).trans_eq (hES i)
  · have hp' : 0 ≤ 3*p := by positivity
    have hL' : 3*p ≤ L := le_max_right _ _
    exact ⟨by norm_num,by norm_num,hp,hE,hm,hSum.summable,hTot.trans (min_le_right _ _),
      fun i => ((by ring : 3*(p*(K₀*a^i)^m)*E i = (3*p*(K₀*a^i)^m)*E i).le.trans
        (mul_le_mul_of_nonneg_right (huv i m hnm hp' hL') (hE i))).trans (hMu i),
      fun i => ((by ring : 3*(p*(K₀*a^i)^m)*(E i)^2 = (3*p*(K₀*a^i)^m)*(E i)^2).le.trans
        (mul_le_mul_of_nonneg_right (huv i m hnm hp' hL') (sq_nonneg (E i)))).trans_eq (hES i)⟩

set_option maxHeartbeats 1700000 in
/-- Choose the existing literal Newton mesh and the mixed-angle budget
together, using the same widths, tolerances and summable movement. -/
theorem choose_literal_mixed_mesh_budgets {s w ε C D γ p : ℝ} {n m : ℕ}
    (hs : 0 < s) (hw : 0 < w) (hε : 0 < ε) (hC : 0 ≤ C) (hD : 0 < D) (hγ : 0 < γ) (hp : 0 ≤ p) :
    ∃ b σ₀ : ℝ, 0 < b ∧ b ≤ 1/16 ∧ 0 < σ₀ ∧ σ₀ ≤ 1/8 ∧
      ∀ ρ σ₂ : ℝ, 0 ≤ ρ → ρ ≤ b → 0 ≤ σ₂ → σ₂+C*D ≤ b →
        ∃ K E movement : ℕ → ℝ, 2*σ₀ ≤ E 0 ∧
          NewtonLiteralMeshBudgets s w ε ρ C σ₂ D γ n K E movement ∧
          NewtonAngleMeshBudgets (1/2) p m K E movement := by
  obtain ⟨b,hb,hb₁,hSmall⟩ := literal_uniform_pivot_room (s₀:=s) (V:=3*s/4)
    (T:=s/2) (H:=s/4) (C:=C) (n:=n) (by linarith) (by linarith) hγ hε
  obtain ⟨K₀,hK₀,hCost⟩ := newtonFive_cost_budget (s:=s) (ρ:=1/16) hw hγ hε (by norm_num) hC n
  let a : ℝ := 2^(n+1)
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  obtain ⟨σ₀,E,movement,hσ,hσ₁,hInit,hLim,hD',hMove,hErr,hPair⟩ :=
    newton_mixed_padded_schedule hD (show 2 ≤ K₀ by linarith) ha hp m
  refine ⟨b,σ₀,hb,hb₁,hσ,hσ₁,?_⟩
  intro ρ σ₂ hρ hρb hσ₂ hDr
  let K (i : ℕ) := K₀*a^i
  have hCst (i : ℕ) := hCost i
  have hlo (i : ℕ) : s ≤ newtonFiveWork s w i 0 :=
    (newtonWorkWidth_above_fixed (m:=5) (i:=0) (n:=i) hw (by decide) (by decide)).le
  have hAct (i : ℕ) :
      literalLogResponseCost (newtonFiveWork s w i 2) (newtonFiveWork s w i 3) ρ C ≤ K i := by
    have hmono : literalLogResponseCost (newtonFiveWork s w i 2) (newtonFiveWork s w i 3) ρ C ≤
        literalLogResponseCost (newtonFiveWork s w i 2) (newtonFiveWork s w i 3) (1/16) C := by
      unfold literalLogResponseCost
      have hgap := half_pos (sub_pos.mpr (newtonFiveWork_lt (s:=s) hw i 2))
      have hn : 0 ≤ max (2/((newtonFiveWork s w i 2-newtonFiveWork s w i 3)/2)) (8*C) :=
        (div_nonneg (by norm_num : (0:ℝ) ≤ 2) hgap.le).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right (by linarith [hρb.trans hb₁]) hn
    exact hmono.trans (hCst i).2.2.2.2.2.2
  have hTest (i : ℕ) : NewtonFirstTwoPivotTests (newtonFiveWork s w i 0) (3*s/4) ε ρ γ n := by
    have e := hSmall _ ρ σ₂ (hlo i) hρ hρb hσ₂ ((le_add_of_nonneg_right (mul_nonneg hC hD.le)).trans hDr)
    exact ⟨e.1,e.2.1,e.2.2.1⟩
  have hThird (i : ℕ) (d : ℝ) (hd : 0 ≤ d) (hdD : d ≤ D) :=
    (hSmall _ ρ (σ₂+C*d) (hlo i) hρ hρb (add_nonneg hσ₂ (mul_nonneg hC hd))
      ((add_le_add (le_refl σ₂) (mul_le_mul_of_nonneg_left hdD hC)).trans hDr)).2.2.2
  exact ⟨K,E,movement,hInit,
    ⟨hPair.errors,hLim,hPair.moves,hPair.summable_moves,hD',hMove,hErr,
      (fun i => (hCst i).1),(fun i => (hCst i).2.1),(fun i => (hCst i).2.2.1),
      (fun i => (hCst i).2.2.2.1),(fun i => (hCst i).2.2.2.2.1 2),
      (fun i => (hCst i).2.2.2.2.2.1),hAct,hTest,hThird⟩,hPair⟩

#print axioms newton_mixed_padded_schedule
#print axioms choose_literal_mixed_mesh_budgets

end
end CoupledNewtonData
end BasinCrisis
