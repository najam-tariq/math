import NT.DynamicalSystems.BasinCrisis.RescaledLiftOrbit

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology BoundedContinuousFunction BasinCrisis

noncomputable section

def InOrbitBox {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : ℕ→Seminorm ℝ E) (r : ℝ) (x : ℕ→E) : Prop := ∀ j : ℕ, g j (x j) ≤ r

set_option maxHeartbeats 1200000 in
/-- A uniform contraction on a moving norm box has a fixed point.
The proof uses pointwise completeness and retains a uniform error
estimate; it does not require equivalence of the sequence sup norm
with the original physical max norm. -/
theorem varying_box_fixed_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : ℕ→Seminorm ℝ E) (hLow : ∀ j v, ‖v‖ ≤ g j v)
    (hCont : ∀ j, Continuous (g j : E→ℝ))
    {r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (hq' : q < 1)
    (T : (ℕ→E)→(ℕ→E))
    (hT : MapsTo T (InOrbitBox g r) (InOrbitBox g r))
    (hContract : ∀ x y : ℕ→E, InOrbitBox g r x → InOrbitBox g r y →
      ∀ d : ℝ, (∀ j, g j (x j-y j) ≤ d) → ∀ j, g j (T x j-T y j) ≤ q*d) :
    ∃! x : ℕ→E, InOrbitBox g r x ∧ T x=x := by
  let u (n : ℕ) : ℕ→E := (T^[n]) 0
  have hBox (n : ℕ) : InOrbitBox g r (u n) := (hT.iterate n) (by intro j; simpa using hr)
  have hTwo (x y : ℕ→E) (hx : InOrbitBox g r x) (hy : InOrbitBox g r y) (j : ℕ) :
      g j (x j-y j) ≤ 2*r := by
    have hh := map_add_le_add (g j) (x j) (-y j)
    rw [←sub_eq_add_neg,map_neg_eq_map] at hh
    linarith only [hh,hx j,hy j]
  let b (n : ℕ) := 2*r*q^n
  have hb (n : ℕ) : 0 ≤ b n := by dsimp [b]; positivity
  have hb₀ : Tendsto b atTop (𝓝 0) := by
    simpa [b] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul (2*r))
  have hTail (m n : ℕ) (j : ℕ) : g j (u (n+m) j-u n j) ≤ b n := by
    induction n generalizing j with
    | zero => simpa only [b,zero_add,pow_zero,mul_one] using hTwo (u m) (u 0) (hBox m) (hBox 0) j
    | succ n ih =>
      have h := hContract _ _ (hBox (n+m)) (hBox n) _ ih j
      rw [show n+1+m=(n+m)+1 by omega]
      have he (k : ℕ) : u (k+1)=T (u k) := iterate_succ_apply' T k 0
      rw [he,he]
      simpa only [b,pow_succ',←mul_assoc,mul_comm q (2*r)] using h
  have hDist (n m N : ℕ) (hn : N ≤ n) (hm : N ≤ m) (j : ℕ) :
      dist (u n j) (u m j) ≤ b N := by
    wlog h : m ≤ n generalizing n m
    · rw [dist_comm]
      exact this m n hm hn (le_of_not_ge h)
    have hA : n=m+(n-m) := by omega
    rw [dist_eq_norm]
    refine (hLow j _).trans ?_
    have hh := hTail (n-m) m j
    rw [←hA] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hq'.le hm) (by positivity))
  have hc (j : ℕ) : CauchySeq (fun n => u n j) :=
    cauchySeq_iff_le_tendsto_0.mpr ⟨b,hb,(fun n m N hn hm => hDist n m N hn hm j),hb₀⟩
  choose x hx using fun j => cauchySeq_tendsto_of_complete (hc j)
  have hxB : InOrbitBox g r x := fun j =>
    le_of_tendsto ((hCont j).continuousAt.tendsto.comp (hx j))
      (Eventually.of_forall fun n => hBox n j)
  have hxTail (n j : ℕ) : g j (x j-u n j) ≤ b n := by
    have ht : Tendsto (fun m : ℕ => u (n+m) j) atTop (𝓝 (x j)) :=
      (hx j).comp (tendsto_atTop_mono (fun m => Nat.le_add_left m n) tendsto_id)
    exact le_of_tendsto ((hCont j).continuousAt.tendsto.comp (ht.sub_const (u n j)))
      (Eventually.of_forall fun m => hTail m n j)
  have hxFix : T x=x := by
    funext j
    have h0 (n : ℕ) : ‖T x j-u (n+1) j‖ ≤ q*b n := by
      have he : u (n+1)=T (u n) := iterate_succ_apply' T n 0
      rw [he]
      exact (hLow j _).trans (hContract _ _ hxB (hBox n) _ (hxTail n) j)
    have hu : Tendsto (fun n : ℕ => u (n+1) j) atTop (𝓝 (x j)) :=
      (hx j).comp (tendsto_add_atTop_nat 1)
    have hh : Tendsto (fun n : ℕ => ‖T x j-u (n+1) j‖) atTop (𝓝 ‖T x j-x j‖) :=
      (tendsto_const_nhds.sub hu).norm
    have hn := le_of_tendsto_of_tendsto' hh (by simpa only [mul_zero] using hb₀.const_mul q) h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
  refine ⟨x,⟨hxB,hxFix⟩,fun y hy => ?_⟩
  have h0 (n : ℕ) (j : ℕ) : g j (y j-x j) ≤ b n := by
    induction n generalizing j with
    | zero => simpa only [b,pow_zero,mul_one] using hTwo y x hy.1 hxB j
    | succ n ih =>
      have hh := hContract y x hy.1 hxB _ ih j
      rw [hy.2,hxFix] at hh
      simpa only [b,pow_succ',←mul_assoc,mul_comm q (2*r)] using hh
  funext j
  have hh : ‖y j-x j‖ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hb₀
    (fun n => (hLow j _).trans (h0 n j))
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

#print axioms varying_box_fixed_point

end
end BasinCrisis
