import NT.Analysis.CrackSupport.TwistDatumLift
import NT.Analysis.CrackSupport.RefitCostContinuity

open Set Filter Finset MeasureTheory
open scoped BigOperators Topology Interval

namespace MumfordShah
noncomputable section

/-- Refit energy, extended by zero to a degenerate interval, for a datum
with continuous value and continuous derivative. -/
def refitIntervalCost (μ : ℝ) (G : Piece) (p : ℝ × ℝ) : ℝ :=
  if p.1<p.2 then bulk μ p.1 p.2 G.f (neumannRefit μ p.1 p.2 G.f G.continuous) else 0

private def Piece.trial (G : Piece) (a b : ℝ) : SegmentFit a b where
  f := G.f
  d := G.d
  cont := G.continuous.continuousOn
  derivative := fun x _ => G.derivative x
  d_int := G.continuous_d.intervalIntegrable _ _
  sq_int := (G.continuous_d.pow 2).intervalIntegrable _ _

/-- A derivative bound of two controls the cost even when the fitted
coefficients are singular at colliding endpoints. -/
theorem refitIntervalCost_bounds {μ : ℝ} (hμ : 0<μ) {G : Piece}
    (hG : ∀ x, 0 ≤ G.d x ∧ G.d x ≤ 2) (p : ℝ × ℝ) :
    0 ≤ refitIntervalCost μ G p ∧ refitIntervalCost μ G p ≤ 4*max (p.2-p.1) 0 := by
  rcases p with ⟨a,b⟩
  by_cases hab : a<b
  · have hTrial : (G.trial a b).bulk μ G.f ≤ 4*(b-a) := by
      have h := intervalIntegral.integral_mono_on (μ := volume) hab.le ((G.continuous_d.pow 2).intervalIntegrable a b)
        (continuous_const.intervalIntegrable a b) (fun x _ => by
          change (G.d x)^2 ≤ (4:ℝ)
          calc
            _ ≤ (2:ℝ)^2 := pow_le_pow_left₀ (hG x).1 (hG x).2 2
            _ = _ := by norm_num)
      simpa [Piece.trial,SegmentFit.bulk,intervalIntegral.integral_const,smul_eq_mul,mul_comm] using h
    have hMin := neumannRefit_minimizes_weak hμ hab G.continuous (G.trial a b)
    simp only [refitIntervalCost,if_pos hab,max_eq_left (sub_nonneg.mpr hab.le)]
    refine ⟨?_,hMin.trans hTrial⟩
    apply intervalIntegral.integral_nonneg_of_forall hab.le
    intro t
    positivity
  · have ha : ¬(a,b).1 < (a,b).2 := hab
    simp [refitIntervalCost,ha]

/-- The actual optimized interval cost is continuous, including at a
collision. This applies to the once-lifted strip datum as well as to the
unshifted datum. -/
theorem refitIntervalCost_continuous {μ : ℝ} (hμ : 0<μ) {G : Piece}
    (hG : ∀ x, 0 ≤ G.d x ∧ G.d x ≤ 2) : Continuous (refitIntervalCost μ G) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a,b⟩
  rcases lt_trichotomy a b with hab|heq|hba
  · have hp : (a,b) ∈ refitOrdered := hab
    have hc := ((neumann_bulk_continuousOn hμ G.continuous) (a,b) hp).continuousAt (refitOrdered_open.mem_nhds hp)
    apply hc.congr_of_eventuallyEq
    have hn : ∀ᶠ p in 𝓝 (a,b), p ∈ refitOrdered := refitOrdered_open.mem_nhds hp
    filter_upwards [hn] with p hp'
    exact if_pos hp'
  · subst b
    have hZ : refitIntervalCost μ G (a,a) = 0 := if_neg (lt_irrefl _)
    have h : Continuous (fun p : ℝ × ℝ => (4:ℝ)*max (p.2-p.1) 0) :=
      continuous_const.mul ((continuous_snd.sub continuous_fst).max continuous_const)
    have hlim : Tendsto (fun p : ℝ × ℝ => (4:ℝ)*max (p.2-p.1) 0) (𝓝 (a,a)) (𝓝 0) := by
      simpa using (h.continuousAt (x := (a,a))).tendsto
    rw [ContinuousAt,hZ]
    exact squeeze_zero (fun p => (refitIntervalCost_bounds hμ hG p).1)
      (fun p => (refitIntervalCost_bounds hμ hG p).2) hlim
  · have hn : ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b), p.2 < p.1 := (isOpen_lt continuous_snd continuous_fst).mem_nhds hba
    have hc : ContinuousAt (fun _ : ℝ × ℝ => (0:ℝ)) (a,b) := continuousAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [hn] with p hp'
    exact if_neg (not_lt_of_ge hp'.le)

/-- The lifted test-strip datum as the same globally differentiable input
used by the interval refit. -/
def liftedTrial (j : ℕ) : Piece where
  f := liftedBaseDatum j
  d := liftedSlope j
  derivative := liftedBaseDatum_derivative j
  continuous_d := liftedSlope_continuous j

/-- A fixed nonempty number `n+1` of ordered cut slots, including colliding
slots and both endpoints. -/
def orderedStripLists (j n : ℕ) : Set (Fin (n+1) → ℝ) :=
  (univ.pi (fun _ => Icc (testLeft j) (testRight j))) ∩ {c | Monotone c}

theorem orderedStripLists_compact (j n : ℕ) : IsCompact (orderedStripLists j n) := by
  have hc : IsCompact (univ.pi (fun _ : Fin (n+1) => Icc (testLeft j) (testRight j))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hm : IsClosed {c : Fin (n+1) → ℝ | Monotone c} := by
    have he : {c : Fin (n+1) → ℝ | Monotone c} =
        ⋂ i : Fin (n+1), ⋂ k : Fin (n+1), ⋂ (_ : i ≤ k), {c : Fin (n+1) → ℝ | c i ≤ c k} := by
      ext c
      simp only [mem_setOf_eq,mem_iInter,Monotone]
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply i) (continuous_apply k)
  exact hc.inter_right hm

/-- The original price per slot plus the optimized interval costs. The
last interval ends at the shifted first slot, so it uses the actual
one-seam lift rather than separate artificial endpoint costs. -/
def orderedStripCost (μ : ℝ) (j n : ℕ) (c : Fin (n+1) → ℝ) : ℝ :=
  (∑ i : Fin n, refitIntervalCost μ (liftedTrial j) (c i.castSucc,c i.succ)) +
    refitIntervalCost μ (liftedTrial j) (c (Fin.last n),c 0 + testPeriod j) +
      (2/μ)*(n+1)

theorem orderedStripCost_continuous {μ : ℝ} (hμ : 0<μ) (j n : ℕ) : Continuous (orderedStripCost μ j n) := by
  have hC := refitIntervalCost_continuous (G := liftedTrial j) hμ
    (fun x => ⟨(liftedSlope_bounds j x).1.le,(liftedSlope_bounds j x).2.le⟩)
  have hA (i : Fin n) : Continuous (fun c : Fin (n+1) → ℝ =>
      refitIntervalCost μ (liftedTrial j) (c i.castSucc,c i.succ)) :=
    hC.comp ((continuous_apply _).prodMk (continuous_apply _))
  have hW : Continuous (fun c : Fin (n+1) → ℝ =>
      refitIntervalCost μ (liftedTrial j) (c (Fin.last n),c 0+testPeriod j)) :=
    hC.comp ((continuous_apply _).prodMk ((continuous_apply _).add continuous_const))
  exact ((continuous_finset_sum _ fun i _ => hA i).add hW).add continuous_const

/-- On every fixed positive number of slots, the genuine wrapped
optimized strip cost attains a minimum on the compact ordered space. This
allows collisions; deleting duplicate slots is a separate comparison. -/
theorem orderedStripCost_attains_of_count {μ : ℝ} (hμ : 0<μ) (j n : ℕ) :
    ∃ c ∈ orderedStripLists j n, IsMinOn (orderedStripCost μ j n) (orderedStripLists j n) c := by
  have hne : (orderedStripLists j n).Nonempty := by
    refine ⟨fun _ => testLeft j, ?_⟩
    exact ⟨mem_pi.mpr (fun i _ => ⟨le_rfl,(test_left_lt_right j).le⟩),fun _ _ _ => le_rfl⟩
  exact (orderedStripLists_compact j n).exists_isMinOn hne (orderedStripCost_continuous hμ j n).continuousOn

/-- The no-cut candidate, with the actual additive twist of the datum. -/
def uncutStripCost (μ : ℝ) (j : ℕ) : ℝ :=
  bulk μ (testLeft j) (testRight j) baseDatum
    (twistedRefit μ (testLeft j) (testRight j) (testTwist j) baseDatum baseDatum_continuous_refit)

theorem uncutStripCost_le {μ : ℝ} (hμ : 0<μ) (j : ℕ) : uncutStripCost μ j ≤ 4*testPeriod j :=
  (baseDatum_twisted_bounds hμ (test_left_lt_right j)).2.2

/-- A no-cut trial or an ordered list of paid slots. The closed list
model intentionally retains repeated slots for compactness. -/
def StripTrialChoice (j : ℕ) := Option (Σ n : ℕ, {c : Fin (n+1) → ℝ // c ∈ orderedStripLists j n})

def stripTrialCost (μ : ℝ) (j : ℕ) : StripTrialChoice j → ℝ
  | none => uncutStripCost μ j
  | some v => orderedStripCost μ j v.1 v.2.1

theorem orderedStrip_penalty_le (μ : ℝ) (j n : ℕ) (c : Fin (n+1) → ℝ) :
    (2/μ)*(n+1) ≤ orderedStripCost μ j n c := by
  unfold orderedStripCost
  have hd (p : ℝ × ℝ) : 0 ≤ refitIntervalCost μ (liftedTrial j) p := by
    unfold refitIntervalCost
    split
    · apply intervalIntegral.integral_nonneg_of_forall (by assumption : p.1 < p.2).le
      intro t
      positivity
    · exact le_rfl
  exact le_add_of_nonneg_left (add_nonneg (Finset.sum_nonneg fun i _ => hd _) (hd _))

/-- The genuine refitted objective attains its infimum over all admissible
ordered slot counts, including zero. A positive crack price and the uncut
trial reduce this to finitely many fixed-count minima. It does not yet
remove repeated or seam-duplicate slots from the realizing list. -/
theorem stripTrialCost_attains {μ : ℝ} (hμ : 0<μ) (j : ℕ) :
    ∃ p : StripTrialChoice j, ∀ q : StripTrialChoice j, stripTrialCost μ j p ≤ stripTrialCost μ j q := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (μ*(4*testPeriod j)/2)
  let c (n : ℕ) := Classical.choose (orderedStripCost_attains_of_count hμ j n)
  have hc (n : ℕ) : c n ∈ orderedStripLists j n ∧
      IsMinOn (orderedStripCost μ j n) (orderedStripLists j n) (c n) :=
    Classical.choose_spec (orderedStripCost_attains_of_count hμ j n)
  let p (i : Fin (N+2)) : StripTrialChoice j :=
    if i.val=0 then none else some ⟨i.val-1,⟨c (i.val-1),(hc _).1⟩⟩
  have hzero : p 0 = none := by simp [p]
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image (univ : Finset (Fin (N+2)))
    (fun i => stripTrialCost μ j (p i)) Finset.univ_nonempty
  have hU : stripTrialCost μ j (p i) ≤ uncutStripCost μ j := by
    have he := hi 0 (Finset.mem_univ _)
    rw [hzero] at he
    exact he
  refine ⟨p i,?_⟩
  rintro (_|⟨n,⟨q,hq⟩⟩)
  · exact hU
  · by_cases hn : n≤N
    · let t : Fin (N+2) := ⟨n+1,by omega⟩
      have ht : p t = some ⟨n,⟨c n,(hc n).1⟩⟩ := by (simp [p,t]; rfl)
      have hh := hi t (Finset.mem_univ _)
      rw [ht] at hh
      exact hh.trans ((hc n).2 hq)
    · have hn' : (N:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show N ≤ n+1 by omega)
      have hnm := ((div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mp hN).le.trans
        (mul_le_mul_of_nonneg_right hn' (by norm_num : (0:ℝ)≤2))
      have hbound : 4*testPeriod j ≤ (2/μ)*((n:ℝ)+1) := by
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ hμ).mpr (by simpa only [mul_comm] using hnm)
      exact hU.trans ((uncutStripCost_le hμ j).trans (hbound.trans (orderedStrip_penalty_le μ j n q)))

#print axioms refitIntervalCost_continuous
#print axioms orderedStripCost_attains_of_count
#print axioms stripTrialCost_attains

end
end MumfordShah
