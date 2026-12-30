/- Frozen reference for family 047. Keep separate from the candidate import graph. -/
import Witness.LanfordSeededNeutralGaps
import Mathlib.Analysis.Calculus.Taylor

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology

/-- Quadratic order of the maximum, with an arbitrary positive leading coefficient. -/
def QuadraticMaximum (f : ℝ→ℝ) (c : ℝ) : Prop :=
  ∃ A>0, Tendsto (fun x => (f c-f x)/(x-c)^2) (𝓝[≠] c) (𝓝 A)

theorem quadratic_maximum {f : ℝ→ℝ} {c d : ℝ} (h : AppendixAShape f c d)
    (hq : deriv (deriv f) c<0) : QuadraticMaximum f c := by
  have hm : IsLocalMax f c := by
    filter_upwards [Icc_mem_nhds h.peak_interior.1 h.peak_interior.2] with x hx
    by_cases e : x=c
    · exact e.symm ▸ le_rfl
    exact (h.strict_peak x hx e).le.trans_eq h.peak_value.symm
  have h2 : ContDiff ℝ 2 f := h.smooth.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have hT := Real.taylor_tendsto (n:=2) convex_univ (mem_univ c) h2.contDiffOn
  rw [nhdsWithin_univ] at hT
  have he (x : ℝ) : taylorWithinEval f 2 univ c x =
      f c+(x-c)^2*deriv (deriv f) c/2 := by
    rw [show (2:ℕ)=1+1 by decide,taylorWithinEval_succ,taylorWithinEval_succ]
    simp only [taylor_within_zero_eval,iteratedDerivWithin_univ,iteratedDeriv_succ,
      iteratedDeriv_zero,hm.deriv_eq_zero,smul_eq_mul]
    norm_num
    ring
  refine ⟨-deriv (deriv f) c/2,by linarith only [hq],?_⟩
  have ht := (hT.mono_left (nhdsWithin_le_nhds (s:={c}ᶜ))).neg.add_const (-deriv (deriv f) c/2)
  rw [neg_zero,zero_add] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hne : x-c≠0 := sub_ne_zero.mpr hx
  simp only [he]
  field_simp
  ring

/-- A stable seed and its successive genuine doublings. Each mark at a
center is the critical point, with exact least period. Before a flip the
old orbit attracts; after it the doubled orbit attracts and the old one
repels. JoinedCycles includes coalescence of both exchanged points. -/
def DescendantCenters (f : ℝ→ℝ) (c : ℝ) (r : ℕ) (B : ℕ→ℝ) : Prop :=
  0<r ∧ StrictMono B ∧ ∀ n,
    let k := r*2^n
    B n∈Ioo (0:ℝ) 1 ∧ minimalPeriod (fun x => B n*f x) c=k ∧
    HasDerivAt ((fun x => B n*f x)^[k]) 0 c ∧
    (∃ η>0, ∀ x∈Metric.ball c η,
      Tendsto (fun j => (((fun y => B n*f y)^[k])^[j]) x) atTop (𝓝 c)) ∧
    firstNewAfter (fun p x => p*f x) c (r*2^(n+1)) (B n) (B (n+1)) ∧
    ∃ a X Y, JoinedCycles f k c (B n) (B (n+1)) a X Y ∧
      (∀ q∈Ico (B n) a, |cycleSlope f k (q,X q)|<1) ∧
      (∀ q∈Ioo a (B (n+1)), cycleSlope f k (q,X q)< -1) ∧
      ∃ m<0, HasDerivAt (fun q => cycleSlope f k (q,X q)) m a

/-- The printed rate prediction on quadratic maxima (p. 30), restricted
to the Appendix A class and consecutive first-new centers (Appendix B). -/
def PrintedRatioLaw (δ : ℝ) : Prop :=
  ∀ (f : ℝ→ℝ) (c d : ℝ) (r : ℕ) (B : ℕ→ℝ),
    AppendixAShape f c d → QuadraticMaximum f c → DescendantCenters f c r B →
      Tendsto (gapRatio B) atTop (𝓝 δ)

theorem descendant_counterexample :
    ∃ (f : ℝ→ℝ) (c d : ℝ) (r : ℕ) (B : ℕ→ℝ) (lam : ℝ),
      AppendixAShape f c d ∧ QuadraticMaximum f c ∧ DescendantCenters f c r B ∧
      (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      Tendsto (gapRatio B) atTop (𝓝 (Real.sqrt lam)) := by
  obtain ⟨lam,hlo,hhi,_,h⟩ := exists_seeded_physical_neutral_gaps
  obtain ⟨_,_,p,hp,f,c,d,hf,hq,r,B,hr,hB,_,hlim,hd⟩ := h.exists
  refine ⟨f,c,d,r,B,lam,hf,quadratic_maximum hf hq,⟨hr,hB,?_⟩,hlo,hhi,hlim⟩
  intro n k
  obtain ⟨hb,hper,hfirst,_,u,_,_,_,_,_,_,a,X,Y,J,e,_,_,hafter,hder,hneg,hbefore,_⟩ := hd n
  subst a
  have hper' : IsPeriodicPt (fun x => B n*f x) k c := by
    unfold k
    rw [←hper]
    exact isPeriodicPt_minimalPeriod _ _
  obtain ⟨hzero,hstable⟩ := hf.superstable_center (show 0<k by unfold k; positivity) hper'
  exact ⟨⟨hb.1,hb.2.trans hp.2⟩,hper,hzero,hstable,hfirst,u,X,Y,J,hbefore,
    fun q hq => (hafter q hq).2,_,hneg,hder⟩

/-- The decimal printed on p. 30 starts with 4.669. Refute the
entire range δ ≥ 3, without defining a real by truncated digits. -/
theorem printed_ratio_false (δ : ℝ) (hδ : 3≤δ) : ¬PrintedRatioLaw δ := by
  obtain ⟨f,c,d,r,B,lam,hf,hc,hB,hlo,hhi,hlim⟩ := descendant_counterexample
  intro h
  have he := tendsto_nhds_unique hlim (h f c d r B hf hc hB)
  have hsq := Real.sq_sqrt (show 0≤lam by linarith only [hlo])
  rw [he] at hsq
  nlinarith only [hδ,hsq,hhi]

#print axioms quadratic_maximum
#print axioms descendant_counterexample
#print axioms printed_ratio_false
end FeigenbaumTangency.LanfordFlipBox
