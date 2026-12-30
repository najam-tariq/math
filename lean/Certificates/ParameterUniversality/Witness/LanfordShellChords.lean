import Witness.LanfordSharedShellPrefix
import Witness.LanfordChordPrefix

namespace FeigenbaumTangency
open Set Function LanfordGrid
noncomputable section

/-- A two-point estimate with an error proportional to the chord length.
In particular it remains useful as the two arguments approach one another. -/
def ShellChords (I : Set ℝ) (start : ℕ) (v : WienerCoeffs) (E : ℝ) : Prop :=
  ∀ ⦃p : WienerCoeffs⦄ (g : LanfordCertifiedPhaseGraph p),
    p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) → lanfordWeightedNewton p=p →
    ∀ x∈I, ∀ y∈I, x<y →
      ‖g.orbit start y-g.orbit start x-(y-x) • v‖ ≤ E*(y-x)

theorem ShellChords.mono {I J : Set ℝ} {start : ℕ} {v : WienerCoeffs} {E F : ℝ}
    (h : ShellChords I start v E) (hsub : J⊆I) (hE : E≤F) :
    ShellChords J start v F := by
  intro p g hp hn x hx y hy hxy
  exact (h g hp hn x (hsub hx) y (hsub hy) hxy).trans
    (mul_le_mul_of_nonneg_right hE (sub_nonneg.mpr hxy.le))

/-- The center error is nonnegative, so the already checked affine
budget also pays for transport of all secants, with error e/T. -/
theorem LanfordShellSegment.chords {s T start length tube v e cap}
    (h : LanfordShellSegment s T start length tube v e cap)
    (hT : 0<T)
    (h0 : ShellChords (Icc (s-T) (s+T)) start (Point.weightedRow (v 0)) (e 0/T))
    (j : ℕ) (hj : j≤length) :
    ShellChords (Icc (s-T) (s+T)) (start+j) (Point.weightedRow (v j)) (e j/T) := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    obtain ⟨L,ε,η,hs⟩ := h.step j hj
    have he : 0≤ε := (norm_nonneg _).trans hs.center_error
    have hb : L*(e j/T)+η≤e (j+1)/T := by
      apply (le_div_iff₀ hT).2
      rw [add_mul,mul_assoc,div_mul_cancel₀ _ hT.ne']
      linarith only [hs.budget,he]
    intro p g hp hn x hx y hy hxy
    have hi (z : ℝ) (hz : z∈Icc (s-T) (s+T)) :
        g.orbit (start+j) z∈Metric.closedBall (tube j).center ((tube j).error/unit:ℝ) := by
      have hz' : |z-s|≤T := abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
      have hu := h.entry_at (j:=j) (by omega) g hp hn (z-s) hz'
      rw [show s+(z-s)=z by ring] at hu
      exact hs.in_ball hz' hu
    have hc := ih (by omega) g hp hn x hx y hy hxy
    have hd := sub_pos.mpr hxy
    have ha := lanford_return_chord_step hs.guard hs.derivative_bound hs.direction_error
      (hi x hx) (hi y hy) (t:=y-x) (E:=e j/T) (by rwa [abs_of_pos hd])
    rw [abs_of_pos hd] at ha
    have hstep (z : ℝ) : g.orbit (start+(j+1)) z=lanfordWeightedReturn (g.orbit (start+j) z) := by
      unfold LanfordCertifiedPhaseGraph.orbit
      rw [←Nat.add_assoc,iterate_succ_apply']
    rw [hstep,hstep]
    exact ha.trans (mul_le_mul_of_nonneg_right hb hd.le)

#print axioms ShellChords.mono
#print axioms LanfordShellSegment.chords
end
end FeigenbaumTangency
