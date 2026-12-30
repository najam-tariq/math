import Witness.FlipVariationReadout

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function LanfordGrid LanfordInterval
open scoped Topology
noncomputable section

theorem coefficient_slope_of_chords {I : Set ℝ} {j : ℕ} {v : WienerCoeffs} {E : ℝ}
    (h : ShellChords I j v E) {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) (hn : lanfordWeightedNewton p=p)
    {s t : ℝ} (hs : s∈I) (ht : t∈I) (hne : t≠s) :
    ‖slope (g.orbit j) s t-v‖≤E := by
  have aux (x y : ℝ) (hx : x∈I) (hy : y∈I) (hlt : x<y) :
      ‖slope (g.orbit j) x y-v‖≤E := by
    have hd := sub_pos.mpr hlt
    apply le_of_mul_le_mul_left _ hd
    rw [mul_comm (y-x) E]
    conv_lhs => rw [←abs_of_pos hd,←Real.norm_eq_abs,←norm_smul,smul_sub,sub_smul_slope]
    exact h g hp hn x hx y hy hlt
  rcases hne.lt_or_gt with hlt|hlt
  · rw [slope_comm]; exact aux t s ht hs hlt
  exact aux s t hs ht hlt

/-- The actual reference coefficient chord, even through points shared
by cells, lies in a strictly positive half-space for the linearized
flip expression at the base parameter. No parameter derivative of the
limiting graph is assumed. -/
theorem reference_contact_chords {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p) {s : ℝ} (_hs : s∈Icc (14/100:ℝ) (16/100)) :
    ∀ᶠ t in 𝓝[Icc (14/100:ℝ) (16/100)] s, t≠s →
      ∀ x∈Icc (commonLeft:ℝ) (commonRight:ℝ),
        (1:ℝ)/10<contactForm (g.orbit 32 s) (slope (g.orbit 32) s t) x := by
  filter_upwards [common_chord_cell g hp hn s] with t ht hne x hx
  obtain ⟨i,hS,hT,hamp,herr⟩ := ht
  let d := cell i
  let X := box commonLeft commonRight
  have hdir := coefficient_slope_of_chords (flip_cell_chords i) g hp hn hS hT hne
  obtain ⟨hX,hY,hl⟩ := checked_contact_boxes i
  have hform := contactBox_real d s (ampBox d) X x (g.orbit 32 s) (slope (g.orbit 32) s t)
    hamp (box_real hx.1 hx.2) hX hY herr hdir
  have hgrid : (0:ℝ)<lanfordIntervalScale := by exact_mod_cast lanfordIntervalScale_pos
  have hlow : (lanfordIntervalScale:ℝ)<10*((contactBox d (ampBox d) X).1:ℝ) := by
    exact_mod_cast hl
  apply lt_of_mul_lt_mul_left _ hgrid.le
  linarith only [hlow,hform.1]

#print axioms coefficient_slope_of_chords
#print axioms reference_contact_chords
end
end FeigenbaumTangency.LanfordFlipBox
