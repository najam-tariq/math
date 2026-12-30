import Witness.LanfordFlipFiniteReadout
import Witness.FlipNeutralRectangle
import Witness.LanfordFlipJointContinuity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Witness.LanfordSharedShellPrefix
import Witness.LanfordBulkPrefix050To055Cut10Cell053Complete
import Witness.LanfordBulkPrefix050To055Cut10Cell054Complete
import Witness.LanfordBulkPrefix050To055Cut10Cell055Complete
import Witness.LanfordBulkPrefix056To068Cut10Cell056Complete
import Witness.LanfordBulkPrefix056To068Cut10Cell057Complete
import Witness.LanfordBulkPrefix056To068Cut10Cell058Complete
import Witness.LanfordBulkPrefix056To068Cut10Cell059Complete
import Witness.LanfordBulkPrefix056To068Cut10Cell060Complete
import Witness.LanfordBulkPrefix056To068Cut10Cell061Complete

namespace FeigenbaumTangency.LanfordFlipBox

open LanfordGrid LanfordInterval Set
noncomputable section

private def lower : Fin 9 → ℚ := ![14000000/10^8, 14017742/10^8, 14226105/10^8, 14486558/10^8, 14812124/10^8, 15015602/10^8, 15269949/10^8, 15587882/10^8, 15786590/10^8]
private def upper : Fin 9 → ℚ := ![14017742/10^8, 14226105/10^8, 14486558/10^8, 14812124/10^8, 15015602/10^8, 15269949/10^8, 15587882/10^8, 15786590/10^8, 16000000/10^8]

private theorem clip_eq (i : Fin 9) :
    (max (14/100) (((cell i).lo:ℚ)/(bulkGrid:ℚ)))=lower i ∧
    (min (16/100) (((cell i).hi:ℚ)/(bulkGrid:ℚ)))=upper i := by
  fin_cases i <;> decide +kernel

private theorem lo_hi_cast (i : Fin 9) :
    ((lower i:ℚ):ℝ)≥(cell i).left ∧ ((upper i:ℚ):ℝ)≤(cell i).right := by
  have h := clip_eq i
  rw [←h.1,←h.2]
  constructor
  · have hh : ((((cell i).lo:ℚ)/(bulkGrid:ℚ)):ℝ) ≤
        ((max (14/100) (((cell i).lo:ℚ)/(bulkGrid:ℚ)):ℚ):ℝ) := by
      exact_mod_cast le_max_right (14/100:ℚ) (((cell i).lo:ℚ)/(bulkGrid:ℚ))
    simpa only [BulkCell.left,Rat.cast_div,Rat.cast_intCast] using hh
  · have hh : ((min (16/100) (((cell i).hi:ℚ)/(bulkGrid:ℚ)):ℚ):ℝ) ≤
        ((((cell i).hi:ℚ)/(bulkGrid:ℚ)):ℝ) := by
      exact_mod_cast min_le_right (16/100:ℚ) (((cell i).hi:ℚ)/(bulkGrid:ℚ))
    simpa only [BulkCell.right,Rat.cast_div,Rat.cast_intCast] using hh

private theorem covers (t : ℝ) (ht : t∈Icc (14/100:ℝ) (16/100)) :
    ∃ i : Fin 9, t∈Icc (lower i:ℝ) (upper i:ℝ) := by
  by_cases h0 : t≤(14017742:ℝ)/10^8
  · refine ⟨0,?_,?_⟩
    · change (((14000000:ℚ)/10^8:ℚ):ℝ)≤t
      push_cast
      linarith only [ht.1]
    · change t≤(((14017742:ℚ)/10^8:ℚ):ℝ)
      push_cast
      linarith only [h0]
  ·
    by_cases h1 : t≤(14226105:ℝ)/10^8
    · refine ⟨1,?_,?_⟩
      · change (((14017742:ℚ)/10^8:ℚ):ℝ)≤t
        push_cast
        linarith only [(le_of_not_ge h0)]
      · change t≤(((14226105:ℚ)/10^8:ℚ):ℝ)
        push_cast
        linarith only [h1]
    ·
      by_cases h2 : t≤(14486558:ℝ)/10^8
      · refine ⟨2,?_,?_⟩
        · change (((14226105:ℚ)/10^8:ℚ):ℝ)≤t
          push_cast
          linarith only [(le_of_not_ge h1)]
        · change t≤(((14486558:ℚ)/10^8:ℚ):ℝ)
          push_cast
          linarith only [h2]
      ·
        by_cases h3 : t≤(14812124:ℝ)/10^8
        · refine ⟨3,?_,?_⟩
          · change (((14486558:ℚ)/10^8:ℚ):ℝ)≤t
            push_cast
            linarith only [(le_of_not_ge h2)]
          · change t≤(((14812124:ℚ)/10^8:ℚ):ℝ)
            push_cast
            linarith only [h3]
        ·
          by_cases h4 : t≤(15015602:ℝ)/10^8
          · refine ⟨4,?_,?_⟩
            · change (((14812124:ℚ)/10^8:ℚ):ℝ)≤t
              push_cast
              linarith only [(le_of_not_ge h3)]
            · change t≤(((15015602:ℚ)/10^8:ℚ):ℝ)
              push_cast
              linarith only [h4]
          ·
            by_cases h5 : t≤(15269949:ℝ)/10^8
            · refine ⟨5,?_,?_⟩
              · change (((15015602:ℚ)/10^8:ℚ):ℝ)≤t
                push_cast
                linarith only [(le_of_not_ge h4)]
              · change t≤(((15269949:ℚ)/10^8:ℚ):ℝ)
                push_cast
                linarith only [h5]
            ·
              by_cases h6 : t≤(15587882:ℝ)/10^8
              · refine ⟨6,?_,?_⟩
                · change (((15269949:ℚ)/10^8:ℚ):ℝ)≤t
                  push_cast
                  linarith only [(le_of_not_ge h5)]
                · change t≤(((15587882:ℚ)/10^8:ℚ):ℝ)
                  push_cast
                  linarith only [h6]
              ·
                by_cases h7 : t≤(15786590:ℝ)/10^8
                · refine ⟨7,?_,?_⟩
                  · change (((15587882:ℚ)/10^8:ℚ):ℝ)≤t
                    push_cast
                    linarith only [(le_of_not_ge h6)]
                  · change t≤(((15786590:ℚ)/10^8:ℚ):ℝ)
                    push_cast
                    linarith only [h7]
                ·
                  refine ⟨8,?_,?_⟩
                  · change (((15786590:ℚ)/10^8:ℚ):ℝ)≤t
                    push_cast
                    linarith only [(le_of_not_ge h7)]
                  · change t≤(((16000000:ℚ)/10^8:ℚ):ℝ)
                    push_cast
                    linarith only [ht.2]

/-- The input coefficients for the finite readout are the actual
return-32 enclosure furnished by the checked affine segment. -/
theorem terminal_entry (i : Fin 9) :
    let d := cell i
    LanfordShellEntry d.mid d.width 32 (d.tube 16).center (Point.weightedRow (d.v 16)) (d.realError 16) := by
  fin_cases i
  · exact (BulkPrefix050To055Cut10Cell053.segment.entry_at (j:=6) (by decide))
  · exact (BulkPrefix050To055Cut10Cell054.segment.entry_at (j:=6) (by decide))
  · exact (BulkPrefix050To055Cut10Cell055.segment.entry_at (j:=6) (by decide))
  · exact (BulkPrefix056To068Cut10Cell056.segment.entry_at (j:=6) (by decide))
  · exact (BulkPrefix056To068Cut10Cell057.segment.entry_at (j:=6) (by decide))
  · exact (BulkPrefix056To068Cut10Cell058.segment.entry_at (j:=6) (by decide))
  · exact (BulkPrefix056To068Cut10Cell059.segment.entry_at (j:=6) (by decide))
  · exact (BulkPrefix056To068Cut10Cell060.segment.entry_at (j:=6) (by decide))
  · exact (BulkPrefix056To068Cut10Cell061.segment.entry_at (j:=6) (by decide))

private theorem terminal_error (i : Fin 9) {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p) (t : ℝ) (ht : t∈Icc (lower i:ℝ) (upper i:ℝ)) :
    let d := cell i
    ‖g.orbit 32 t - ((d.tube 16).center+(t-d.mid) • Point.weightedRow (d.v 16))‖≤(returnError d:ℝ) := by
  let d := cell i
  have hl : d.mid-d.width≤t := by
    rw [BulkCell.mid_sub_width]
    exact (lo_hi_cast i).1.trans ht.1
  have hr : t≤d.mid+d.width := by
    rw [BulkCell.mid_add_width]
    exact ht.2.trans (lo_hi_cast i).2
  have hx : |t-d.mid|≤d.width := abs_le.mpr ⟨by linarith only [hl],by linarith only [hr]⟩
  have hB := terminal_entry i g hp hn (t-d.mid) hx
  rw [show d.mid+(t-d.mid)=t by ring] at hB
  simpa [returnError,BulkCell.realError] using hB

private theorem amplitude_box (i : Fin 9) {t : ℝ} (ht : t∈Icc (lower i:ℝ) (upper i:ℝ)) :
    (ampBox (cell i)).InReal t := by
  unfold ampBox
  rw [(clip_eq i).1,(clip_eq i).2]
  exact box_real ht.1 ht.2

open Filter in
open scoped Topology in
/-- For every base point, sufficiently close arguments are each in a
cell containing the base point. At a shared endpoint either cell may
be used; no single derivative at the seam is assumed. -/
theorem common_chord_cell {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p) (s : ℝ) :
    ∀ᶠ t in 𝓝[Icc (14/100:ℝ) (16/100)] s, ∃ i : Fin 9,
      let d := cell i
      s∈Icc d.left d.right ∧ t∈Icc d.left d.right ∧ (ampBox d).InReal s ∧
      ‖g.orbit 32 s-((d.tube 16).center+(s-d.mid) • Point.weightedRow (d.v 16))‖≤(returnError d:ℝ) := by
  let J := fun i => Icc (lower i:ℝ) (upper i:ℝ)
  have near (i : Fin 9) : ∀ᶠ t in 𝓝 s, t∈J i → s∈J i := by
    by_cases h : s∈J i
    · exact Eventually.of_forall (fun _ _ => h)
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with t ht he
    exact (ht he).elim
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.2 near),self_mem_nhdsWithin]
    with t ht hti
  obtain ⟨i,hi⟩ := covers t hti
  have hs := ht i hi
  have sub : J i ⊆ Icc (cell i).left (cell i).right :=
    Icc_subset_Icc (lo_hi_cast i).1 (lo_hi_cast i).2
  exact ⟨i,sub hs,sub hi,amplitude_box i hs,terminal_error i g hp hn s hs⟩

#print axioms common_chord_cell

private def safe (i : Fin 9) (S X : LanfordInterval) : Prop :=
  mag X < 1 ∧ mag (jetBox (nominalCoefficients (cell i) S) (returnError (cell i)) X).1 < 1

private instance (i : Fin 9) (S X : LanfordInterval) : Decidable (safe i S X) := by unfold safe; infer_instance

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem safe_bulk (i : Fin 9) :
    safe i (ampBox (cell i)) (embed commonLeft) ∧
    safe i (ampBox (cell i)) (embed commonRight) ∧
    safe i (ampBox (cell i)) (box commonLeft commonRight) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 6000000 in
private theorem safe_left :
    safe 0 (embed leftEnd) (embed leftRootLower) ∧
    safe 0 (embed leftEnd) (embed leftRootUpper) ∧
    safe 0 (embed leftEnd) (box leftRootLower leftRootUpper) := by decide +kernel

set_option maxHeartbeats 6000000 in
private theorem safe_right :
    safe 8 (embed rightEnd) (embed rightRootLower) ∧
    safe 8 (embed rightEnd) (embed rightRootUpper) ∧
    safe 8 (embed rightEnd) (box rightRootLower rightRootUpper) := by decide +kernel

private theorem pos_of_lower {I : LanfordInterval} {x : ℝ} (h : I.InReal x) (hi : 0<I.1) : 0<x := by
  have hs : 0<(lanfordIntervalScale:ℝ) := by exact_mod_cast lanfordIntervalScale_pos
  have hh : 0<(I.1:ℝ) := by exact_mod_cast hi
  exact (mul_pos_iff_of_pos_left hs).mp (hh.trans_le h.1)

private theorem neg_of_upper {I : LanfordInterval} {x : ℝ} (h : I.InReal x) (hi : I.2<0) : x<0 := by
  have hs : 0<(lanfordIntervalScale:ℝ) := by exact_mod_cast lanfordIntervalScale_pos
  have hh : (I.2:ℝ)<0 := by exact_mod_cast hi
  by_contra! hx
  exact (mul_nonneg hs.le hx).not_gt (h.2.trans_lt hh)

private theorem lt_of_scaled_upper {I : LanfordInterval} {x : ℝ} {a : ℤ}
    (h : I.InReal x) (hi : I.2 < a*lanfordIntervalScale) : x < (a:ℝ) := by
  have hs : 0<(lanfordIntervalScale:ℝ) := by exact_mod_cast lanfordIntervalScale_pos
  have hh : (I.2:ℝ)<(a:ℝ)*(lanfordIntervalScale:ℝ) := by exact_mod_cast hi
  by_contra! hx
  have hcmp := mul_le_mul_of_nonneg_left hx hs.le
  exact hcmp.not_gt (h.2.trans_lt (hh.trans_eq (mul_comm _ _)))

private theorem gt_of_scaled_lower {I : LanfordInterval} {x : ℝ} {a : ℤ}
    (h : I.InReal x) (hi : a*lanfordIntervalScale < I.1) : (a:ℝ)<x := by
  have hs : 0<(lanfordIntervalScale:ℝ) := by exact_mod_cast lanfordIntervalScale_pos
  have hh : (a:ℝ)*(lanfordIntervalScale:ℝ)<(I.1:ℝ) := by exact_mod_cast hi
  by_contra! hx
  have hcmp := mul_le_mul_of_nonneg_left hx hs.le
  exact hcmp.not_gt ((by simpa [mul_comm] using hh :
    (lanfordIntervalScale:ℝ)*(a:ℝ)<(I.1:ℝ)).trans_le h.1)

private theorem actual_box {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p) (i : Fin 9) (t x : ℝ) (S X : LanfordInterval)
    (ht : t∈Icc (lower i:ℝ) (upper i:ℝ)) (hS : S.InReal t) (hX : X.InReal x)
    (h : safe i S X) :
    let H := lanfordRealCoeffMap (g.orbit 32 t)
    (doubleBox (cell i) S X).1.InReal (H (H x)-x) ∧
      (doubleBox (cell i) S X).2.InReal (deriv (fun y => H (H y)) x) :=
  doubleBox_real (cell i) t S X x (g.orbit 32 t) hS hX h.1 h.2
    (terminal_error i g hp hn t ht)

/-- The arithmetic inequalities are transported to the literal
limiting normalized return, with the genuine functional derivative. -/
theorem reference_rectangle_faces {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p) (t : ℝ) (ht : t∈Icc (14/100:ℝ) (16/100)) :
    let H := lanfordRealCoeffMap (g.orbit 32 t)
    (commonLeft:ℝ)<H (H (commonLeft:ℝ)) ∧ H (H (commonRight:ℝ))<(commonRight:ℝ) ∧
    ∀ x∈Icc (commonLeft:ℝ) (commonRight:ℝ), deriv (fun y => H (H y)) x<1 := by
  obtain ⟨i,hi⟩ := covers t ht
  let S := ampBox (cell i)
  have hS := amplitude_box i hi
  obtain ⟨hl,hr,hx⟩ := safe_bulk i
  obtain ⟨pl,pr,px⟩ := checked_bulk_faces i
  have ql := (actual_box g hp hn i t (commonLeft:ℝ) S (embed commonLeft) hi hS
    (embed_real commonLeft) hl).1
  have qr := (actual_box g hp hn i t (commonRight:ℝ) S (embed commonRight) hi hS
    (embed_real commonRight) hr).1
  have hleft := pos_of_lower ql pl
  have hright := neg_of_upper qr pr
  refine ⟨by linarith only [hleft],by linarith only [hright],?_⟩
  intro x hx'
  have qx := (actual_box g hp hn i t x S (box commonLeft commonRight) hi hS
    (box_real hx'.1 hx'.2) hx).2
  exact_mod_cast (lt_of_scaled_upper (a:=1) qx (by simpa only [one_mul] using px))

private theorem endpoint_root {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p) (i : Fin 9) (s a b : ℚ)
    (ht : (s:ℝ)∈Icc (lower i:ℝ) (upper i:ℝ))
    (hab : (a:ℝ)<(b:ℝ))
    (hFaces : endFacesChecked (cell i) s a b)
    (hSafeL : safe i (embed s) (embed a)) (hSafeU : safe i (embed s) (embed b))
    (hSafe : safe i (embed s) (box a b)) :
    let H := lanfordRealCoeffMap (g.orbit 32 (s:ℝ))
    ∃ x∈Ioo (a:ℝ) (b:ℝ), H (H x)=x ∧
      (doubleBox (cell i) (embed s) (box a b)).2.InReal (deriv (fun y => H (H y)) x) := by
  let H := lanfordRealCoeffMap (g.orbit 32 (s:ℝ))
  let Q := fun x : ℝ => H (H x)-x
  have hL := (actual_box g hp hn i (s:ℝ) (a:ℝ) (embed s) (embed a) ht
    (embed_real s) (embed_real a) hSafeL).1
  have hU := (actual_box g hp hn i (s:ℝ) (b:ℝ) (embed s) (embed b) ht
    (embed_real s) (embed_real b) hSafeU).1
  have hPos : 0<Q (a:ℝ) := pos_of_lower hL hFaces.1
  have hNeg : Q (b:ℝ)<0 := neg_of_upper hU hFaces.2
  have hCont : ContinuousOn Q (Icc (a:ℝ) (b:ℝ)) := by
    intro x hx
    let d := cell i
    let S := embed s
    let X := box a b
    have hX : X.InReal x := box_real hx.1 hx.2
    have hXi : |x|<1 := (mag_real hX).trans_lt (by exact_mod_cast hSafe.1)
    have hIn := (jetBox_real d (s:ℝ) S X x (g.orbit 32 (s:ℝ)) (embed_real s) hX hXi
      (terminal_error i g hp hn (s:ℝ) ht)).1
    have hYi : |H x|<1 := (mag_real hIn).trans_lt (by exact_mod_cast hSafe.2)
    exact ((((lanfordRealCoeffMap_analyticAt _ hYi.le).continuousAt).comp
      (lanfordRealCoeffMap_analyticAt _ hXi.le).continuousAt).sub continuousAt_id).continuousWithinAt
  obtain ⟨x,hx,h0⟩ := intermediate_value_Icc' hab.le hCont
    (show 0∈Icc (Q (b:ℝ)) (Q (a:ℝ)) from ⟨hNeg.le,hPos.le⟩)
  have hl : (a:ℝ)<x := hx.1.lt_of_ne (fun he => hPos.ne' (he ▸ h0))
  have hu : x<(b:ℝ) := hx.2.lt_of_ne (fun he => hNeg.ne (he ▸ h0))
  have hm := (actual_box g hp hn i (s:ℝ) x (embed s) (box a b) ht (embed_real s)
    (box_real hx.1 hx.2) hSafe).2
  exact ⟨x,⟨hl,hu⟩,sub_eq_zero.mp h0,hm⟩

/-- The limiting return has fixed points with opposite multiplier
signs at the two parameter faces. The derivative is computed on the
same literal return as the fixed point, not on a fitted model. -/
theorem reference_endpoint_multiplier_signs {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p) :
    (let H := lanfordRealCoeffMap (g.orbit 32 (leftEnd:ℝ))
      ∃ x∈Ioo (leftRootLower:ℝ) (leftRootUpper:ℝ),
        H (H x)=x ∧ deriv (fun y => H (H y)) x < -1) ∧
    (let H := lanfordRealCoeffMap (g.orbit 32 (rightEnd:ℝ))
      ∃ x∈Ioo (rightRootLower:ℝ) (rightRootUpper:ℝ),
        H (H x)=x ∧ -1 < deriv (fun y => H (H y)) x) := by
  have hl : (leftEnd:ℝ)∈Icc (lower (0:Fin 9):ℝ) (upper (0:Fin 9):ℝ) := by
    have hq : leftEnd∈Icc (lower (0:Fin 9)) (upper (0:Fin 9)) := by decide +kernel
    exact ⟨by exact_mod_cast hq.1,by exact_mod_cast hq.2⟩
  have hr : (rightEnd:ℝ)∈Icc (lower (8:Fin 9):ℝ) (upper (8:Fin 9):ℝ) := by
    have hq : rightEnd∈Icc (lower (8:Fin 9)) (upper (8:Fin 9)) := by decide +kernel
    exact ⟨by exact_mod_cast hq.1,by exact_mod_cast hq.2⟩
  obtain ⟨a,ha,ha0,ham⟩ := endpoint_root g hp hn 0 leftEnd leftRootLower leftRootUpper hl
    (by norm_num [leftRootLower,leftRootUpper]) checked_left_endpoint.1 safe_left.1 safe_left.2.1 safe_left.2.2
  obtain ⟨b,hb,hb0,hbm⟩ := endpoint_root g hp hn 8 rightEnd rightRootLower rightRootUpper hr
    (by norm_num [rightRootLower,rightRootUpper]) checked_right_endpoint.1 safe_right.1 safe_right.2.1 safe_right.2.2
  have hNeg := lt_of_scaled_upper (a:=-1) ham (by simpa only [neg_one_mul] using checked_left_endpoint.2)
  have hPos := gt_of_scaled_lower (a:=-1) hbm (by simpa only [neg_one_mul] using checked_right_endpoint.2)
  exact ⟨⟨a,ha,ha0,by exact_mod_cast hNeg⟩,⟨b,hb,hb0,by exact_mod_cast hPos⟩⟩

private theorem segment_domain {s T : ℝ} {start length : ℕ} {tube : ℕ→ForwardGridTube}
    {v : ℕ→Row} {e : ℕ→ℝ} {cap : ℕ}
    (h : LanfordShellSegment s T start length tube v e cap) {j : ℕ} (hj : j<length)
    {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p) (t : ℝ) (ht : t∈Icc (s-T) (s+T)) :
    LanfordForwardDomain (lanfordUnweight (g.orbit (start+j) t)) := by
  have hx : |t-s|≤T := abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have he := h.entry_at hj.le g hp hn (t-s) hx
  rw [show s+(t-s)=t by ring] at he
  obtain ⟨L,ε,η,hj'⟩ := h.step j hj
  have hB : (tube j).Contains (g.orbit (start+j) t) := by
    simpa only [ForwardGridTube.Contains,Metric.mem_closedBall,dist_eq_norm] using hj'.in_ball hx he
  exact (tube j).domain_at hB (h.guards j hj)

private theorem domains_of_prefix_tail {s T s' T' : ℝ}
    {tube tube' : ℕ→ForwardGridTube} {v v' : ℕ→Row} {e e' : ℕ→ℝ} {cap cap' : ℕ}
    (hSub : |s'-s|+T'≤T)
    (hPrefix : LanfordShellSegment s T 16 10 tube v e cap)
    (hTail : LanfordShellSegment s' T' 26 6 tube' v' e' cap')
    {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p) (t : ℝ) (ht : t∈Icc (s'-T') (s'+T'))
    (j : ℕ) (hj : 16≤j) (hj' : j<32) :
    LanfordForwardDomain (lanfordUnweight (g.orbit j t)) := by
  by_cases hj₀ : j<26
  · have hx : |t-s'|≤T' := abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    have hX : |t-s|≤T := by
      rw [show t-s=(s'-s)+(t-s') by ring]
      exact (abs_add_le _ _).trans ((add_le_add_right hx _).trans hSub)
    have ht' : t∈Icc (s-T) (s+T) :=
      ⟨by linarith only [(abs_le.mp hX).1],by linarith only [(abs_le.mp hX).2]⟩
    exact (show 16+(j-16)=j by omega) ▸ segment_domain hPrefix (j:=j-16) (by omega) g hp hn t ht'
  · exact (show 26+(j-26)=j by omega) ▸ segment_domain hTail (j:=j-26) (by omega) g hp hn t ht

private theorem cell_late_domain (i : Fin 9) {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p) (t : ℝ)
    (ht : t∈Icc (cell i).left (cell i).right)
    (j : ℕ) (hj : 16≤j) (hj' : j<32) :
    LanfordForwardDomain (lanfordUnweight (g.orbit j t)) := by
  rw [←BulkCell.mid_sub_width,←BulkCell.mid_add_width] at ht
  fin_cases i
  · exact domains_of_prefix_tail
      (BulkCell.rebase_domain_of_endpoints BulkPrefix050To055Cut10.datum BulkPrefix050To055Cut10Cell053.datum (by decide +kernel) (by decide +kernel))
      BulkPrefix050To055Cut10.segment BulkPrefix050To055Cut10Cell053.segment g hp hn t ht j hj hj'
  · exact domains_of_prefix_tail
      (BulkCell.rebase_domain_of_endpoints BulkPrefix050To055Cut10.datum BulkPrefix050To055Cut10Cell054.datum (by decide +kernel) (by decide +kernel))
      BulkPrefix050To055Cut10.segment BulkPrefix050To055Cut10Cell054.segment g hp hn t ht j hj hj'
  · exact domains_of_prefix_tail
      (BulkCell.rebase_domain_of_endpoints BulkPrefix050To055Cut10.datum BulkPrefix050To055Cut10Cell055.datum (by decide +kernel) (by decide +kernel))
      BulkPrefix050To055Cut10.segment BulkPrefix050To055Cut10Cell055.segment g hp hn t ht j hj hj'
  · exact domains_of_prefix_tail
      (BulkCell.rebase_domain_of_endpoints BulkPrefix056To068Cut10.datum BulkPrefix056To068Cut10Cell056.datum (by decide +kernel) (by decide +kernel))
      BulkPrefix056To068Cut10.segment BulkPrefix056To068Cut10Cell056.segment g hp hn t ht j hj hj'
  · exact domains_of_prefix_tail
      (BulkCell.rebase_domain_of_endpoints BulkPrefix056To068Cut10.datum BulkPrefix056To068Cut10Cell057.datum (by decide +kernel) (by decide +kernel))
      BulkPrefix056To068Cut10.segment BulkPrefix056To068Cut10Cell057.segment g hp hn t ht j hj hj'
  · exact domains_of_prefix_tail
      (BulkCell.rebase_domain_of_endpoints BulkPrefix056To068Cut10.datum BulkPrefix056To068Cut10Cell058.datum (by decide +kernel) (by decide +kernel))
      BulkPrefix056To068Cut10.segment BulkPrefix056To068Cut10Cell058.segment g hp hn t ht j hj hj'
  · exact domains_of_prefix_tail
      (BulkCell.rebase_domain_of_endpoints BulkPrefix056To068Cut10.datum BulkPrefix056To068Cut10Cell059.datum (by decide +kernel) (by decide +kernel))
      BulkPrefix056To068Cut10.segment BulkPrefix056To068Cut10Cell059.segment g hp hn t ht j hj hj'
  · exact domains_of_prefix_tail
      (BulkCell.rebase_domain_of_endpoints BulkPrefix056To068Cut10.datum BulkPrefix056To068Cut10Cell060.datum (by decide +kernel) (by decide +kernel))
      BulkPrefix056To068Cut10.segment BulkPrefix056To068Cut10Cell060.segment g hp hn t ht j hj hj'
  · exact domains_of_prefix_tail
      (BulkCell.rebase_domain_of_endpoints BulkPrefix056To068Cut10.datum BulkPrefix056To068Cut10Cell061.datum (by decide +kernel) (by decide +kernel))
      BulkPrefix056To068Cut10.segment BulkPrefix056To068Cut10Cell061.segment g hp hn t ht j hj hj'

/-- The coefficient path itself is continuous across the rectangle,
including the exact joins between independently checked affine cells. -/
theorem reference_orbit_continuous {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p) :
    ContinuousOn (g.orbit 32) (Icc (14/100:ℝ) (16/100)) := by
  let I := Icc (14/100:ℝ) (16/100)
  have hI : I⊆Icc (0:ℝ) lanfordDepth32High := by
    apply Icc_subset_Icc <;> norm_num [lanfordDepth32High]
  obtain ⟨hS,hB⟩ := g.broad_seed_preparation hp hn
  have hdom (t : ℝ) (ht : t∈I) (j : ℕ) (hj : j<32) :
      LanfordForwardDomain (lanfordUnweight (g.orbit j t)) := by
    by_cases he : j<16
    · have h := lanford_depth32_prefix_sixteen g.seed hI (fun t ht => (hB t (hI ht)).2.2) t ht j he.le
      exact (lanfordUnweight_domain_of_weighted_dist h.2.1).forwardDomain
    · obtain ⟨i,hi⟩ := covers t ht
      exact cell_late_domain i g hp hn t
        ⟨(lo_hi_cast i).1.trans hi.1,hi.2.trans (lo_hi_cast i).2⟩ j (by omega) hj
  have hC (j : ℕ) (hj : j≤32) : ContinuousOn (g.orbit j) I := by
    induction j with
    | zero => simpa [LanfordCertifiedPhaseGraph.orbit] using hS.mono hI
    | succ j ih =>
      intro t ht
      have hd := lanfordWeightedReturn_hasStrictFDerivAt_forward (hdom t ht j (by omega))
      have hC' := hd.hasFDerivAt.continuousAt.comp_continuousWithinAt (ih (by omega) t ht)
      have he : g.orbit (j+1)=lanfordWeightedReturn ∘ g.orbit j := by
        funext z
        simp only [LanfordCertifiedPhaseGraph.orbit,Function.iterate_succ_apply',Function.comp_apply]
      rw [he]
      exact hC'
  exact hC 32 le_rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem coherent_image_sign (i : Fin 9) :
    0 < (jetBox (nominalCoefficients (cell i) (ampBox (cell i))) (returnError (cell i))
      (box commonLeft commonRight)).1.1 := by
  fin_cases i <;> decide +kernel

theorem reference_image_between_zero_one {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p) {t x : ℝ}
    (ht : t∈Icc (14/100:ℝ) (16/100)) (hx : x∈Icc (commonLeft:ℝ) (commonRight:ℝ)) :
    lanfordRealCoeffMap (g.orbit 32 t) x ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨i,hi⟩ := covers t ht
  let d := cell i
  let S := ampBox d
  let X := box commonLeft commonRight
  have hS := amplitude_box i hi
  have hX : X.InReal x := box_real hx.1 hx.2
  have hSafe := (safe_bulk i).2.2
  have hXi : |x|<1 := (mag_real hX).trans_lt (by exact_mod_cast hSafe.1)
  have hV := (jetBox_real d t S X x (g.orbit 32 t) hS hX hXi (terminal_error i g hp hn t hi)).1
  exact ⟨pos_of_lower hV (coherent_image_sign i),
    (le_abs_self _).trans_lt ((mag_real hV).trans_lt (by exact_mod_cast hSafe.2))⟩

set_option maxHeartbeats 1800000 in
theorem reference_continuous_mark {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p) :
    let I := Icc (14/100:ℝ) (16/100)
    let H := fun t => lanfordRealCoeffMap (g.orbit 32 t)
    let D := fun t x => deriv (fun y => H t (H t y)) x
    ∃ X : ℝ→ℝ, ContinuousOn X I ∧
      (∀ t∈I, X t∈Ioo (commonLeft:ℝ) (commonRight:ℝ) ∧ H t (H t (X t))=X t ∧
        ∀ y∈Icc (commonLeft:ℝ) (commonRight:ℝ), H t (H t y)=y → y=X t) ∧
      ContinuousOn (fun t => D t (X t)) I ∧
      D (14/100) (X (14/100))< -1 ∧ -1<D (16/100) (X (16/100)) ∧
      ∃ t∈Ioo (14/100:ℝ) (16/100), D t (X t)= -1 := by
  dsimp only
  let I := Icc (14/100:ℝ) (16/100)
  let J := Icc (commonLeft:ℝ) (commonRight:ℝ)
  let B := I ×ˢ J
  let C := g.orbit 32
  let H := fun t x => lanfordRealCoeffMap (C t) x
  let R := fun z : ℝ×ℝ => H z.1 (H z.1 z.2)
  let D := fun z : ℝ×ℝ => deriv (fun y => H z.1 (H z.1 y)) z.2
  have hJ (x : ℝ) (hx : x∈J) : |x|<1 := by
    have hl : (-1:ℝ)<(commonLeft:ℝ) := by norm_num [commonLeft]
    have hr : (commonRight:ℝ)<1 := by norm_num [commonRight]
    exact abs_lt.mpr ⟨hl.trans_le hx.1,hx.2.trans_lt hr⟩
  have hY (z : ℝ×ℝ) (hz : z∈B) : |H z.1 z.2|<1 := by
    have h := reference_image_between_zero_one g hp hn hz.1 hz.2
    exact abs_lt.mpr ⟨(by norm_num : (-1:ℝ)<0).trans h.1,h.2⟩
  have hC : ContinuousOn (fun z : ℝ×ℝ => C z.1) B :=
    (reference_orbit_continuous g hp hn).comp continuous_fst.continuousOn (fun _ hz => hz.1)
  let U : Set (WienerCoeffs×ℝ) := {z | |z.2|<1}
  let V : WienerCoeffs×ℝ→ℝ := fun z => lanfordRealCoeffMap z.1 z.2
  let S : WienerCoeffs×ℝ→ℝ := fun z => deriv (lanfordRealCoeffMap z.1) z.2
  have hV : ContinuousOn V U := fun z hz =>
    (lanford_coefficient_map_joint_continuousAt z.1 hz).continuousWithinAt
  have hSlope : ContinuousOn S U := fun z hz =>
    (lanford_coefficient_slope_joint_continuousAt z.1 hz).continuousWithinAt
  let P : ℝ×ℝ→WienerCoeffs×ℝ := fun z => (C z.1,z.2)
  have hP : ContinuousOn P B := hC.prodMk continuous_snd.continuousOn
  have hPmem : MapsTo P B U := fun z hz => hJ z.2 hz.2
  have hH : ContinuousOn (fun z : ℝ×ℝ => H z.1 z.2) B := hV.comp' (f:=P) hP hPmem
  let Q : ℝ×ℝ→WienerCoeffs×ℝ := fun z => (C z.1,H z.1 z.2)
  have hQ : ContinuousOn Q B := hC.prodMk hH
  have hQmem : MapsTo Q B U := fun z hz => hY z hz
  have hRC : ContinuousOn R B := hV.comp' (f:=Q) hQ hQmem
  have hM₁ : ContinuousOn (fun z : ℝ×ℝ => deriv (H z.1) z.2) B := hSlope.comp' (f:=P) hP hPmem
  have hM₂ : ContinuousOn (fun z : ℝ×ℝ => deriv (H z.1) (H z.1 z.2)) B := hSlope.comp' (f:=Q) hQ hQmem
  have hDeriv (z : ℝ×ℝ) (hz : z∈B) :
      HasDerivAt (fun y => H z.1 (H z.1 y)) (deriv (H z.1) (H z.1 z.2)*deriv (H z.1) z.2) z.2 :=
    ((lanfordRealCoeffMap_analyticAt _ (hY z hz).le).differentiableAt.hasDerivAt).comp z.2
      ((lanfordRealCoeffMap_analyticAt _ (hJ z.2 hz.2).le).differentiableAt.hasDerivAt)
  have hMC : ContinuousOn D B := (hM₂.mul hM₁).congr (fun z hz => (hDeriv z hz).deriv)
  have hFaces (t : ℝ) (ht : t∈I) :
      (commonLeft:ℝ)<R (t,commonLeft) ∧ R (t,commonRight)<(commonRight:ℝ) :=
    let h := reference_rectangle_faces g hp hn t ht
    ⟨h.1,h.2.1⟩
  have hAnti (t : ℝ) (ht : t∈I) : StrictAntiOn (fun x => R (t,x)-x) J := by
    have hCont : ContinuousOn (fun x => R (t,x)-x) J :=
      (hRC.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨ht,hx⟩)).sub continuous_id.continuousOn
    have hDiff (x : ℝ) (hx : x∈J) :
        HasDerivAt (fun y => R (t,y)-y)
          (deriv (fun y => H t (H t y)) x-1) x := by
      have hh := (hDeriv (t,x) ⟨ht,hx⟩).sub (hasDerivAt_id x)
      simpa only [Function.id_def,(hDeriv (t,x) ⟨ht,hx⟩).deriv] using hh
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hCont
    · intro x hx
      rw [(hDiff x (interior_subset hx)).deriv]
      exact sub_neg.mpr ((reference_rectangle_faces g hp hn t ht).2.2 x (interior_subset hx))
  obtain ⟨⟨xL,hxL,hxLfix,hxLmult⟩,⟨xR,hxR,hxRfix,hxRmult⟩⟩ :=
    reference_endpoint_multiplier_signs g hp hn
  have hLJ : xL∈J := by
    have h : (commonLeft:ℝ) ≤ (leftRootLower:ℝ) ∧ (leftRootUpper:ℝ) ≤ (commonRight:ℝ) := by
      norm_num [commonLeft,commonRight,leftRootLower,leftRootUpper]
    exact ⟨h.1.trans hxL.1.le,hxL.2.le.trans h.2⟩
  have hRJ : xR∈J := by
    have h : (commonLeft:ℝ) ≤ (rightRootLower:ℝ) ∧ (rightRootUpper:ℝ) ≤ (commonRight:ℝ) := by
      norm_num [commonLeft,commonRight,rightRootLower,rightRootUpper]
    exact ⟨h.1.trans hxR.1.le,hxR.2.le.trans h.2⟩
  have hIlt : (14/100:ℝ)<16/100 := by norm_num
  have hℓ : (14/100:ℝ)∈I := left_mem_Icc.mpr hIlt.le
  have hᵣ : (16/100:ℝ)∈I := right_mem_Icc.mpr hIlt.le
  have hLow (x : ℝ) (hx : x∈Ioo (commonLeft:ℝ) (commonRight:ℝ)) (he : R (14/100,x)=x) :
      D (14/100,x)< -1 := by
    have hLeftEq : (14/100:ℝ)=(leftEnd:ℝ) := by norm_num [leftEnd]
    have e : x=xL :=
      (hAnti (14/100) hℓ).injOn (Ioo_subset_Icc_self hx) hLJ (by
        rw [he,sub_self]
        change 0=R (14/100,xL)-xL
        rw [hLeftEq]
        exact (sub_eq_zero.mpr hxLfix).symm)
    rw [e,hLeftEq]
    exact hxLmult
  have hUp (x : ℝ) (hx : x∈Ioo (commonLeft:ℝ) (commonRight:ℝ)) (he : R (16/100,x)=x) :
      -1<D (16/100,x) := by
    have hRightEq : (16/100:ℝ)=(rightEnd:ℝ) := by norm_num [rightEnd]
    have e : x=xR :=
      (hAnti (16/100) hᵣ).injOn (Ioo_subset_Icc_self hx) hRJ (by
        rw [he,sub_self]
        change 0=R (16/100,xR)-xR
        rw [hRightEq]
        exact (sub_eq_zero.mpr hxRfix).symm)
    rw [e,hRightEq]
    exact hxRmult
  exact marked_orbit_of_return_rectangle hIlt
    (by norm_num [commonLeft,commonRight]) hRC hMC hFaces hAnti hLow hUp

set_option maxHeartbeats 1800000 in
/-- On the certified limiting normalized family a real period-two
orbit reaches multiplier minus one. The statement is about the
literal reference return; no identification with a finite-depth
physical flip or its daughter orbit is assumed. -/
theorem exists_reference_neutral_period_two {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p) :
    ∃ t∈Ioo (14/100:ℝ) (16/100), ∃ x∈Ioo (commonLeft:ℝ) (commonRight:ℝ),
      let H := lanfordRealCoeffMap (g.orbit 32 t)
      Function.minimalPeriod H x=2 ∧ deriv (fun y => H (H y)) x= -1 := by
  obtain ⟨X,_,hX,_,_,_,t,ht,hNeu⟩ := reference_continuous_mark g hp hn
  let H := fun t => lanfordRealCoeffMap (g.orbit 32 t)
  let x := X t
  obtain ⟨hx,hxfix,_⟩ := hX t (Ioo_subset_Icc_self ht)
  refine ⟨t,ht,x,hx,?_,hNeu⟩
  have hpx : Function.IsPeriodicPt (H t) 2 x := by
    change (H t) ((H t) x)=x
    exact hxfix
  have hp0 := hpx.minimalPeriod_pos (by decide : (0:ℕ)<2)
  have hp2 := hpx.minimalPeriod_le (by decide : (0:ℕ)<2)
  have hy := reference_image_between_zero_one g hp hn (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hx)
  have hxn : x<0 := hx.2.trans (by norm_num [commonRight])
  by_contra hh
  change Function.minimalPeriod (H t) x≠2 at hh
  change 0<Function.minimalPeriod (H t) x at hp0
  change Function.minimalPeriod (H t) x≤2 at hp2
  have h1 : Function.minimalPeriod (H t) x=1 := by omega
  have hr := Function.isPeriodicPt_minimalPeriod (H t) x
  rw [h1] at hr
  change ((H t)^[1]) x=x at hr
  rw [Function.iterate_one] at hr
  exact hxn.not_ge (hr ▸ hy.1.le)

#print axioms reference_continuous_mark
#print axioms exists_reference_neutral_period_two
#print axioms reference_orbit_continuous
#print axioms terminal_entry
#print axioms reference_rectangle_faces
#print axioms reference_endpoint_multiplier_signs
end
end FeigenbaumTangency.LanfordFlipBox
