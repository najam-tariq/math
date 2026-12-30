import Witness.OuterFlipTest
import Witness.LanfordFlipFiniteReadout
import Witness.LanfordSharedShellPrefix

namespace FeigenbaumTangency.LanfordFlipBox
open LanfordGrid LanfordInterval Set
noncomputable section

def OuterSign (repel : Bool) (m : ℝ) : Prop :=
  if repel then m < -1 else -1 < m

def OuterStrip (repel : Bool) (H : ℝ → ℝ) : Prop :=
  ∃ l r : ℝ, -1/5≤l ∧ l<r ∧ r<0 ∧ l<H (H l) ∧ H (H r)<r ∧
    ∀ x∈Icc l r, H x∈Ioo (0:ℝ) 1 ∧ OuterSign repel (deriv H (H x)*deriv H x)

def OuterBand (repel : Bool) (a b : ℚ) : Prop :=
  ∀ {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p),
    p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) → lanfordWeightedNewton p=p →
    ∀ t∈Icc (a:ℝ) (b:ℝ), OuterStrip repel (lanfordRealCoeffMap (g.orbit 32 t))

theorem OuterBand.join {repel : Bool} {a b c : ℚ} (h : OuterBand repel a b)
    (k : OuterBand repel b c) : OuterBand repel a c := by
  intro p g hp hn t ht
  rcases le_total t (b:ℝ) with hl|hr
  · exact h g hp hn t ⟨ht.1,hl⟩
  · exact k g hp hn t ⟨hr,ht.2⟩

def OuterEntry (d : BulkCell) : Prop :=
  LanfordShellEntry d.mid d.width 32 (d.tube 16).center (Point.weightedRow (d.v 16)) (d.realError 16)

theorem outer_entry_of_replay {d : BulkCell} {k : ℕ}
    (h : WorkingShellReplay d.mid d.width d.tube d.v d.realError k) : OuterEntry d := by
  have hs : LanfordShellSegment d.mid d.width 16 16 d.tube d.v d.realError k :=
    ⟨h.entry,h.step,h.guards,h.upper⟩
  intro p g hp hn
  exact hs.entry_at (j:=16) le_rfl g hp hn

private theorem outer_sign_real {X : LanfordInterval} {m : ℝ} {repel : Bool}
    (hx : X.InReal m)
    (h : if repel then X.2 < -lanfordIntervalScale else -lanfordIntervalScale < X.1) :
    OuterSign repel m := by
  have hs : 0<(lanfordIntervalScale:ℝ) := by exact_mod_cast lanfordIntervalScale_pos
  cases repel <;> simp only [OuterSign,Bool.false_eq_true,if_false,if_true] at h ⊢
  · have h' : -(lanfordIntervalScale:ℝ)<(X.1:ℝ) := by exact_mod_cast h
    exact (mul_lt_mul_iff_right₀ hs).mp (by rw [mul_neg_one]; exact h'.trans_le hx.1)
  · have h' : (X.2:ℝ)< -(lanfordIntervalScale:ℝ) := by exact_mod_cast h
    exact (mul_lt_mul_iff_right₀ hs).mp (by rw [mul_neg_one]; exact hx.2.trans_lt h')

set_option maxHeartbeats 950000 in
theorem outer_strip_of_test {d : BulkCell} {repel : Bool} {a b l r : ℚ}
    (h : outerTest d repel a b l r) {q : WienerCoeffs} {t : ℝ} (ht : t∈Icc (a:ℝ) (b:ℝ))
    (hErr : ‖q-((d.tube 16).center+(t-d.mid) • Point.weightedRow (d.v 16))‖≤(returnError d:ℝ)) :
    OuterStrip repel (lanfordRealCoeffMap q) := by
  let H := lanfordRealCoeffMap q
  obtain ⟨_,_,hl,hlr,hr,hml,hmr,hm,hyl,hyr,hy0,hy1,hfl,hfr,hM⟩ := h
  have hs : 0<(lanfordIntervalScale:ℝ) := by exact_mod_cast lanfordIntervalScale_pos
  have hS := box_real ht.1 ht.2
  refine ⟨l,r,by simpa only [Rat.cast_div,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hl,by exact_mod_cast hlr,by exact_mod_cast hr,?_,?_,?_⟩
  · have hL := (doubleBox_real d t _ _ _ q hS (embed_real l) hml hyl hErr).1
    have hpos : (0:ℝ)<((doubleBox d (box a b) (embed l)).1.1:ℝ) := by exact_mod_cast hfl
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hs).mp (hpos.trans_le hL.1))
  · have hR := (doubleBox_real d t _ _ _ q hS (embed_real r) hmr hyr hErr).1
    have hneg : ((doubleBox d (box a b) (embed r)).1.2:ℝ)<0 := by exact_mod_cast hfr
    apply sub_neg.mp
    exact lt_of_not_ge fun hge => (hR.2.trans_lt hneg).not_ge (mul_nonneg hs.le hge)
  · intro x hx
    have hX := box_real hx.1 hx.2
    have hxi : |x|<1 := (mag_real hX).trans_lt (by exact_mod_cast hm)
    have hY := (jetBox_real d t _ _ x q hS hX hxi hErr).1
    have hyi : |H x|<1 := (mag_real hY).trans_lt (by exact_mod_cast hy1)
    have hpos : (0:ℝ)<((jetBox (nominalCoefficients d (box a b)) (returnError d) (box l r)).1.1:ℝ) :=
      by exact_mod_cast hy0
    refine ⟨⟨(mul_pos_iff_of_pos_left hs).mp (hpos.trans_le hY.1),(abs_lt.mp hyi).2⟩,?_⟩
    have hD := (doubleBox_real d t _ _ x q hS hX hm hy1 hErr).2
    have hd := ((lanfordRealCoeffMap_analyticAt q hyi.le).differentiableAt.hasDerivAt.comp x
      (lanfordRealCoeffMap_analyticAt q hxi.le).differentiableAt.hasDerivAt).deriv
    change deriv (fun y => H (H y)) x = deriv H (H x)*deriv H x at hd
    rw [←hd]
    exact outer_sign_real hD hM

set_option maxHeartbeats 950000 in
theorem outer_band_of_test {d : BulkCell} {repel : Bool} {a b l r : ℚ}
    (he : OuterEntry d) (h : outerTest d repel a b l r) : OuterBand repel a b := by
  intro p g hp hn t ht
  have ha := h.1
  have hb := h.2.1
  have hleft : d.left≤(a:ℝ) := by
    simpa only [BulkCell.left,Rat.cast_div,Rat.cast_intCast] using
      (show (((d.lo:ℚ)/(bulkGrid:ℚ)):ℝ)≤(a:ℝ) by exact_mod_cast ha)
  have hright : (b:ℝ)≤d.right := by
    simpa only [BulkCell.right,Rat.cast_div,Rat.cast_intCast] using
      (show (b:ℝ)≤(((d.hi:ℚ)/(bulkGrid:ℚ)):ℝ) by exact_mod_cast hb)
  rw [←BulkCell.mid_sub_width] at hleft
  rw [←BulkCell.mid_add_width] at hright
  have hE := he g hp hn (t-d.mid) (abs_le.mpr
    ⟨by linarith only [hleft,ht.1],by linarith only [hright,ht.2]⟩)
  rw [show d.mid+(t-d.mid)=t by ring] at hE
  let q := g.orbit 32 t
  have hErr : ‖q-((d.tube 16).center+(t-d.mid) • Point.weightedRow (d.v 16))‖≤(returnError d:ℝ) := by
    simpa only [returnError,Rat.cast_div,Rat.cast_intCast,BulkCell.realError,q] using hE
  exact outer_strip_of_test h ht hErr

#print axioms outer_strip_of_test
#print axioms outer_entry_of_replay
#print axioms outer_band_of_test
#print axioms OuterBand.join
end
end FeigenbaumTangency.LanfordFlipBox
