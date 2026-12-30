import Witness.UniqueReferenceFlip
import Witness.LanfordFiniteNeutralOrbit

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

def neutralPoint (H : ℝ→ℝ→ℝ) (z : ℝ×ℝ) : Prop :=
  twiceMap H z=z.2 ∧ twiceMult H z= -1

variable {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p)

include hp hn

theorem unique_neutral_point_in_box :
    ∃! z : ℝ×ℝ, z∈trialBox ∧ neutralPoint (limitMap g) z := by
  obtain ⟨X,_,hX,_,s,hs,he,hu,_⟩ := unique_reference_flip g hp hn
  have hsi := Ioo_subset_Icc_self hs
  obtain ⟨hx,hper,_⟩ := hX s hsi
  have hfix := isPeriodicPt_minimalPeriod (limitMap g s) (X s)
  change minimalPeriod (limitMap g s) (X s)=2 at hper
  rw [hper] at hfix
  refine ⟨(s,X s),⟨⟨hsi,hx⟩,hfix,he⟩,?_⟩
  rintro ⟨t,x⟩ ⟨⟨ht,hx⟩,hf,hM⟩
  have hxt : x=X t := (hX t ht).2.2 _ hx hf
  subst x
  have hts := hu t ht hM
  subst t
  rfl

variable {G : ℝ→ℝ→ℝ} {c : ℝ} (hc : c<0) (D : LanfordCertifiedNegativeFamily g G c)

include hc D

/-- All neutral solutions in the compact rectangle concentrate at
one limiting pair. This is not uniqueness at finite depth. -/
theorem finite_neutral_localization :
    ∃ z∈trialBox, neutralPoint (limitMap g) z ∧
      (∀ᶠ n in atTop, ∃ w∈trialBox, neutralPoint (flipReturn g G c n) w) ∧
      ∀ ε>0, ∀ᶠ n in atTop, ∀ w∈trialBox, neutralPoint (flipReturn g G c n) w → dist w z<ε := by
  obtain ⟨z,⟨hz,hz'⟩,hu⟩ := unique_neutral_point_in_box g hp hn
  refine ⟨z,hz,hz',?_,?_⟩
  · filter_upwards [actual_finite_neutral_two g hp hn hc D,actual_flip_twice_regular g hp hn hc D]
      with n hn' hr
    obtain ⟨s,hs,x,hx,hper,hD⟩ := hn'
    have hfix := isPeriodicPt_minimalPeriod (flipReturn g G c n s) x
    change minimalPeriod (flipReturn g G c n s) x=2 at hper
    rw [hper] at hfix
    have ht : (s,x)∈trialBox := ⟨Ioo_subset_Icc_self hs,Ioo_subset_Icc_self hx⟩
    refine ⟨(s,x),ht,hfix,?_⟩
    exact (hr.2.2 _ ht.1 _ ht.2).unique hD
  · intro ε hε
    apply compact_eventual_test (isCompact_Icc.prod isCompact_Icc)
    intro w hw ns ws hns hws
    obtain ⟨_,hF,hD⟩ := actual_flip_moving_twice g hp hn hc D w hw ns ws hns hws
    have hlim := (tendsto_nhdsWithin_iff.mp hws).1
    by_cases he : twiceMap (limitMap g) w=w.2
    · by_cases hd : twiceMult (limitMap g) w= -1
      · have heq := hu w ⟨hw,he,hd⟩
        subst w
        filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with i hi _
        exact hi
      · filter_upwards [hD.eventually_ne hd] with i hi hw'
        exact (hi hw'.2).elim
    · have h2 : Tendsto (fun i => (ws i).2) atTop (𝓝 w.2) :=
        continuous_snd.continuousAt.tendsto.comp hlim
      filter_upwards [(hF.sub h2).eventually_ne (sub_ne_zero.mpr he)] with i hi hw'
      exact (hi (sub_eq_zero.mpr hw'.1)).elim

omit hp hn hc D in
/-- The calibrated construction supplies all the input hypotheses;
both conclusions concern the same limiting and signed families. -/
theorem exists_localized_neutral_family :
    ∃ (p : WienerCoeffs) (g : LanfordCertifiedPhaseGraph p) (G : ℝ→ℝ→ℝ) (c : ℝ),
      p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) ∧
      lanfordWeightedNewton p=p ∧ c<0 ∧ Nonempty (LanfordCertifiedNegativeFamily g G c) ∧
      ∃ z∈trialBox, neutralPoint (limitMap g) z ∧
        (∀ w∈trialBox, neutralPoint (limitMap g) w → w=z) ∧
        (∀ᶠ n in atTop, ∃ w∈trialBox, neutralPoint (flipReturn g G c n) w) ∧
        ∀ ε>0, ∀ᶠ n in atTop, ∀ w∈trialBox, neutralPoint (flipReturn g G c n) w → dist w z<ε := by
  obtain ⟨p,hp,hn,F,_,_,_,_,_,_,g,v,b,_,Φ,_,_,_,_,_,_,c,hc,⟨D⟩⟩ :=
    exists_lanford_certified_negative_family
  have hpb := Metric.ball_subset_closedBall hp
  obtain ⟨z,hz,hne,hfin,hlim⟩ := finite_neutral_localization g hpb hn hc D
  exact ⟨p,g,oddQuadraticConjugate F v Φ,c,hpb,hn,hc,⟨D⟩,z,hz,hne,
    fun w hw he => (unique_neutral_point_in_box g hpb hn).unique ⟨hw,he⟩ ⟨hz,hne⟩,
    hfin,hlim⟩

#print axioms exists_localized_neutral_family
#print axioms unique_neutral_point_in_box
#print axioms finite_neutral_localization
end
end FeigenbaumTangency.LanfordFlipBox
