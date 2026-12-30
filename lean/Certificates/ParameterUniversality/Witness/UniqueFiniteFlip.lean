import Witness.FiniteFlipSecants
import Witness.FiniteContactPositive

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

/-- The only neutral solution in the stated rectangle is an exact
two-cycle with a strictly positive multiplier derivative in the
increasing scaled time magnitude. -/
def UniqueFiniteFlip (U : ℝ→ℝ→ℝ) (A : ℝ→ℝ) : Prop :=
  let H := fun s => U (A s)
  ∃ s∈Ioo (14/100:ℝ) (16/100), ∃ x∈Ioo (commonLeft:ℝ) (commonRight:ℝ),
    minimalPeriod (H s) x=2 ∧ neutralPoint H (s,x) ∧ RegularFlip U (A s) x ∧
      ∀ z∈trialBox, neutralPoint H z → z=(s,x)

variable {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p)
    {G : ℝ→ℝ→ℝ} {c : ℝ} (hc : c<0) (D : LanfordCertifiedNegativeFamily g G c)
    (hLam : g.lam≤5)

include hp hn hc D hLam in
set_option maxHeartbeats 1200000 in
theorem unique_finite_flip :
    ∀ᶠ n in atTop, UniqueFiniteFlip (timeReturn G g.lam n) (g.trialAmplitude c) := by
  let A := g.trialAmplitude c
  have hm : StrictMonoOn A trialBand :=
    (g.trialAmplitude_extended hp hn hc).2.1.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  obtain ⟨C,_,hjet⟩ := actual_flip_jet_lifts g hp hn hc D
  filter_upwards [actual_finite_mark g hp hn hc D,finite_contact_positive g hp hn hc D hLam,
    actual_flip_image_pos g hp hn hc D,hjet] with n hmark hpos him hj
  let U := timeReturn G g.lam n
  let H := flipReturn g G c n
  obtain ⟨X,hX,hfix,hcont,_,_,s,hs,hneu⟩ := hmark
  let M := fun t => twiceMult H (t,X t)
  have hx (t : ℝ) (ht : t∈trialBand) : X t∈well := Ioo_subset_Icc_self (hfix t ht).1
  have hreg (t : ℝ) (ht : t∈trialBand) (he : M t= -1) : RegularFlip U (A t) (X t) := by
    obtain ⟨P,hP,_⟩ := hj t ht
    have hi : (t,X t)∈trialBox := ⟨ht,hx t ht⟩
    have hy := him (t,X t) hi
    have h := (hpos (t,X t) hi ⟨(hfix t ht).2.1,he⟩).2
    exact regular_flip_of_lift hP (well_sub _ (hx t ht)).1
      ⟨(by norm_num : (-1:ℝ)<0).trans hy.1,hy.2⟩ (hfix t ht).2.1 he h
  have hsec (t : ℝ) (ht : t∈Ioo (14/100:ℝ) (16/100)) (he : M t= -1) :
      ∀ᶠ u in 𝓝[≠] t, 0<slope M t u := by
    have hI : trialBand∈𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hA := (amplitude_local_slope g hp hn hc hLam ht).1
    exact (hreg t (Ioo_subset_Icc_self ht) he).positive_secants hI hA hm
      (hX.continuousAt hI) (fun u hu => (hfix u hu).2.1)
  have hsi : s∈trialBand := Ioo_subset_Icc_self hs
  have h2 : IsPeriodicPt (H s) 2 (X s) := (hfix s hsi).2.1
  have hmin : minimalPeriod (H s) (X s)=2 := by
    have hp' := h2.minimalPeriod_pos (by decide : 0<2)
    have hl := h2.minimalPeriod_le (by decide : 0<2)
    by_contra hn'
    have he : H s (X s)=X s := minimalPeriod_eq_one_iff_isFixedPt.mp (by omega)
    have hy : 0<H s (X s) := (him (s,X s) ⟨hsi,hx s hsi⟩).1
    exact (well_sub _ (hx s hsi)).2.not_ge (he ▸ hy.le)
  refine ⟨s,hs,X s,(hfix s hsi).1,hmin,⟨(hfix s hsi).2.1,hneu⟩,hreg s hsi hneu,?_⟩
  rintro ⟨t,y⟩ ht he
  have hti := (hpos (t,y) ht he).1
  have hey : y=X t := (hfix t ht.1).2.2 y ht.2 he.1
  subst y
  have hts := unique_positive_contact (M:=M) hcont hsec hti hs he.2 hneu
  change t=s at hts
  subst t
  rfl

#print axioms unique_finite_flip
end
end FeigenbaumTangency.LanfordFlipBox
