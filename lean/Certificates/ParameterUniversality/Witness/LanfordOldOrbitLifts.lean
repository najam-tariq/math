import Witness.UniqueFiniteFlip
import Witness.LanfordOldBranchContinuation
import Witness.LanfordFiniteNeutralOrbit
import Witness.LanfordNeutralScaleLift

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

theorem lift_two_in_critical_segment {G : ℝ→ℝ→ℝ} {t x : ℝ} {k : ℕ}
    (h0 : G t 0≠0) (hK : realReturnScale (G t) k≠0)
    (hx : x∈Icc (finiteNormalizedTimeReturn G k t 1) 0)
    (hper : minimalPeriod (finiteNormalizedTimeReturn G k t) x=2) :
    let y := realReturnScale (G t) k*x
    y∈uIcc 0 (realReturnScale (G t) (k+1)) ∧ minimalPeriod (G t) y=2^(k+1) := by
  let a := realReturnScale (G t) k
  let H := finiteNormalizedTimeReturn G k t
  let T := (G t)^[2^k]
  have hrel (z : ℝ) : T (a*z)=a*H z := finite_return_dilation h0 hK z
  have hit (m : ℕ) (z : ℝ) : (T^[m]) (a*z)=a*(H^[m]) z := by
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply',iterate_succ_apply',ih,hrel]
  have hn : a≠0 := hK
  have he : minimalPeriod T (a*x)=minimalPeriod H x := by
    apply minimalPeriod_eq_minimalPeriod_iff.mpr
    intro m
    change (T^[m]) (a*x)=a*x ↔ (H^[m]) x=x
    rw [hit,mul_right_inj' hn]
  obtain ⟨hleast,_⟩ := dyadic_pair_lifts_to_actual_period (f:=G t) k (he.trans hper)
  have hscale : realReturnScale (G t) (k+1)=a*H 1 := by
    rw [realReturnScale_succ,←hrel,mul_one]
  refine ⟨?_,hleast⟩
  change a*x∈uIcc 0 _
  rw [hscale,mem_uIcc]
  rcases le_total 0 a with h|h
  · exact Or.inr ⟨mul_le_mul_of_nonneg_left hx.1 h,mul_nonpos_of_nonneg_of_nonpos h hx.2⟩
  · exact Or.inl ⟨mul_nonneg_of_nonpos_of_nonpos h hx.2,mul_le_mul_of_nonpos_left hx.1 h⟩

theorem old_branch_signed {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p)
    {G : ℝ→ℝ→ℝ} {c : ℝ} (hc : c<0) (D : LanfordCertifiedNegativeFamily g G c) (hLam : g.lam≤5) :
    ∀ᶠ n in atTop, ∀ b∈lanfordTrialBracket, minimalPeriod (G (signedTime g c n b)) 0=2^(n+33) →
      let τ := signedTime g c n
      let I := Icc (14/100:ℝ) b
      ∃ u : ℝ→ℝ, ContinuousOn u I ∧ u b=0 ∧
        let y := fun s => realReturnScale (G (τ s)) (n+32)*u s
        (∀ s∈I, y s∈uIcc 0 (realReturnScale (G (τ s)) (n+33)) ∧
          minimalPeriod (G (τ s)) (y s)=2^(n+33)) ∧
        (∃ t∈Ioo (14/100:ℝ) (16/100), u t∈Ioo (commonLeft:ℝ) (commonRight:ℝ) ∧
          neutralPoint (flipReturn g G c n) (t,u t) ∧
          RegularFlip (timeReturn G g.lam n) (g.trialAmplitude c t) (u t)) ∧
        (∀ t∈trialBand, u t∈well →
          twiceMap (flipReturn g G c n) (t,u t)=u t ∧
          HasDerivAt ((G (τ t))^[2^(n+33)]) (twiceMult (flipReturn g G c n) (t,u t)) (y t)) ∧
        ∃ s∈Ico (14/100:ℝ) (16/100), s=14/100 ∧ u s∈Ioo (commonLeft:ℝ) (commonRight:ℝ) ∧
          ∃ μ : ℝ, μ< -1 ∧ HasDerivAt ((G (τ s))^[2^(n+33)]) μ (y s) := by
  obtain ⟨_,_,hE⟩ := old_branch_estimates g hp hn hc D
  filter_upwards [old_branch_from_center g hp hn hc D,actual_finite_neutral_and_repelling g hp hn hc D,hE,
    unique_finite_flip g hp hn hc D hLam,actual_flip_twice_regular g hp hn hc D]
    with n hU hN hEst hF hR
  intro b hb hPer τ I
  obtain ⟨u,hcont,hcenter,hh,hunique⟩ := hU b hb hPer
  refine ⟨u,hcont,hcenter,?_⟩
  have hNZ (s : ℝ) (hs : s∈longBand) :
      G (τ s) 0≠0 ∧ realReturnScale (G (τ s)) (n+32)≠0 :=
    raw_scale_ne_zero_of_finite_prefix (by omega) (fun j hj => ((hEst s hs).2.2.2.2 j hj).ne)
  constructor
  · intro s hs
    obtain ⟨h0,hk⟩ := hNZ s ⟨hs.1,hs.2.trans hb.2⟩
    exact lift_two_in_critical_segment h0 hk (hh s hs).1 (hh s hs).2
  constructor
  · obtain ⟨t,ht,x,hx,_,hne,hreg,_⟩ := hF
    have he := hunique t (Ioo_subset_Icc_self ht) x (Ioo_subset_Icc_self hx) hne.1
    subst x
    exact ⟨t,ht,hx,hne,hreg⟩
  constructor
  · intro t ht hx
    have hti : t∈I := ⟨ht.1,ht.2.trans ((by norm_num [lanfordDepth32Low] :
      (16:ℝ)/100≤lanfordDepth32Low).trans hb.1)⟩
    obtain ⟨h0,hk⟩ := hNZ t ⟨ht.1,hti.2.trans hb.2⟩
    have h2 := (hh t hti).2
    have hfix := isPeriodicPt_minimalPeriod (flipReturn g G c n t) (u t)
    rw [h2] at hfix
    exact ⟨hfix,(neutral_two_scale_lift h0 hk h2 (hR.2.2 t ht _ hx)).2⟩
  · obtain ⟨x,hx,μ,hμ,h2,hder⟩ := hN.2
    let s := (14/100:ℝ)
    have hs : s∈Ico (14/100:ℝ) (16/100) := ⟨le_rfl,by norm_num [s]⟩
    have hfix := isPeriodicPt_minimalPeriod (flipReturn g G c n s) x
    rw [h2] at hfix
    change ((flipReturn g G c n s)^[2]) x=x at hfix
    rw [iterate_succ_apply',iterate_one] at hfix
    have he := hunique s (Ico_subset_Icc_self hs) x (Ioo_subset_Icc_self hx) hfix
    obtain ⟨h0,hk⟩ := hNZ s ⟨hs.1,hs.2.le.trans (by norm_num [lanfordDepth32High])⟩
    refine ⟨s,hs,rfl,he ▸ hx,μ,hμ,?_⟩
    dsimp only
    rw [←he]
    exact (neutral_two_scale_lift h0 hk h2 hder).2

#print axioms lift_two_in_critical_segment
#print axioms old_branch_signed
end
end FeigenbaumTangency.LanfordFlipBox
