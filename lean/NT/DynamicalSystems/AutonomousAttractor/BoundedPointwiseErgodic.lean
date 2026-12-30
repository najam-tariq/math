import NT.DynamicalSystems.AutonomousAttractor.ErgodicMaximalIntegral
import Mathlib.Dynamics.BirkhoffSum.NormedSpace
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Topology.Algebra.Order.LiminfLimsup

namespace AutonomousStrange

open Filter Function Set MeasureTheory
open scoped Topology BigOperators

noncomputable section

variable {X : Type*}

theorem real_birkhoffAverage_eq_div (F : X→X) (g : X→ℝ) (n : ℕ) (x : X) :
    birkhoffAverage ℝ F g n x=birkhoffSum F g n x/(n:ℝ) := by
  rw [birkhoffAverage,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem abs_birkhoffAverage_le (F : X→X) {g : X→ℝ} {A : ℝ}
    (hA : ∀ x, |g x|≤A) (x : X) (n : ℕ) :
    |birkhoffAverage ℝ F g n x|≤A := by
  by_cases hn : n=0
  · subst n
    rw [real_birkhoffAverage_eq_div,Nat.cast_zero,div_zero,abs_zero]
    exact (abs_nonneg _).trans (hA x)
  · have hN : 0<(n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [real_birkhoffAverage_eq_div,abs_div,abs_of_pos hN]
    apply (div_le_iff₀ hN).mpr
    unfold birkhoffSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range n, A := Finset.sum_le_sum (fun _ _ => hA _)
      _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]

/-- Bounded real sequences with asymptotically vanishing difference have
the same upper limit. We use the upper-limit characterization by eventual
strict inequalities, without extended-real conversions. -/
theorem limsup_eq_of_bounded_sub_tendsto_zero {u v : ℕ→ℝ} {A B : ℝ}
    (hu : ∀ n, |u n|≤A) (hv : ∀ n, |v n|≤B)
    (hd : Tendsto (fun n => u n-v n) atTop (𝓝 0)) :
    limsup u atTop=limsup v atTop := by
  have hle {U V : ℕ→ℝ} {M N : ℝ} (hU : ∀ n, |U n|≤M) (hV : ∀ n, |V n|≤N)
      (hD : Tendsto (fun n => U n-V n) atTop (𝓝 0)) :
      limsup U atTop≤limsup V atTop := by
    have hU' : IsCoboundedUnder (· ≤ ·) atTop U :=
      isCoboundedUnder_le_of_le _ (fun n => (abs_le.mp (hU n)).1)
    have hV' : IsBoundedUnder (· ≤ ·) atTop V :=
      isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (abs_le.mp (hV n)).2)
    apply le_of_forall_gt_imp_ge_of_dense
    intro a ha
    let δ := (a-limsup V atTop)/2
    have hδ : 0<δ := by dsimp [δ]; linarith
    have hb : limsup V atTop<limsup V atTop+δ := lt_add_of_pos_right _ hδ
    apply limsup_le_of_le hU'
    filter_upwards [eventually_lt_of_limsup_lt hb hV',hD.eventually (gt_mem_nhds hδ)] with n hn he
    change U n-V n<δ at he
    dsimp [δ] at hn he
    linarith only [hn,he]
  exact le_antisymm (hle hu hv hd) (hle hv hu (by simpa only [neg_sub,neg_zero] using hd.neg))

theorem birkhoffAverage_limsup_shift (F : X→X) {g : X→ℝ} {A : ℝ}
    (hA : ∀ x, |g x|≤A) (x : X) :
    limsup (fun n : ℕ => birkhoffAverage ℝ F g n (F x)) atTop=
      limsup (fun n : ℕ => birkhoffAverage ℝ F g n x) atTop := by
  apply limsup_eq_of_bounded_sub_tendsto_zero (abs_birkhoffAverage_le F hA (F x))
    (abs_birkhoffAverage_le F hA x)
  have hb : Bornology.IsBounded (range g) := by
    apply Metric.isBounded_range_iff.2
    refine ⟨2*A,fun y z => ?_⟩
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith only [hA y,hA z])
  exact tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hb F x

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem measurable_real_birkhoffAverage {F : X→X} {g : X→ℝ}
    (hF : Measurable F) (hg : Measurable g) (n : ℕ) :
    Measurable (birkhoffAverage ℝ F g n) := by
  have hSum : Measurable (fun x => ∑ j ∈ Finset.range n,g ((F^[j]) x)) :=
    Finset.measurable_sum _ (fun j _ => hg.comp (hF.iterate j))
  rw [show birkhoffAverage ℝ F g n = (fun x => birkhoffSum F g n x/(n:ℝ)) from
    funext (real_birkhoffAverage_eq_div F g n)]
  exact hSum.div_const _

omit [MeasurableSpace X] in
theorem birkhoffSum_sub_const_eq (F : X→X) (g : X→ℝ) (b : ℝ) {n : ℕ} (hn : 0<n)
    (x : X) : birkhoffSum F (fun y => g y-b) n x =
      (n:ℝ)*(birkhoffAverage ℝ F g n x-b) := by
  have hN : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  simp only [real_birkhoffAverage_eq_div,birkhoffSum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  field_simp

/-- Ergodicity makes the measurable upper average limit constant. The
maximal inequality applied just above the mean bounds that constant. -/
theorem birkhoffAverage_limsup_ae_le_integral_of_ergodic {F : X→X} (hF : Ergodic F μ)
    {g : X→ℝ} (hg : Measurable g) {A : ℝ} (hA : ∀ x, |g x|≤A) :
    ∀ᵐ x ∂μ, limsup (fun n : ℕ => birkhoffAverage ℝ F g n x) atTop≤∫ y, g y ∂μ := by
  let L (x : X) := limsup (fun n : ℕ => birkhoffAverage ℝ F g n x) atTop
  let m := ∫ y, g y ∂μ
  have hL : Measurable L := Measurable.limsup (measurable_real_birkhoffAverage hF.measurable hg)
  have hInv : L ∘ F = L := funext (birkhoffAverage_limsup_shift F hA)
  obtain ⟨k,hk⟩ := hF.toPreErgodic.ae_eq_const_of_ae_eq_comp hL hInv
  have hk' : k≤m := by
    by_contra! hbad
    let b := (m+k)/2
    have hmb : m<b := by dsimp [b]; linarith
    have hbk : b<k := by dsimp [b]; linarith
    let g' (x : X) := g x-b
    let U := ⋃ n : ℕ, orbitPrefixEvent F g' n
    have hi : Integrable g μ := (integrable_const A).mono' hg.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hA x)
    have hi' : Integrable g' μ := hi.sub (integrable_const b)
    have hgm : Measurable g' := hg.sub measurable_const
    have hGood : ∀ᵐ x ∂μ, x∈U := by
      filter_upwards [hk] with x hx
      have hx' : b<limsup (fun n : ℕ => birkhoffAverage ℝ F g n x) atTop := by
        change b<L x
        exact hx.symm ▸ hbk
      have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => birkhoffAverage ℝ F g n x) :=
        isCoboundedUnder_le_of_le _ (fun n => (abs_le.mp (abs_birkhoffAverage_le F hA x n)).1)
      obtain ⟨n,hn,hbn⟩ :=
        ((frequently_lt_of_lt_limsup hcob hx').and_eventually (eventually_gt_atTop (0:ℕ))).exists
      refine mem_iUnion.mpr ⟨n,?_⟩
      have hp : 0<birkhoffSum F g' n x := by
        rw [birkhoffSum_sub_const_eq F g b hbn x]
        exact mul_pos (Nat.cast_pos.mpr hbn) (sub_pos.mpr hn)
      exact hp.trans_le (birkhoffSum_le_orbitPrefixMax F g' n x)
    have hh := orbitPrefixUnion_integral_nonneg F g' hF.toMeasurePreserving hgm hi'
    change 0≤∫ x in U, g' x ∂μ at hh
    have hUm : MeasurableSet U := MeasurableSet.iUnion
      (measurableSet_orbitPrefixEvent F g' hF.measurable hgm)
    rw [← integral_indicator hUm] at hh
    have he : U.indicator g' =ᵐ[μ] g' := hGood.mono fun x hx => indicator_of_mem hx g'
    rw [integral_congr_ae he,show (∫ x, g' x ∂μ)=m-b by
      change (∫ x, g x-b ∂μ)=m-b
      rw [integral_sub hi (integrable_const b)]
      simp [m]] at hh
    linarith only [hh,hmb]
  filter_upwards [hk] with x hx
  change L x≤m
  exact hx.trans_le hk'

omit [MeasurableSpace X] in
theorem real_birkhoffAverage_neg (F : X→X) (g : X→ℝ) (n : ℕ) (x : X) :
    birkhoffAverage ℝ F (fun y => -g y) n x = - birkhoffAverage ℝ F g n x := by
  simp only [real_birkhoffAverage_eq_div,birkhoffSum,Finset.sum_neg_distrib,neg_div]

/-- Bounded measurable real observations of an ergodic probability
system converge almost everywhere to their integral. -/
theorem birkhoffAverage_ae_tendsto_integral_of_ergodic {F : X→X} (hF : Ergodic F μ)
    {g : X→ℝ} (hg : Measurable g) {A : ℝ} (hA : ∀ x, |g x|≤A) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => birkhoffAverage ℝ F g n x) atTop (𝓝 (∫ y, g y ∂μ)) := by
  have hp := birkhoffAverage_limsup_ae_le_integral_of_ergodic hF hg hA
  have hnB (x : X) : |-g x|≤A := by rw [abs_neg]; exact hA x
  have hn := birkhoffAverage_limsup_ae_le_integral_of_ergodic hF hg.neg hnB
  filter_upwards [hp,hn] with x hx hy
  simp only [real_birkhoffAverage_neg,integral_neg] at hy
  let m := ∫ y, g y ∂μ
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hup : limsup (fun n : ℕ => birkhoffAverage ℝ F g n x) atTop<m+ε :=
    hx.trans_lt (lt_add_of_pos_right _ hε)
  have hlow : limsup (fun n : ℕ => -birkhoffAverage ℝ F g n x) atTop < -m+ε :=
    hy.trans_lt (lt_add_of_pos_right _ hε)
  have hB : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => birkhoffAverage ℝ F g n x) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n =>
      (abs_le.mp (abs_birkhoffAverage_le F hA x n)).2)
  have hB' : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => -birkhoffAverage ℝ F g n x) :=
    isBoundedUnder_of_eventually_le (a := A) (Eventually.of_forall fun n => by
      linarith only [(abs_le.mp (abs_birkhoffAverage_le F hA x n)).1])
  filter_upwards [eventually_lt_of_limsup_lt hup hB,eventually_lt_of_limsup_lt hlow hB'] with n hn hn'
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hn'],by linarith only [hn]⟩

#print axioms birkhoffAverage_limsup_shift
#print axioms birkhoffAverage_ae_tendsto_integral_of_ergodic

end
end AutonomousStrange
