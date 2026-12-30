/- The scalar average identities reuse the local 1984 autonomous dossier. -/
import NT.DynamicalSystems.BasinCrisis.PlaqueMaximalIntegral
import Mathlib.Dynamics.BirkhoffSum.NormedSpace
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Topology.Algebra.Order.LiminfLimsup

namespace BasinCrisis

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

omit [MeasurableSpace X] in
theorem real_birkhoffAverage_neg (F : X→X) (g : X→ℝ) (n : ℕ) (x : X) :
    birkhoffAverage ℝ F (fun y => -g y) n x = - birkhoffAverage ℝ F g n x := by
  simp only [real_birkhoffAverage_eq_div,birkhoffSum,Finset.sum_neg_distrib,neg_div]

/-- The upper limit of the bounded scalar averages, before
conditioning on any invariant part of the system. -/
def plaqueUpperAverage (F : X→X) (g : X→ℝ) (x : X) : ℝ :=
  limsup (fun n : ℕ => birkhoffAverage ℝ F g n x) atTop

theorem plaqueUpperAverage_bounded (F : X→X) {g : X→ℝ} {A : ℝ}
    (hA : ∀ x, |g x|≤A) (x : X) : |plaqueUpperAverage F g x|≤A := by
  let u (n : ℕ) := birkhoffAverage ℝ F g n x
  have hl (n : ℕ) : -A≤u n := (abs_le.mp (abs_birkhoffAverage_le F hA x n)).1
  have hu (n : ℕ) : u n≤A := (abs_le.mp (abs_birkhoffAverage_le F hA x n)).2
  exact abs_le.mpr ⟨le_limsup_of_le (isBoundedUnder_of_eventually_le (Eventually.of_forall hu))
    (fun b hb => by obtain ⟨n,hn⟩ := hb.exists; exact (hl n).trans hn),
    limsup_le_of_le (isCoboundedUnder_le_of_le _ hl) (Eventually.of_forall hu)⟩

/-- The maximal inequality with a variable invariant threshold
bounds the integral of the upper average even on a nonergodic
system. -/
theorem integral_plaqueUpperAverage_le {F : X→X} (hF : MeasurePreserving F μ μ)
    {g : X→ℝ} (hg : Measurable g) {A : ℝ} (hA : ∀ x, |g x|≤A) :
    (∫ x, plaqueUpperAverage F g x ∂μ)≤∫ x, g x ∂μ := by
  let U := plaqueUpperAverage F g
  have hUm : Measurable U := Measurable.limsup (measurable_real_birkhoffAverage hF.measurable hg)
  have hUi : Integrable U μ := (integrable_const A).mono' hUm.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact plaqueUpperAverage_bounded F hA x)
  have hgi : Integrable g μ := (integrable_const A).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hA x)
  apply le_of_forall_pos_le_add
  intro ε hε
  let b := fun x => U x-ε
  let g' := fun x => g x-b x
  have hInv (x : X) : b (F x)=b x := by
    unfold b U plaqueUpperAverage
    rw [birkhoffAverage_limsup_shift F hA]
  have hInv' (j : ℕ) (x : X) : b ((F^[j]) x)=b x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', hInv, ih]
  let E := ⋃ n : ℕ, orbitPrefixEvent F g' n
  have hE : E=univ := by
    apply eq_univ_of_forall
    intro x
    have hb : b x < U x := by dsimp [b]; linarith only [hε]
    have h' : b x < limsup (fun n => birkhoffAverage ℝ F g n x) atTop := hb
    have hc := isCoboundedUnder_le_of_le atTop (fun n => (abs_le.mp (abs_birkhoffAverage_le F hA x n)).1)
    obtain ⟨n,hn,hn₀⟩ := ((frequently_lt_of_lt_limsup hc h').and_eventually (eventually_gt_atTop (0:ℕ))).exists
    refine mem_iUnion.mpr ⟨n,?_⟩
    have hs : birkhoffSum F g' n x=birkhoffSum F (fun y => g y-b x) n x := by
      unfold birkhoffSum g'
      exact Finset.sum_congr rfl (fun j _ => by rw [hInv'])
    have hp : 0 < birkhoffSum F g' n x := by
      rw [hs,birkhoffSum_sub_const_eq F g (b x) hn₀ x]
      exact mul_pos (Nat.cast_pos.mpr hn₀) (sub_pos.mpr hn)
    exact hp.trans_le (birkhoffSum_le_orbitPrefixMax F g' n x)
  have hbI : Integrable b μ := hUi.sub (integrable_const ε)
  have hbM : Measurable b := hUm.sub measurable_const
  have hM := orbitPrefixUnion_integral_nonneg F g' hF (hg.sub hbM) (hgi.sub hbI)
  change 0≤∫ x in E, g' x ∂μ at hM
  rw [hE,Measure.restrict_univ] at hM
  change 0≤∫ x, g x-b x ∂μ at hM
  rw [integral_sub hgi hbI] at hM
  have he : (∫ x, b x ∂μ)=(∫ x, U x ∂μ)-ε := by
    rw [integral_sub hUi (integrable_const ε)]
    simp
  rw [he] at hM
  linarith only [hM]

/-- Pointwise convergence for bounded real observations of an
invariant probability, without an ergodicity assumption. The
upper-limit function is an everywhere invariant representative. -/
theorem plaque_birkhoff_ae_tendsto {F : X→X} (hF : MeasurePreserving F μ μ)
    {g : X→ℝ} (hg : Measurable g) {A : ℝ} (hA : ∀ x, |g x|≤A) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => birkhoffAverage ℝ F g n x) atTop (𝓝 (plaqueUpperAverage F g x)) := by
  let U := plaqueUpperAverage F g
  let V := plaqueUpperAverage F (fun x => -g x)
  have hA' (x : X) : |-g x|≤A := by simpa only [abs_neg] using hA x
  have hu := integral_plaqueUpperAverage_le hF hg hA
  have hv := integral_plaqueUpperAverage_le hF hg.neg hA'
  rw [integral_neg] at hv
  have hUi : Integrable U μ := (integrable_const A).mono'
    (Measurable.limsup (measurable_real_birkhoffAverage hF.measurable hg)).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact plaqueUpperAverage_bounded F hA x)
  have hVi : Integrable V μ := (integrable_const A).mono'
    (Measurable.limsup (measurable_real_birkhoffAverage hF.measurable hg.neg)).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact plaqueUpperAverage_bounded F hA' x)
  have hNonneg (x : X) : 0≤U x+V x := by
    by_contra! hn
    let d := -(U x+V x)/3
    have hd : 0 < d := by dsimp [d]; linarith only [hn]
    have hU := eventually_lt_of_limsup_lt (show U x<U x+d by linarith only [hd])
      (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (abs_le.mp (abs_birkhoffAverage_le F hA x n)).2))
    have hV := eventually_lt_of_limsup_lt (show V x<V x+d by linarith only [hd])
      (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (abs_le.mp (abs_birkhoffAverage_le F hA' x n)).2))
    obtain ⟨n,hn₁,hn₂⟩ := (hU.and hV).exists
    rw [real_birkhoffAverage_neg] at hn₂
    dsimp [d] at hn₁ hn₂
    linarith only [hn,hn₁,hn₂]
  have hSumI : (∫ x, (U+V) x ∂μ)=0 := by
    refine le_antisymm ?_ (integral_nonneg hNonneg)
    change (∫ x, U x+V x ∂μ)≤0
    rw [integral_add hUi hVi]
    linarith only [hu,hv]
  have hZ := (integral_eq_zero_iff_of_nonneg hNonneg (hUi.add hVi)).mp hSumI
  filter_upwards [hZ] with x hx
  change U x+V x=0 at hx
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hU := eventually_lt_of_limsup_lt (show U x<U x+ε by linarith only [hε])
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (abs_le.mp (abs_birkhoffAverage_le F hA x n)).2))
  have hV := eventually_lt_of_limsup_lt (show V x<V x+ε by linarith only [hε])
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (abs_le.mp (abs_birkhoffAverage_le F hA' x n)).2))
  filter_upwards [hU,hV] with n hn₁ hn₂
  rw [real_birkhoffAverage_neg] at hn₂
  change dist (birkhoffAverage ℝ F g n x) (U x)<ε
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hn₂,hx],by linarith only [hn₁]⟩

#print axioms integral_plaqueUpperAverage_le
#print axioms plaque_birkhoff_ae_tendsto

end
end BasinCrisis
