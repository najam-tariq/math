/- Shared bounded maximal-ergodic lemma from the local 1984 autonomous dossier. -/
import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace BasinCrisis

open Filter Function Set MeasureTheory
open scoped Topology

noncomputable section

variable {X : Type*} (F : X→X) (g : X→ℝ)

/-- Running maximum of zero and the prefix sums of the observation.
The recursion discards a nonpositive tail. -/
def orbitPrefixMax : ℕ→X→ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => max 0 (g x+orbitPrefixMax n (F x))

theorem orbitPrefixMax_nonneg (n : ℕ) (x : X) : 0≤orbitPrefixMax F g n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

theorem orbitPrefixMax_mono (x : X) : Monotone (fun n => orbitPrefixMax F g n x) := by
  have h (n : ℕ) : ∀ x, orbitPrefixMax F g n x≤orbitPrefixMax F g (n+1) x := by
    induction n with
    | zero => exact fun x => orbitPrefixMax_nonneg F g 1 x
    | succ n ih =>
      intro x
      change max 0 (g x+orbitPrefixMax F g n (F x))≤max 0 (g x+orbitPrefixMax F g (n+1) (F x))
      exact max_le_max le_rfl (add_le_add le_rfl (ih (F x)))
  exact monotone_nat_of_le_succ (fun n => h n x)

theorem birkhoffSum_le_orbitPrefixMax (n : ℕ) (x : X) :
    birkhoffSum F g n x≤orbitPrefixMax F g n x := by
  induction n generalizing x with
  | zero => simp [birkhoffSum,orbitPrefixMax]
  | succ n ih =>
    rw [birkhoffSum_succ',orbitPrefixMax]
    exact (add_le_add le_rfl (ih (F x))).trans (le_max_right _ _)

def orbitPrefixEvent (n : ℕ) : Set X := {x | 0<orbitPrefixMax F g n x}

theorem orbitPrefixEvent_mono : Monotone (orbitPrefixEvent F g) :=
  fun _ _ h _ hx => lt_of_lt_of_le hx (orbitPrefixMax_mono F g _ h)

/-- The pointwise inequality behind the maximal ergodic lemma. -/
theorem orbitPrefixMax_sub_le_indicator (n : ℕ) (x : X) :
    orbitPrefixMax F g n x-orbitPrefixMax F g n (F x)≤
      (orbitPrefixEvent F g n).indicator g x := by
  by_cases h : x∈orbitPrefixEvent F g n
  · rw [indicator_of_mem h]
    cases n with
    | zero =>
      exact (lt_irrefl (0:ℝ) h).elim
    | succ n =>
      have hpos : 0<g x+orbitPrefixMax F g n (F x) := by
        have h' : 0<max 0 (g x+orbitPrefixMax F g n (F x)) := h
        exact (lt_max_iff.mp h').resolve_left (lt_irrefl _)
      rw [show orbitPrefixMax F g (n+1) x =
        g x+orbitPrefixMax F g n (F x) from max_eq_right hpos.le]
      have he := orbitPrefixMax_mono F g (F x) (Nat.le_succ n)
      change orbitPrefixMax F g n (F x)≤orbitPrefixMax F g (n+1) (F x) at he
      linarith only [he]
  · rw [indicator_of_notMem h]
    have hzero : orbitPrefixMax F g n x=0 :=
      le_antisymm (le_of_not_gt h) (orbitPrefixMax_nonneg F g n x)
    rw [hzero,zero_sub]
    exact neg_nonpos.mpr (orbitPrefixMax_nonneg F g n (F x))

variable [MeasurableSpace X] {μ : Measure X}

theorem measurable_orbitPrefixMax (hF : Measurable F) (hg : Measurable g) (n : ℕ) :
    Measurable (orbitPrefixMax F g n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.max (hg.add (ih.comp hF))

theorem measurableSet_orbitPrefixEvent (hF : Measurable F) (hg : Measurable g) (n : ℕ) :
    MeasurableSet (orbitPrefixEvent F g n) :=
  measurableSet_lt measurable_const (measurable_orbitPrefixMax F g hF hg n)

theorem integrable_orbitPrefixMax (hF : MeasurePreserving F μ μ) (hg : Integrable g μ) (n : ℕ) :
    Integrable (orbitPrefixMax F g n) μ := by
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ n ih =>
    have h : Integrable (orbitPrefixMax F g n) (Measure.map F μ) := hF.map_eq.symm ▸ ih
    exact (integrable_zero _ _ _).sup (hg.add (h.comp_measurable hF.measurable))

/-- The finite maximal ergodic inequality for real integrable tests. -/
theorem orbitPrefixEvent_integral_nonneg (hF : MeasurePreserving F μ μ)
    (hgm : Measurable g) (hgi : Integrable g μ) (n : ℕ) :
    0≤∫ x in orbitPrefixEvent F g n, g x ∂μ := by
  let M := orbitPrefixMax F g n
  have hi : Integrable M μ := integrable_orbitPrefixMax F g hF hgi n
  have hi' : Integrable M (Measure.map F μ) := hF.map_eq.symm ▸ hi
  have hComp : Integrable (fun x => M (F x)) μ := hi'.comp_measurable hF.measurable
  have hInv : (∫ x, M (F x) ∂μ)=∫ x, M x ∂μ := by
    have h := integral_map hF.measurable.aemeasurable hi'.aestronglyMeasurable
    rwa [hF.map_eq,eq_comm] at h
  have hE := measurableSet_orbitPrefixEvent F g hF.measurable hgm n
  have hInst : Integrable ((orbitPrefixEvent F g n).indicator g) μ := hgi.indicator hE
  have h := integral_mono (hi.sub hComp) hInst (orbitPrefixMax_sub_le_indicator F g n)
  change (∫ x, M x-M (F x) ∂μ)≤∫ x, (orbitPrefixEvent F g n).indicator g x ∂μ at h
  rw [integral_sub hi hComp,integral_indicator hE] at h
  change (∫ x, M x ∂μ)-(∫ x, M (F x) ∂μ)≤_ at h
  rw [hInv,sub_self] at h
  exact h

/-- The maximal inequality on the set where some prefix sum is positive.
The increasing finite events converge pointwise, dominated by the original
integrable observation. -/
theorem orbitPrefixUnion_integral_nonneg (hF : MeasurePreserving F μ μ)
    (hgm : Measurable g) (hgi : Integrable g μ) :
    0≤∫ x in ⋃ n : ℕ, orbitPrefixEvent F g n, g x ∂μ := by
  let E := orbitPrefixEvent F g
  let U := ⋃ n : ℕ, E n
  have hE (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_orbitPrefixEvent F g hF.measurable hgm n
  have hU : MeasurableSet U := MeasurableSet.iUnion hE
  have hConv (x : X) : Tendsto (fun n : ℕ => (E n).indicator g x) atTop
      (𝓝 (U.indicator g x)) := by
    apply tendsto_const_nhds.congr'
    by_cases hx : x∈U
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      filter_upwards [eventually_ge_atTop n] with m hm
      rw [indicator_of_mem hx,indicator_of_mem (orbitPrefixEvent_mono F g hm hn)]
    · apply Eventually.of_forall
      intro n
      change U.indicator g x=(E n).indicator g x
      rw [indicator_of_notMem hx,indicator_of_notMem (fun h => hx (mem_iUnion.mpr ⟨n,h⟩))]
  have hLim := tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
    (fun n => (hgm.indicator (hE n)).aestronglyMeasurable) hgi.norm
    (fun n => Eventually.of_forall fun x => by
      by_cases hx : x∈E n
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx,norm_zero]; exact norm_nonneg _)
    (Eventually.of_forall hConv)
  have hPos : ∀ᶠ n in atTop, 0≤∫ x, (E n).indicator g x ∂μ := by
    apply Eventually.of_forall
    intro n
    rw [integral_indicator (hE n)]
    exact orbitPrefixEvent_integral_nonneg F g hF hgm hgi n
  rw [← integral_indicator hU]
  exact ge_of_tendsto hLim hPos

#print axioms orbitPrefixEvent_integral_nonneg
#print axioms orbitPrefixUnion_integral_nonneg

end
end BasinCrisis
