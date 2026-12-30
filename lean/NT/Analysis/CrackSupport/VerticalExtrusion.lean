import NT.Analysis.CrackSupport.OptimalCutLocalization
import NT.Analysis.CrackSupport.BumpCutExistence

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff

namespace MumfordShah
noncomputable section

theorem point_coord_zero (x y : ℝ) : coordCLM 0 (point x y)=x := rfl
theorem point_coord_one (x y : ℝ) : coordCLM 1 (point x y)=y := rfl

def verticalArc (x : ℝ) (hx : x ∈ Icc 0 1) : Arc where
  map := point x
  imageWithin := fun _ hy => ⟨hx,hy⟩
  continuous := (continuous_iff_continuousAt.mpr
    (fun y => (point_vertical_hasDerivAt x y).continuousAt)).continuousOn
  smoothInterior := by
    apply ContDiff.contDiffOn
    rw [show point x = fun y : ℝ => point x 0+y • point 0 1 from funext (point_vertical_affine x)]
    fun_prop
  regularInterior := by
    intro y _
    rw [(point_vertical_hasDerivAt x y).deriv]
    intro hz
    have he := congrArg (coordCLM 1) hz
    rw [point_coord_one,map_zero] at he
    exact one_ne_zero he
  injective := by
    intro a _ b _ he
    exact congrArg (coordCLM 1) he

def verticalCracks {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, c i ∈ Icc 0 1)
    (hInj : Function.Injective c) : CrackSystem where
  count := n
  arc i := verticalArc (c i) (hc i)
  isolated := ∅
  isolatedWithin := by simp
  isolatedMissInterior := by simp
  meetOnlyAtEndpoints := by
    intro i k hne
    rw [Set.disjoint_left]
    rintro z ⟨t,_,rfl⟩ ⟨s,_,he⟩
    exact hne (hInj ((congrArg (coordCLM 0) he).symm))

theorem verticalCracks_cut_iff {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, c i ∈ Icc 0 1)
    (hInj : Function.Injective c) {x y : ℝ} :
    point x y ∈ (verticalCracks c hc hInj).cut ↔
      x ∈ Ioo 0 1 ∧ y ∈ Ioo 0 1 ∧ x ∈ range c := by
  constructor
  · rintro ⟨⟨hx,hy⟩,hh⟩
    have h : point x y ∈ ⋃ i, point (c i) '' Icc (0:ℝ) 1 := by
      simpa only [verticalCracks,Finset.coe_empty,empty_union,verticalArc] using hh
    obtain ⟨i,t,_,he⟩ := mem_iUnion.mp h
    exact ⟨hx,hy,⟨i,congrArg (coordCLM 0) he⟩⟩
  · rintro ⟨hx,hy,⟨i,rfl⟩⟩
    exact ⟨⟨hx,hy⟩,Or.inr (mem_iUnion.mpr ⟨i,y,Ioo_subset_Icc_self hy,rfl⟩)⟩

theorem cutRefitValue_differentiableAt_off {μ : ℝ} (j n : ℕ)
    (c : Fin (n+1) → ℝ) (hc : Monotone c) {x : ℝ} (hx : x ∉ range c) :
    DifferentiableAt ℝ (cutRefitValue μ j n c) x := by
  by_cases hL : x<c 0
  · exact (cutRefitValue_left_derivative μ j n c hL).differentiableAt
  by_cases hR : c (Fin.last n)<x
  · exact (cutRefitValue_right_derivative μ j n c hc hR).differentiableAt
  have h₀ : c 0<x := lt_of_le_of_ne (le_of_not_gt hL) (fun he => hx ⟨0,he⟩)
  have h₁ : x<c (Fin.last n) := lt_of_le_of_ne (le_of_not_gt hR) (fun he => hx ⟨Fin.last _,he.symm⟩)
  cases n with
  | zero =>
    exact (not_lt_of_ge h₀.le h₁).elim
  | succ n =>
    obtain ⟨i,hi,hj⟩ := exists_adjacent_bracket c x hx h₀ h₁
    exact (cutRefitValue_middle_derivative μ j (n+1) c hc i ⟨hi,hj⟩).differentiableAt

theorem testCuts_closed_square {j n : ℕ} {c : Fin (n+1) → ℝ}
    (hIn : ∀ i, c i ∈ testInterval j) : ∀ i, c i ∈ Icc 0 1 :=
  fun i => Ioo_subset_Icc_self (testInterval_subset_square j (hIn i))

/-- The exact strip profile is an admissible ordinary planar fit with
finitely many vertical arcs, with no abstract graph or periodic crack
type replacing the physical cut set. -/
def verticalExtrusion (μ : ℝ) (j n : ℕ) (c : Fin (n+1) → ℝ)
    (hs : StrictMono c) (hIn : ∀ i, c i ∈ testInterval j) : AdmissiblePair where
  cracks := verticalCracks c (testCuts_closed_square hIn) hs.injective
  fit z := cutRefitValue μ j n c (coordCLM 0 z)
  differentiable z hz := by
    obtain ⟨⟨x,y⟩,rfl⟩ := pointEquiv.surjective z
    have h0 : x ∉ range c := fun h => hz.2 ((verticalCracks_cut_iff c
      (testCuts_closed_square hIn) hs.injective).mpr ⟨hz.1.1,hz.1.2,h⟩)
    exact ((cutRefitValue_differentiableAt_off (μ := μ) j n c hs.monotone h0).comp
      (point x y) (coordCLM 0).differentiableAt).differentiableWithinAt

@[simp] theorem verticalExtrusion_fit_point (μ : ℝ) (j n : ℕ) (c : Fin (n+1) → ℝ)
    (hs : StrictMono c) (hc : ∀ i, c i ∈ testInterval j) (x y : ℝ) :
    (verticalExtrusion μ j n c hs hc).fit (point x y) = cutRefitValue μ j n c x := rfl

theorem verticalExtrusion_horizontalCuts (μ : ℝ) (j n : ℕ) (c : Fin (n+1) → ℝ)
    (hs : StrictMono c) (hc : ∀ i, c i ∈ testInterval j) {y : ℝ} (hy : y ∈ Ioo 0 1) :
    (verticalExtrusion μ j n c hs hc).horizontalCuts j y=range c := by
  ext x
  change (x ∈ testInterval j ∧ point x y ∈ (verticalCracks c _ hs.injective).cut) ↔ x ∈ range c
  rw [verticalCracks_cut_iff]
  constructor
  · exact fun h => h.2.2.2
  · rintro ⟨i,rfl⟩
    exact ⟨hc i,testInterval_subset_square j (hc i),hy,mem_range_self i⟩

theorem verticalExtrusion_vertical_zero (μ : ℝ) (j n : ℕ) (c : Fin (n+1) → ℝ)
    (hs : StrictMono c) (hc : ∀ i, c i ∈ testInterval j) (z : Plane) :
    (verticalExtrusion μ j n c hs hc).verticalDerivative z=0 := by
  let P := verticalExtrusion μ j n c hs hc
  by_cases h : z ∈ unitSquare \ P.cracks.cut
  · obtain ⟨⟨x,y⟩,rfl⟩ := pointEquiv.surjective z
    have he := P.vertical_fit_hasDerivAt h
    change HasDerivAt (fun _ : ℝ => cutRefitValue μ j n c x) (P.verticalDerivative (point x y)) y at he
    exact he.unique (hasDerivAt_const _ _)
  · exact indicator_of_notMem h _

theorem vertical_unit_norm : ‖point 0 1‖ = 1 := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
  change Real.sqrt (‖(0:ℝ)‖^2+‖(1:ℝ)‖^2) = _
  simp

theorem verticalCracks_no_tilt {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, c i ∈ Icc 0 1)
    (hInj : Function.Injective c) (A : Set Plane) :
    (verticalCracks c hc hInj).patchTilt A 1 = 0 := by
  unfold CrackSystem.patchTilt
  have he (i : Fin n) (t : ℝ) : ((verticalCracks c hc hInj).arc i).projectionLoss 1 t=0 := by
    unfold Arc.projectionLoss
    change ENNReal.ofReal (‖deriv (point (c i)) t‖-|coordCLM 1 (deriv (point (c i)) t)|)=0
    rw [(point_vertical_hasDerivAt (c i) t).deriv,vertical_unit_norm,point_coord_one,abs_one,
      sub_self,ENNReal.ofReal_zero]
  simp only [he,lintegral_zero,tsum_zero]

theorem cutRefitValue_test_twist (μ : ℝ) (j n : ℕ) (c : Fin (n+1) → ℝ)
    (hc : Monotone c) (hIn : ∀ i, c i ∈ testInterval j) :
    FitHasTestTwist j (cutRefitValue μ j n c) := by
  let A := testLeft j
  let B := testRight j
  let T := testPeriod j
  let Δ := testTwist j
  let u := wrapRefit μ j (c (Fin.last n)) (c 0)
  have hAB : A+T=B := test_left_add_period j
  refine ⟨u.f B-Δ,u.f B,by ring,?_,?_⟩
  · have hC : Continuous (fun x : ℝ => u.f (x+T)-Δ) :=
      (u.continuous.comp (continuous_id.add continuous_const)).sub continuous_const
    have h := (hC.continuousAt (x := A)).tendsto
    change Tendsto (fun x => u.f (x+T)-Δ) (𝓝 A) (𝓝 (u.f (A+T)-Δ)) at h
    rw [hAB] at h
    refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
    have hn₀ : ∀ᶠ t in 𝓝 A, t < c 0 := Iio_mem_nhds (hIn 0).1
    have hn : ∀ᶠ t in 𝓝[Ioo A B] A, t < c 0 := nhdsWithin_le_nhds hn₀
    exact hn.mono fun t ht => (cutRefitValue_left μ j n c ht).symm
  · have h := (u.continuous.continuousAt (x := B)).tendsto
    refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
    have hn₀ : ∀ᶠ t in 𝓝 B, c (Fin.last n)<t := Ioi_mem_nhds (hIn (Fin.last n)).2
    have hn : ∀ᶠ t in 𝓝[Ioo A B] B, c (Fin.last n)<t := nhdsWithin_le_nhds hn₀
    exact hn.mono fun t ht => (cutRefitValue_right μ j n c hc ht).symm

#print axioms verticalCracks_cut_iff
#print axioms verticalExtrusion_horizontalCuts
#print axioms verticalCracks_no_tilt
#print axioms cutRefitValue_test_twist

end
end MumfordShah
