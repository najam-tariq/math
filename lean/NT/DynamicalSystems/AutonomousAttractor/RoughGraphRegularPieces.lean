import NT.DynamicalSystems.AutonomousAttractor.NowhereLipschitz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Dimension.Finite

namespace AutonomousStrange

open Set Filter Function MeasureTheory
open scoped Topology

noncomputable section

abbrev EuclideanPatch (d : ℕ) := Fin d→ℝ

def heightGraph {E : Type*} (h : E→ℝ) : Set (E×ℝ) := {z | z.2=h z.1}

theorem heightGraph_not_mem_nhds {E : Type*} [TopologicalSpace E] (h : E→ℝ) (z : E×ℝ) :
    heightGraph h∉𝓝 z := by
  intro hz
  let vertical (u : ℝ) := (z.1,u)
  have hv : Continuous vertical := continuous_const.prodMk continuous_id
  have hN : ({h z.1}:Set ℝ)∈𝓝 z.2 := by
    have h₁ : vertical ⁻¹' heightGraph h∈𝓝 z.2 := hv.continuousAt (show
      heightGraph h∈𝓝 (vertical z.2) from hz)
    exact h₁
  have hh := mem_interior_iff_mem_nhds.mpr hN
  simp only [interior_singleton,mem_empty_iff_false] at hh

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]

omit [FiniteDimensional ℝ E] in
/-- An invertible base projection of a regular graph patch yields a
locally Lipschitz height by the inverse function theorem. -/
theorem lipschitzNear_of_graph_patch_projection_bijective {h : E→ℝ}
    {f : D→E×ℝ} {U : Set D} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hGraph : MapsTo f U (heightGraph h)) {x : D} (hx : x∈U)
    (hBij : Bijective (fderiv ℝ (Prod.fst ∘ f) x)) : LipschitzNear h (f x).1 := by
  let g := Prod.fst ∘ f
  let k := Prod.snd ∘ f
  let A := fderiv ℝ g x
  have hg : ContDiffAt ℝ 1 g x := (contDiff_fst : ContDiff ℝ 1 (Prod.fst : E×ℝ→E)).contDiffAt.comp
    x (hf.contDiffAt (hU.mem_nhds hx))
  have hk : ContDiffAt ℝ 1 k x := (contDiff_snd : ContDiff ℝ 1 (Prod.snd : E×ℝ→ℝ)).contDiffAt.comp
    x (hf.contDiffAt (hU.mem_nhds hx))
  let e : D ≃L[ℝ] E := (LinearEquiv.ofBijective A.toLinearMap hBij).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt g (e : D→L[ℝ] E) x := hg.hasStrictFDerivAt (by norm_num)
  let inv := hd.localInverse g e x
  obtain ⟨K,S,hS,hLip⟩ := hd.to_localInverse.exists_lipschitzOnWith
  obtain ⟨L,V,hV,hkLip⟩ := (hk.hasStrictFDerivAt (by norm_num)).exists_lipschitzOnWith
  let N := {y | y∈S ∧ inv y∈V ∧ inv y∈U ∧ g (inv y)=y}
  have hN : N∈𝓝 (g x) := by
    have hInv := hd.localInverse_tendsto
    filter_upwards [hS, hInv.eventually hV,hInv.eventually (hU.mem_nhds hx),hd.eventually_right_inverse]
      with y hsy hvy huy hey
    exact ⟨hsy,hvy,huy,hey⟩
  have hEq (y : E) (hy : y∈N) : h y=k (inv y) := by
    have he : k (inv y)=h (g (inv y)) := hGraph hy.2.2.1
    rw [hy.2.2.2] at he
    exact he.symm
  refine ⟨L*K,N,hN,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy z hz
  rw [hEq y hy,hEq z hz]
  have h₁ := hkLip.dist_le_mul (inv y) hy.2.1 (inv z) hz.2.1
  have h₂ := hLip.dist_le_mul y hy.1 z hz.1
  exact h₁.trans (by
    rw [NNReal.coe_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂ L.coe_nonneg)

omit [FiniteDimensional ℝ E] in
/-- An invertible derivative of an ambient patch would put an open
neighborhood inside the graph, independently of the height regularity. -/
theorem not_bijective_of_graph_patch {h : E→ℝ} {f : D→E×ℝ} {U : Set D}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hGraph : MapsTo f U (heightGraph h)) {x : D} (hx : x∈U) :
    ¬ Bijective (fderiv ℝ f x) := by
  intro hBij
  let e : D ≃L[ℝ] (E×ℝ) := (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hBij).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt f (e : D→L[ℝ] (E×ℝ)) x :=
    (hf.contDiffAt (hU.mem_nhds hx)).hasStrictFDerivAt (by norm_num)
  apply heightGraph_not_mem_nhds h (f x)
  rw [← hd.map_nhds_eq_of_equiv]
  change f ⁻¹' heightGraph h∈𝓝 x
  exact mem_of_superset (hU.mem_nhds hx) hGraph

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Lower-dimensional differentiable images are ambient null. Pad
the domain via an injective linear map and extend the map along its
linear left inverse; its padded domain lies in a proper subspace. -/
theorem image_null_of_smaller_finrank {f : D→E} {U : Set D} (hf : DifferentiableOn ℝ f U)
    (hdim : Module.finrank ℝ D < Module.finrank ℝ E) : μ (f '' U)=0 := by
  let d := Module.finrank ℝ D
  let e₀ : D ≃ₗ[ℝ] (Fin d→ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [d])
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank (R := ℝ) (M := E) hdim.le
  let e : D→ₗ[ℝ] E := (Fintype.linearCombination ℝ v).comp e₀.toLinearMap
  have hi : Injective e :=
    (linearIndependent_iff_injective_fintypeLinearCombination.1 hv).comp e₀.injective
  obtain ⟨r,hr⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let re : E→L[ℝ] D := r.toContinuousLinearMap
  have hInv (x : D) : re (e x)=x := DFunLike.congr_fun hr x
  have hRe : DifferentiableOn ℝ (f ∘ re) (re ⁻¹' U) :=
    hf.comp re.differentiable.differentiableOn (mapsTo_preimage _ _)
  have hSubset : e '' U⊆re ⁻¹' U := by
    rintro _ ⟨x,hx,rfl⟩
    change re (e x)∈U
    rwa [hInv]
  have hRange : e.range≠⊤ := by
    intro he
    have hFin := LinearMap.finrank_range_of_inj hi
    rw [he,finrank_top] at hFin
    omega
  have hIncl : e '' U⊆(e.range : Set E) := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  have hNull : μ (e '' U)=0 := measure_mono_null hIncl (Measure.addHaar_submodule μ e.range hRange)
  have hImage := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    (hRe.mono hSubset) hNull
  rwa [← image_comp,show (f ∘ re) ∘ e=f from funext fun x => congrArg f (hInv x)] at hImage

/-- In equal dimension, the image of an open differentiable patch with
a noninjective derivative throughout is Lebesgue null. -/
theorem image_null_of_equal_finrank_rank_drop {f : D→E} {U : Set D} (hU : IsOpen U)
    (hf : DifferentiableOn ℝ f U) (hdim : Module.finrank ℝ D=Module.finrank ℝ E)
    (hRank : ∀ x∈U, ¬ Injective (fderiv ℝ f x)) : μ (f '' U)=0 := by
  let e : E ≃L[ℝ] D := (LinearEquiv.ofFinrankEq _ _ hdim.symm).toContinuousLinearEquiv
  let g : E→E := f ∘ e
  let W := e ⁻¹' U
  have hF (x : E) (hx : x∈W) : HasFDerivAt g ((fderiv ℝ f (e x)).comp e.toContinuousLinearMap) x :=
    ((hf (e x) hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt.comp x
      e.toContinuousLinearMap.hasFDerivAt
  have hDet (x : E) (hx : x∈W) :
      ((fderiv ℝ f (e x)).comp e.toContinuousLinearMap).det=0 := by
    rw [ContinuousLinearMap.det,LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro h
    have hi := LinearMap.ker_eq_bot.mp h
    apply hRank (e x) hx
    intro a b hab
    obtain ⟨a',rfl⟩ := e.surjective a
    obtain ⟨b',rfl⟩ := e.surjective b
    exact congrArg e (hi hab)
  have hZ := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (fun x hx => (hF x hx).hasFDerivWithinAt) hDet
  have he : g '' W=f '' U := by
    change (f ∘ (e : E→D)) '' (e ⁻¹' U)=f '' U
    rw [image_comp]
    congr 1
    exact image_preimage_eq U e.surjective
  rwa [he] at hZ

#print axioms lipschitzNear_of_graph_patch_projection_bijective
#print axioms image_null_of_smaller_finrank
#print axioms image_null_of_equal_finrank_rank_drop

end
end AutonomousStrange
