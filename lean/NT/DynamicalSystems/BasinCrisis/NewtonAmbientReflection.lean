import NT.DynamicalSystems.BasinCrisis.NewtonStripReflection
import NT.DynamicalSystems.BasinCrisis.NewtonAmbientSampling
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralDeckAmbient

namespace BasinCrisis

open Set Filter Function
open scoped Topology ComplexConjugate
noncomputable section

/-- The actual analytic perturbation is real when its tube and map
are preserved by coordinatewise complex conjugation. -/
structure NewtonAmbientReal (A : NewtonDeckAmbient) : Prop where
  tube : ∀ x ∈ A.tube, star x ∈ A.tube
  value : ∀ x ∈ A.tube, A.G (star x) = star (A.G x)

/-- The archived complex reference preserves the real slice, including
both physical parameter coordinates. -/
theorem complexLiteralReference_star (L δ ε η : ℝ) (x : NewtonParameterizedState) :
    complexLiteralReference L δ ε η (star x) = star (complexLiteralReference L δ ε η x) := by
  rcases x with ⟨⟨θ,u,z⟩,μ,ν⟩
  unfold complexLiteralReference complexReferenceRadial
  apply Prod.ext
  · change _ = conj (_ + _ + _ * (_ + _))
    simp only [map_add,map_mul,map_div₀,Complex.conj_ofNat,Complex.conj_ofReal,
      ← Complex.sin_conj,← Complex.cos_conj]
    rfl
  · apply Prod.ext
    · change _ = conj ((L:ℂ)*u)
      rw [map_mul,Complex.conj_ofReal]
      rfl
    · change _ = conj (_ - _ * _ + _ * (_ * (_ - _) - _))
      simp only [map_add,map_sub,map_mul,map_div₀,map_one,Complex.conj_ofNat,
        Complex.conj_ofReal,← Complex.sin_conj,← Complex.cos_conj]
      rfl

theorem literalReferenceDeckAmbient_real (L δ ε η : ℝ) (tube : Set NewtonParameterizedState)
    (ho : IsOpen tube) (hd : MapsTo (fun x => x+newtonAmbientDeck) tube tube)
    (hr : ∀ x ∈ tube, star x ∈ tube) :
    NewtonAmbientReal (literalReferenceDeckAmbient L δ ε η tube ho hd) :=
  ⟨hr, fun x _ => complexLiteralReference_star L δ ε η x⟩

theorem NewtonDeckAmbient.addPeriodic_real (A : NewtonDeckAmbient) (hA : NewtonAmbientReal A)
    (g : NewtonParameterizedState → NewtonFrameVec)
    (hg : AnalyticOnNhd ℂ g A.tube) (hPer : ∀ x ∈ A.tube, g (x+newtonAmbientDeck)=g x)
    (hReal : ∀ x ∈ A.tube, g (star x) = star (g x)) :
    NewtonAmbientReal (A.addPeriodic g hg hPer) := by
  refine ⟨hA.tube, fun x hx => ?_⟩
  change A.G (star x) + g (star x) = star (A.G x + g x)
  rw [hA.value x hx,hReal x hx,star_add]

private theorem ambient_fderiv_star_covariant
    {U : Set NewtonParameterizedState} (hU : IsOpen U)
    {g : NewtonParameterizedState → NewtonFrameVec}
    (hg : DifferentiableOn ℂ g U) (hs : ∀ x ∈ U, star x ∈ U)
    (hReal : ∀ x ∈ U, g (star x) = star (g x))
    {x : NewtonParameterizedState} (hx : x ∈ U) (v : NewtonParameterizedState) :
    fderiv ℂ g (star x) (star v) = star (fderiv ℂ g x v) := by
  have hd := (hg.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hz := (hg.differentiableAt (hU.mem_nhds (hs x hx))).hasFDerivAt
  have hp : (star ∘ g ∘ star) =ᶠ[𝓝 (star x)] g := by
    filter_upwards [hU.mem_nhds (hs x hx)] with y hy
    change star (g (star y)) = g y
    rw [hReal y hy,star_star]
  have he := (hd.star_star.congr_of_eventuallyEq hp.symm).unique hz
  have hv := congrArg (fun D : NewtonParameterizedState →L[ℂ] NewtonFrameVec => D (star v)) he
  change star (fderiv ℂ g x (star (star v))) = fderiv ℂ g (star x) (star v) at hv
  rw [star_star] at hv
  exact hv.symm

theorem NewtonDeckAmbient.first_star (A : NewtonDeckAmbient) (hA : NewtonAmbientReal A)
    {x : NewtonParameterizedState} (hx : x ∈ A.tube) (v : NewtonParameterizedState) :
    A.first (star x) (star v) = star (A.first x v) :=
  ambient_fderiv_star_covariant A.openTube A.analytic.differentiableOn hA.tube hA.value hx v

/-- Comparing a second derivative column needs only the corresponding
fixed real direction, not a star structure on the operator space. -/
theorem NewtonDeckAmbient.second_star_column (A : NewtonDeckAmbient) (hA : NewtonAmbientReal A)
    {x : NewtonParameterizedState} (hx : x ∈ A.tube) (v w : NewtonParameterizedState)
    (hw : star w = w) :
    A.second (star x) (star v) w = star (A.second x v w) := by
  let g := fun z => A.first z w
  have hdiff : DifferentiableOn ℂ g A.tube :=
    A.first_analytic.differentiableOn.clm_apply (differentiableOn_const w)
  have hg (y : NewtonParameterizedState) (hy : y ∈ A.tube) : g (star y) = star (g y) := by
    change A.first (star y) w = star (A.first y w)
    have he := A.first_star hA hy w
    rwa [hw] at he
  have hD (y : NewtonParameterizedState) (hy : y ∈ A.tube) (u : NewtonParameterizedState) :
      fderiv ℂ g y u = A.second y u w := by
    have hy' := (A.first_analytic.differentiableOn.differentiableAt (A.openTube.mem_nhds hy)).hasFDerivAt
    have he := (hy'.clm_apply (hasFDerivAt_const w y)).fderiv
    change fderiv ℂ g y u = _
    rw [he]
    simp only [ContinuousLinearMap.comp_zero,zero_add]
    rfl
  have h := ambient_fderiv_star_covariant A.openTube hdiff hA.tube hg hx v
  rwa [hD _ (hA.tube x hx),hD _ hx] at h

theorem newtonStripReal_extend {s : ℝ} {f : NewtonAnalytic s} (h : NewtonStripReal f) (z : ℂ) :
    stripExtend f.val (conj z) = conj (stripExtend f.val z) := by
  have hd : newtonReflect f = f := h
  have he := congrArg (fun q : NewtonAnalytic s => stripExtend q.val (conj z)) hd
  change stripExtend (newtonStripReflect f.val) (conj z) = _ at he
  rw [stripExtend_reflect,Function.comp_apply,Function.comp_apply,Complex.conj_conj] at he
  exact he.symm

def NewtonVectorReal {s : ℝ} (k : NewtonAnalyticVector s) : Prop :=
  NewtonStripReal k.1 ∧ NewtonStripReal k.2.1 ∧ NewtonStripReal k.2.2

theorem newtonLiftEmbedding_star {s : ℝ} {k : NewtonAnalyticVector s} (hk : NewtonVectorReal k)
    (z : ℂ) : newtonLiftEmbedding k (conj z) = star (newtonLiftEmbedding k z) := by
  change (conj z+stripExtend k.1.val (conj z),stripExtend k.2.1.val (conj z),
      stripExtend k.2.2.val (conj z)) =
    (conj (z+stripExtend k.1.val z),conj (stripExtend k.2.1.val z),conj (stripExtend k.2.2.val z))
  rw [newtonStripReal_extend hk.1,newtonStripReal_extend hk.2.1,newtonStripReal_extend hk.2.2,map_add]

theorem newtonLiftPath_star {s : ℝ} {k : NewtonAnalyticVector s} (hk : NewtonVectorReal k)
    {μ ν : ℂ} (hμ : conj μ = μ) (hν : conj ν = ν) (z : ℂ) :
    newtonLiftPath k μ ν (conj z) = star (newtonLiftPath k μ ν z) := by
  unfold newtonLiftPath
  rw [newtonLiftEmbedding_star hk]
  change (_,μ,ν) = (_,conj μ,conj ν)
  rw [hμ,hν]

theorem newtonSampleScalar_real {s C : ℝ} {f : ℂ → ℂ} (hf : NewtonStripSample s f C)
    (hr : ∀ z ∈ fourierStrip s, f (conj z) = conj (f z)) :
    NewtonStripReal (newtonSampleScalar hf) := by
  apply Subtype.ext
  ext z
  change conj (f (conj (z:ℂ))) = f z
  rw [hr _ z.property,Complex.conj_conj]

theorem newtonSampleVector_real {s C : ℝ} {f : ℂ → NewtonFrameVec}
    (hf : NewtonStripSample s f C)
    (hr : ∀ z ∈ fourierStrip s, f (conj z) = star (f z)) :
    NewtonVectorReal (newtonSampleVector hf) := by
  refine ⟨newtonSampleScalar_real _ ?_,newtonSampleScalar_real _ ?_,newtonSampleScalar_real _ ?_⟩
  · intro z hz
    exact congrArg Prod.fst (hr z hz)
  · intro z hz
    exact congrArg (fun v : NewtonFrameVec => v.2.1) (hr z hz)
  · intro z hz
    exact congrArg (fun v : NewtonFrameVec => v.2.2) (hr z hz)

theorem newton_real_first_column {R : ℝ} (A : NewtonDeckAmbient) (hA : NewtonAmbientReal A)
    {k : NewtonAnalyticVector R} (hk : NewtonVectorReal k) {μ ν : ℂ}
    (hμ : conj μ = μ) (hν : conj ν = ν)
    (hpath : MapsTo (newtonLiftPath k μ ν) (fourierStrip R) A.tube)
    (w : NewtonParameterizedState) (hw : star w = w) {B : ℝ}
    (hB : ∀ z ∈ fourierStrip R, ‖A.first (newtonLiftPath k μ ν z)‖ ≤ B) :
    NewtonVectorReal (newtonSampleVector (newtonFirstColumn_data A k μ ν hpath w hB)) := by
  apply newtonSampleVector_real
  intro z hz
  rw [newtonLiftPath_star hk hμ hν]
  have he := A.first_star hA (hpath hz) w
  rwa [hw] at he

theorem newton_real_second_column {R : ℝ} (A : NewtonDeckAmbient) (hA : NewtonAmbientReal A)
    {k : NewtonAnalyticVector R} (hk : NewtonVectorReal k) {μ ν : ℂ}
    (hμ : conj μ = μ) (hν : conj ν = ν)
    (hpath : MapsTo (newtonLiftPath k μ ν) (fourierStrip R) A.tube)
    (v w : NewtonParameterizedState) (hv : star v = v) (hw : star w = w) {B : ℝ}
    (hB : ∀ z ∈ fourierStrip R, ‖A.second (newtonLiftPath k μ ν z)‖ ≤ B) :
    NewtonVectorReal (newtonSampleVector (newtonSecondColumn_data A k μ ν hpath v w hB)) := by
  apply newtonSampleVector_real
  intro z hz
  rw [newtonLiftPath_star hk hμ hν]
  have he := A.second_star_column hA (hpath hz) v w hw
  rwa [hv] at he

#print axioms literalReferenceDeckAmbient_real
#print axioms NewtonDeckAmbient.addPeriodic_real
#print axioms NewtonDeckAmbient.first_star
#print axioms NewtonDeckAmbient.second_star_column
#print axioms newton_real_first_column
#print axioms newton_real_second_column

end
end BasinCrisis
