import NT.DynamicalSystems.BasinCrisis.NewtonGaugePerturbedAmbient
import NT.DynamicalSystems.BasinCrisis.NewtonReferenceSeed
import Mathlib.Topology.MetricSpace.Thickening

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function Filter Metric
open scoped Topology
noncomputable section

/-- The compact set of seed points with one lifted phase
representative. It includes the edges of the closed substrip. -/
def compactSeedRepresentatives (a : ℝ) (S : Set ℝ) : Set NewtonParameterizedState :=
  (fun p : ℂ×ℝ => newtonSeedInput p.2 p.1) ''
    ({z : ℂ | 0≤z.re ∧ z.re≤1 ∧ |z.im|≤a} ×ˢ S)

theorem compactSeedRepresentatives_compact (a : ℝ) {S : Set ℝ} (hS : IsCompact S) :
    IsCompact (compactSeedRepresentatives a S) := by
  let R : Set ℂ := {z | 0≤z.re ∧ z.re≤1 ∧ |z.im|≤a}
  have hR : IsClosed R := (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const))
  have hK : IsCompact R := (isCompact_closedBall (0:ℂ) (1+a)).of_isClosed_subset hR (by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans
      (add_le_add ((abs_of_nonneg hz.1).symm ▸ hz.2.1) hz.2.2))
  exact (hK.prod hS).image (by unfold newtonSeedInput newtonReferenceCircle; fun_prop)

private theorem seed_sub_int_deck (α : ℝ) (z : ℂ) (j : ℤ) :
    newtonSeedInput α (z-(j:ℂ))=newtonSeedInput α z-j • newtonAmbientDeck := by
  simp [newtonSeedInput,newtonReferenceCircle,newtonAmbientDeck,newtonTangentUnit,
    Prod.mk_sub_mk,Prod.smul_mk,zsmul_eq_mul]

/-- Restore arbitrary lifted phases from a fixed compact block. -/
theorem seed_balls_from_compact_representatives (U : Set NewtonParameterizedState)
    (hDeck : ∀ p, p+newtonAmbientDeck∈U ↔ p∈U)
    {a r : ℝ} {S : Set ℝ}
    (hRU : cthickening r (compactSeedRepresentatives a S) ⊆ U) :
    ∀ ν∈S, ∀ z : ℂ, |z.im|≤a → closedBall (newtonSeedInput ν z) r ⊆ U := by
  let K := compactSeedRepresentatives a S
  have hP : Periodic (fun p : NewtonParameterizedState => p∈U) newtonAmbientDeck :=
    fun p => propext (hDeck p)
  intro ν hν z hz x hx
  let j := ⌊z.re⌋
  let z₀ := z-(j:ℂ)
  have hzr : z₀.re=z.re-(j:ℝ) := by simp [z₀]
  have hzi : z₀.im=z.im := by simp [z₀]
  have hZ : newtonSeedInput ν z₀∈K := by
    refine ⟨(z₀,ν),⟨⟨?_,?_,?_⟩,hν⟩,rfl⟩
    · rw [hzr]; exact sub_nonneg.mpr (Int.floor_le _)
    · rw [hzr]; exact (sub_lt_iff_lt_add.mpr (by simpa only [add_comm] using Int.lt_floor_add_one z.re)).le
    · simpa only [hzi] using hz
  have hX : x-j • newtonAmbientDeck∈closedBall (newtonSeedInput ν z₀) r := by
    rw [show z₀=z-(j:ℂ) from rfl,seed_sub_int_deck,mem_closedBall,dist_eq_norm,sub_sub_sub_cancel_right]
    simpa only [mem_closedBall,dist_eq_norm] using hx
  have hxU := hRU (closedBall_subset_cthickening hZ r hX)
  have he := hP.sub_zsmul_eq (x:=x) j
  exact he ▸ hxU
/-- A single positive seed-ball radius follows from openness
and the two-sided lifted phase translation. Compactness is
used only on a fundamental rectangle, not on the entire strip. -/
theorem common_seed_balls_of_open_deck_tube (U : Set NewtonParameterizedState)
    (hU : IsOpen U) (hDeck : ∀ p, p+newtonAmbientDeck∈U ↔ p∈U)
    {a W : ℝ} (ha : a<W) {S : Set ℝ} (hS : IsCompact S)
    (hSeed : ∀ ν∈S, ∀ z∈fourierStrip W, newtonSeedInput ν z∈U) :
    ∃ r>0, ∀ ν∈S, ∀ z : ℂ, |z.im|≤a → closedBall (newtonSeedInput ν z) r ⊆ U := by
  let K := compactSeedRepresentatives a S
  have hK : IsCompact K := compactSeedRepresentatives_compact a hS
  have hKU : K⊆U := by
    rintro _ ⟨⟨z,ν⟩,h,rfl⟩
    exact hSeed ν h.2 z (h.1.2.2.trans_lt ha)
  obtain ⟨r,hr,hRU⟩ := hK.exists_cthickening_subset_open hU hKU
  exact ⟨r,hr,seed_balls_from_compact_representatives U hDeck hRU⟩

namespace NewtonGaugeCoordinates

variable {m δ : ℝ} (C : NewtonGaugeCoordinates m δ)

/-- Thickening the compact conjugate-reference image gives an
explicit positive tolerance for the original perturbation on
the compact input block. All these maps use the same chart. -/
theorem transport_domain_stable_on_compact (A₀ : NewtonDeckAmbient)
    {K : Set NewtonParameterizedState} (hK : IsCompact K) (hK₀ : K⊆(C.transport A₀).tube) :
    ∃ e>0, ∀ A : NewtonDeckAmbient,
      (∀ p∈K, complexReferenceGauge m δ p∈A.tube) →
      (∀ p∈K, ‖A.G (complexReferenceGauge m δ p)-A₀.G (complexReferenceGauge m δ p)‖≤e) →
      K⊆(C.transport A).tube := by
  let T := complexReferenceGauge m δ
  let Y := T '' C.source
  let Q := A₀.passiveLift ∘ T
  have hKm : ∀ p∈K, p∈C.transportTube A₀ := fun p hp => hK₀ hp
  have hQC : ContinuousOn Q K :=
    A₀.passiveLift_analytic.continuousOn.comp (C.phase_analytic.continuousOn.mono
      (fun p hp => (hKm p hp).1)) (fun p hp => (hKm p hp).2.1)
  have hY : Q '' K⊆Y := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hKm p hp).2.2
  obtain ⟨e,he,hImage⟩ := (hK.image_of_continuousOn hQC).exists_cthickening_subset_open C.open_image hY
  refine ⟨e,he,fun A hDom hClose p hp => ?_⟩
  refine ⟨(hKm p hp).1,hDom p hp,?_⟩
  apply hImage
  apply closedBall_subset_cthickening (mem_image_of_mem Q hp) e
  rw [mem_closedBall,dist_eq_norm]
  change ‖((A.G (T p),(T p).2):NewtonParameterizedState)-(A₀.G (T p),(T p).2)‖≤e
  simpa only [Prod.mk_sub_mk,Prod.norm_mk,sub_self,norm_zero,max_eq_left (norm_nonneg _)] using hClose p hp

/-- Uniform control of the conjugated values on a compact
input set from control of the original map's values at the
forward-coordinate image of that same set. -/
theorem transport_values_stable_on_compact (A₀ : NewtonDeckAmbient)
    {K : Set NewtonParameterizedState} (hK : IsCompact K) (hK₀ : K⊆(C.transport A₀).tube)
    (b : ℝ) (hb : 0<b) :
    ∃ e>0, ∀ A : NewtonDeckAmbient,
      (∀ p∈K, complexReferenceGauge m δ p∈A.tube) →
      (∀ p∈K, ‖A.G (complexReferenceGauge m δ p)-A₀.G (complexReferenceGauge m δ p)‖≤e) →
      K⊆(C.transport A).tube ∧
        ∀ p∈K, ‖(C.transport A).G p-(C.transport A₀).G p‖≤b := by
  let T := complexReferenceGauge m δ
  let Y := T '' C.source
  let Q := A₀.passiveLift ∘ T
  let K₀ := Q '' K
  have hKm (p) (hp : p∈K) : p∈C.transportTube A₀ := hK₀ hp
  have hQC : ContinuousOn Q K :=
    A₀.passiveLift_analytic.continuousOn.comp (C.phase_analytic.continuousOn.mono
      (fun p hp => (hKm p hp).1)) (fun p hp => (hKm p hp).2.1)
  have hKc : IsCompact K₀ := hK.image_of_continuousOn hQC
  have hY : K₀⊆Y := by rintro _ ⟨p,hp,rfl⟩; exact (hKm p hp).2.2
  obtain ⟨e₁,he₁,hY₁⟩ := hKc.exists_cthickening_subset_open C.open_image hY
  obtain ⟨e₂,he₂,hY₂⟩ := hKc.exists_isCompact_cthickening
  let e₀ := min e₁ e₂
  let K' := cthickening e₀ K₀
  have hK' : IsCompact K' := hY₂.of_isClosed_subset isClosed_cthickening
    (cthickening_mono (min_le_right _ _) _)
  have hK'Y : K'⊆Y := (cthickening_mono (min_le_left _ _) _).trans hY₁
  have hU := hK'.uniformContinuousOn_of_continuous
    (C.inverse_analytic.continuousOn.mono hK'Y)
  obtain ⟨d,hd,hD⟩ := Metric.uniformContinuousOn_iff.mp hU b hb
  let e := min e₀ (d/2)
  have he₀ : 0<e₀ := lt_min he₁ he₂
  refine ⟨e,lt_min he₀ (half_pos hd),fun A hDom hClose => ?_⟩
  let F := A.passiveLift ∘ T
  have hx (p) (hp : p∈K) : dist (F p) (Q p)≤e := by
    rw [dist_eq_norm]
    change ‖((A.G (T p),(T p).2):NewtonParameterizedState)-(A₀.G (T p),(T p).2)‖≤e
    simpa only [Prod.mk_sub_mk,Prod.norm_mk,sub_self,norm_zero,max_eq_left (norm_nonneg _)] using hClose p hp
  have hKpm (p) (hp : p∈K) : F p∈K' :=
    closedBall_subset_cthickening (mem_image_of_mem Q hp) e₀ ((hx p hp).trans (min_le_left _ _))
  refine ⟨fun p hp => ⟨(hKm p hp).1,hDom p hp,hK'Y (hKpm p hp)⟩,fun p hp => ?_⟩
  have hQp := self_subset_cthickening (δ:=e₀) K₀ (mem_image_of_mem Q hp)
  have hh := hD (F p) (hKpm p hp) (Q p) hQp ((hx p hp).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self hd)))
  rw [dist_eq_norm] at hh
  exact (norm_fst_le (C.inverse (F p)-C.inverse (Q p))).trans hh.le

/-- For every requested value error on the gauged seed balls,
a single compact block of the original lift and a positive
value tolerance suffice. The original and reference lifts
must preserve the two-sided lifted phase translation, and use
one chart. -/
theorem transport_stable_uniform_seed_balls (A₀ : NewtonDeckAmbient)
    (hDeck₀ : ∀ p, p+newtonAmbientDeck∈A₀.tube ↔ p∈A₀.tube)
    {a W : ℝ} (ha : a<W) {S : Set ℝ} (hS : IsCompact S)
    (hSeed : ∀ ν∈S, ∀ z∈fourierStrip W, newtonSeedInput ν z∈(C.transport A₀).tube) :
    ∃ r>0, ∃ K : Set NewtonParameterizedState, IsCompact K ∧ K⊆(C.transport A₀).tube ∧
      ∀ b>0, ∃ e>0, ∀ A : NewtonDeckAmbient,
        (∀ p, p+newtonAmbientDeck∈A.tube ↔ p∈A.tube) →
        (∀ p∈K, complexReferenceGauge m δ p∈A.tube) →
        (∀ p∈K, ‖A.G (complexReferenceGauge m δ p)-A₀.G (complexReferenceGauge m δ p)‖≤e) →
        ∀ ν∈S, ∀ z : ℂ, |z.im|≤a → ∀ p∈closedBall (newtonSeedInput ν z) r,
          p∈(C.transport A).tube ∧ p∈(C.transport A₀).tube ∧
            ‖(C.transport A).G p-(C.transport A₀).G p‖≤b := by
  let K₀ := compactSeedRepresentatives a S
  have hKc : IsCompact K₀ := compactSeedRepresentatives_compact a hS
  have hK₀ : K₀⊆(C.transport A₀).tube := by
    rintro _ ⟨⟨z,ν⟩,h,rfl⟩
    exact hSeed ν h.2 z (h.1.2.2.trans_lt ha)
  obtain ⟨r₁,h₁,hR₁⟩ := hKc.exists_cthickening_subset_open (C.transport A₀).openTube hK₀
  obtain ⟨r₂,h₂,hR₂⟩ := hKc.exists_isCompact_cthickening
  let r := min r₁ r₂
  let K := cthickening r K₀
  have hr : 0<r := lt_min h₁ h₂
  have hK : IsCompact K := hR₂.of_isClosed_subset isClosed_cthickening
    (cthickening_mono (min_le_right _ _) _)
  have hR : K⊆(C.transport A₀).tube := (cthickening_mono (min_le_left _ _) _).trans hR₁
  refine ⟨r,hr,K,hK,hR,fun b hb => ?_⟩
  obtain ⟨e,he,hE⟩ := C.transport_values_stable_on_compact A₀ hK hR b hb
  refine ⟨e,he,fun A hDeck hA hClose => ?_⟩
  obtain ⟨hK₁,hDiff⟩ := hE A hA hClose
  let B := C.transport A
  let B₀ := C.transport A₀
  let U := {p | p∈B.tube ∧ p∈B₀.tube ∧ ‖B.G p-B₀.G p‖≤b}
  have hD (p) : p+newtonAmbientDeck∈U ↔ p∈U := by
    change (p+newtonAmbientDeck∈B.tube ∧ p+newtonAmbientDeck∈B₀.tube ∧
      ‖B.G (p+newtonAmbientDeck)-B₀.G (p+newtonAmbientDeck)‖≤b) ↔
      p∈B.tube ∧ p∈B₀.tube ∧ ‖B.G p-B₀.G p‖≤b
    rw [C.transport_deck_iff hDeck,C.transport_deck_iff hDeck₀]
    constructor <;> rintro ⟨hp,hp₀,h⟩ <;> refine ⟨hp,hp₀,?_⟩
    · rwa [B.deckValue p hp,B₀.deckValue p hp₀,add_sub_add_right_eq_sub] at h
    · rwa [B.deckValue p hp,B₀.deckValue p hp₀,add_sub_add_right_eq_sub]
  exact seed_balls_from_compact_representatives U hD (fun p hp => ⟨hK₁ hp,hR hp,hDiff p hp⟩)

end NewtonGaugeCoordinates

#print axioms common_seed_balls_of_open_deck_tube
#print axioms NewtonGaugeCoordinates.transport_domain_stable_on_compact
#print axioms NewtonGaugeCoordinates.transport_values_stable_on_compact
#print axioms NewtonGaugeCoordinates.transport_stable_uniform_seed_balls

end
end CoupledNewtonData
end BasinCrisis
