import Mathlib

open Set Filter Topology

namespace FGEnds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A local flattening of a smooth embedded submanifold in a real
coordinate chart, retaining only the derivatives needed at the point. -/
structure EmbeddedAt (S : Set V) (y : V) where
  flatten : V → V
  lift : V → V
  plane : Submodule ℝ V
  plane_closed : IsClosed (plane : Set V)
  flatten_diff : DifferentiableAt ℝ flatten y
  lift_diff : DifferentiableAt ℝ lift (flatten y)
  lift_center : lift (flatten y) = y
  local_inverse : ∀ᶠ z in 𝓝 y, lift (flatten z) = z
  into_plane : ∀ᶠ z in 𝓝 y, z ∈ S → flatten z - flatten y ∈ plane
  out_of_plane : ∀ᶠ z in 𝓝 (flatten y), z - flatten y ∈ plane → lift z ∈ S

def Realized (S : Set V) (y v : V) : Prop :=
  ∃ a : ℝ → V, a 0 = y ∧ HasDerivAt a v 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), a t ∈ S

theorem closed_plane_limit {P : Submodule ℝ V} (hc : IsClosed (P : Set V))
    {a : ℝ → V} {v : V} (h : HasDerivAt a v 0)
    (hp : ∀ᶠ t in 𝓝 (0 : ℝ), a t - a 0 ∈ P) : v ∈ P := by
  apply hc.mem_of_tendsto h.tendsto_slope
  filter_upwards [hp.filter_mono nhdsWithin_le_nhds] with t ht
  rw [slope_def_module]
  exact P.smul_mem _ ht

theorem EmbeddedAt.tangent_data {S : Set V} {y v : V}
    (H : EmbeddedAt S y) (h : Realized S y v) :
    fderiv ℝ H.flatten y v ∈ H.plane ∧
    fderiv ℝ H.lift (H.flatten y) (fderiv ℝ H.flatten y v) = v := by
  obtain ⟨a,ha,hd,hm⟩ := h
  have hfa := H.flatten_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd ha.symm
  have h0 : (fun t => H.flatten (a t)) 0 = H.flatten y := congrArg H.flatten ha
  have hpn : ∀ᶠ t in 𝓝 (0 : ℝ), H.flatten (a t) - H.flatten (a 0) ∈ H.plane := by
    have ht := hd.continuousAt.tendsto
    rw [ha] at ht
    filter_upwards [ht.eventually H.into_plane, hm] with t ht hm
    exact ha ▸ ht hm
  refine ⟨closed_plane_limit H.plane_closed hfa hpn,?_⟩
  have hl := H.lift_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hfa h0.symm
  have he : a =ᶠ[𝓝 0] (fun t => H.lift (H.flatten (a t))) := by
    have ht := hd.continuousAt.tendsto
    rw [ha] at ht
    filter_upwards [ht.eventually H.local_inverse] with t ht using ht.symm
  exact (hl.congr_of_eventuallyEq he).unique hd

theorem EmbeddedAt.realized_add {S : Set V} {y v w : V}
    (H : EmbeddedAt S y)
    (hv : Realized S y v) (hw : Realized S y w) :
    Realized S y (v+w) := by
  obtain ⟨hv1,hv2⟩ := H.tangent_data hv
  obtain ⟨hw1,hw2⟩ := H.tangent_data hw
  let L := fderiv ℝ H.flatten y
  let K := fderiv ℝ H.lift (H.flatten y)
  let u := L v + L w
  let line : ℝ → V := fun t => H.flatten y + t • u
  have hline0 : line 0 = H.flatten y := by simp [line]
  have hline : HasDerivAt line u 0 := by
    simpa only [line,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add (H.flatten y)
  have hl := H.lift_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hline0.symm
  change HasDerivAt (fun t => H.lift (line t)) (K u) 0 at hl
  have hu : K u = v+w := by
    change K (L v + L w) = _
    rw [map_add,hv2,hw2]
  refine ⟨fun t => H.lift (line t), (congrArg H.lift hline0).trans H.lift_center, hu ▸ hl,?_⟩
  have ht := hline.continuousAt.tendsto
  rw [hline0] at ht
  filter_upwards [ht.eventually H.out_of_plane] with t ht
  apply ht
  change H.flatten y + t • u - H.flatten y ∈ H.plane
  rw [add_sub_cancel_left]
  exact H.plane.smul_mem _ (H.plane.add_mem hv1 hw1)

#print axioms EmbeddedAt.realized_add

end FGEnds
