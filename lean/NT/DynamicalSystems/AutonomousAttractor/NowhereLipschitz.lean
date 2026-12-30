import NT.DynamicalSystems.AutonomousAttractor.ForwardLimit

namespace AutonomousStrange

open Set Filter Function
open scoped Topology NNReal

def LipschitzNear {X : Type*} [MetricSpace X] (g : X→ℝ) (z : X) : Prop :=
  ∃ K : ℝ≥0, ∃ t ∈ 𝓝 z, LipschitzOnWith K g t

/-- A local Lipschitz patch pulls back under a Lipschitz base and response.
Forward minimality then propagates the patch to the whole base. -/
theorem nowhere_lipschitz_of_minimal {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X→X} (hmin : ForwardMinimal F)
    {K J : ℝ≥0} (hF : LipschitzWith K F) {g h : X→ℝ} (hh : LipschitzWith J h)
    {ρ : ℝ} (hρ : 0<ρ) (heq : ∀ z, g (F z)=ρ*g z+h z)
    (hnon : ¬∃ L : ℝ≥0, LipschitzWith L g) :
    ∀ z, ¬LipschitzNear g z := by
  let U : Set X := {z | LipschitzNear g z}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨L,t,ht,htL⟩
    obtain ⟨v,hvt,hv,hz⟩ := mem_nhds_iff.mp ht
    exact mem_of_superset (hv.mem_nhds hz) fun y hy =>
      ⟨L,v,hv.mem_nhds hy,htL.mono hvt⟩
  have hpull (z : X) (hz : F z ∈ U) : z∈U := by
    obtain ⟨L,t,ht,htL⟩ := hz
    let C : ℝ≥0 := ⟨(L*K+J)/ρ,div_nonneg (by positivity) hρ.le⟩
    refine ⟨C,F ⁻¹' t,hF.continuous.continuousAt.preimage_mem_nhds ht,?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h₁ := htL.dist_le_mul (F x) (show F x∈t from hx) (F y) (show F y∈t from hy)
    have h₂ := mul_le_mul_of_nonneg_left (hF.dist_le_mul x y) L.coe_nonneg
    have h₃ := hh.dist_le_mul x y
    have h₄ : ρ*(g x-g y)=(g (F x)-g (F y))-(h x-h y) := by rw [heq x,heq y]; ring
    have h₅ : ρ*|g x-g y| ≤ ((L:ℝ)*(K:ℝ)+(J:ℝ))*dist x y := by
      rw [← abs_of_pos hρ,← abs_mul,h₄]
      have htri := abs_sub (g (F x)-g (F y)) (h x-h y)
      rw [Real.dist_eq] at h₁ h₃
      exact htri.trans (by nlinarith only [h₁,h₂,h₃])
    rw [Real.dist_eq]
    change |g x-g y|≤(((L:ℝ)*(K:ℝ)+(J:ℝ))/ρ)*dist x y
    rw [div_mul_eq_mul_div,le_div_iff₀ hρ]
    simpa only [mul_comm |g x-g y| ρ] using h₅
  have hprop (z : X) (n : ℕ) (hn : (F^[n]) z ∈ U) : z∈U := by
    induction n with
    | zero => exact hn
    | succ n ih =>
      rw [iterate_succ_apply'] at hn
      exact ih (hpull _ hn)
  intro a ha
  apply hnon
  have hlocal : LocallyLipschitz g := by
    intro z
    have hae : a ∈ closure (range fun n : ℕ => (F^[n]) z) := hmin z a
    obtain ⟨w,hw,⟨n,rfl⟩⟩ :=
      (mem_closure_iff_nhds.mp hae) U (hU.mem_nhds ha)
    exact hprop z n hw
  obtain ⟨L,hL⟩ := hlocal.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (s:=univ) isCompact_univ
  exact ⟨L,lipschitzOnWith_univ.mp hL⟩

#print axioms nowhere_lipschitz_of_minimal

end AutonomousStrange
