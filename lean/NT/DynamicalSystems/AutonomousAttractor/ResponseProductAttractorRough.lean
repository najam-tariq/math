import NT.DynamicalSystems.AutonomousAttractor.ResponseProductAttractorThin

namespace AutonomousStrange.BaseProjective

open Filter Function Set
open scoped Topology NNReal
noncomputable section

/-- Reduction of the two real base coordinates to the original projective torus. -/
def baseTorusCover (x : ℝ×ℝ) : Torus :=
  ((x.1:UnitAddCircle),(x.2:UnitAddCircle))

theorem baseTorusCover_openQuotient : IsOpenQuotientMap baseTorusCover := by
  have h : IsOpenQuotientMap (fun x : ℝ => (x:UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact h.prodMap h

theorem unitCircle_dist_eq_of_le_half {x y : ℝ} (h : dist x y≤1/2) :
    dist (x:UnitAddCircle) (y:UnitAddCircle)=dist x y := by
  rw [Real.dist_eq] at h ⊢
  have h' : dist (x:UnitAddCircle) (y:UnitAddCircle)=‖((x-y:ℝ):UnitAddCircle)‖ := by
    rw [dist_eq_norm,AddCircle.coe_sub]
  rw [h']
  apply (AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).2
  simpa only [abs_one] using h

theorem baseTorusCover_dist_eq_of_le_half {x y : ℝ×ℝ} (h : dist x y≤1/2) :
    dist (baseTorusCover x) (baseTorusCover y)=dist x y := by
  rw [Prod.dist_eq] at h
  change dist ((x.1:UnitAddCircle),(x.2:UnitAddCircle))
      ((y.1:UnitAddCircle),(y.2:UnitAddCircle))=dist x y
  rw [Prod.dist_eq,Prod.dist_eq,
    unitCircle_dist_eq_of_le_half (le_max_left _ _ |>.trans h),
    unitCircle_dist_eq_of_le_half (le_max_right _ _ |>.trans h)]

/-- A Lipschitz patch in real angular coordinates would give a patch
on the torus itself. This uses exact local equality of distances. -/
theorem baseTorusCover_lipschitzNear {f : Torus→ℝ} {x : ℝ×ℝ}
    (h : LipschitzNear (f ∘ baseTorusCover) x) : LipschitzNear f (baseTorusCover x) := by
  obtain ⟨L,U,hU,hL⟩ := h
  obtain ⟨O,hOU,hO,hx⟩ := mem_nhds_iff.mp hU
  let W := O ∩ Metric.ball x (1/4)
  have hW : IsOpen W := hO.inter Metric.isOpen_ball
  have hxW : x∈W := ⟨hx,Metric.mem_ball_self (by norm_num)⟩
  refine ⟨L,baseTorusCover '' W,
    (baseTorusCover_openQuotient.isOpenMap W hW).mem_nhds ⟨x,hxW,rfl⟩,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  have he : dist u v≤1/2 := by
    have hd := dist_triangle_right u v x
    have hu' := Metric.mem_ball.mp hu.2
    have hv' := Metric.mem_ball.mp hv.2
    linarith only [hd,hu',hv']
  rw [baseTorusCover_dist_eq_of_le_half he]
  exact hL.dist_le_mul u (hOU hu.1) v (hOU hv.1)

variable (p : Parameter) (i : SmoothResponseChoice)
local notation "ψ" => responseGraph (baseReturn p) (responseChoiceRho i) (responseChoiceOn i Prod.fst Prod.snd)

/-- The height function of the actual attractor in signed coordinates,
grouping the original two base coordinates and the two suspension coordinates. -/
def signedAttractorResponse (v : (ℝ×ℝ)×(ℝ×ℝ)) : ℝ := ψ (baseTorusCover v.1)

theorem productAttractor_mem_signed_response
    (β : ℝ) {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) {B : ℝ} (hB : 0≤B)
    (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) (q : VT) :
    roofToProduct p β i hQ c hB hPulse hR
      (signedProjection p β i hQ c (fun x => roof_mem_of_close hB (hR x)) q)
      ∈productAttractor p β i hQ c hB hPulse hR ↔
      q.1.2.2=signedAttractorResponse p i ((q.1.1.1,q.1.2.1),(q.1.1.2,q.2)) :=
  productAttractor_mem_signed_coordinates p β i hQ c hB hPulse hR q

/-- The exact response height has no local Lipschitz patch in the four
real base coordinates of a signed flow box, under the archived roughness
condition on the original torus response. -/
theorem signedAttractorResponse_nowhere_lipschitz
    (hRough : ∀ q, ¬ LipschitzNear ψ q) (v : (ℝ×ℝ)×(ℝ×ℝ)) :
    ¬ LipschitzNear (signedAttractorResponse p i) v := by
  rintro ⟨K,U,hU,hK⟩
  apply hRough (baseTorusCover v.1)
  apply baseTorusCover_lipschitzNear
  let emb (q : ℝ×ℝ) := (q,v.2)
  refine ⟨K,emb ⁻¹' U,?_ ,?_⟩
  · have hC : Continuous emb := continuous_id.prodMk continuous_const
    exact hC.continuousAt.preimage_mem_nhds hU
  · apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    have he := hK.dist_le_mul (emb a) ha (emb b) hb
    change dist (ψ (baseTorusCover a)) (ψ (baseTorusCover b))≤
      (K:ℝ)*dist (emb a) (emb b) at he
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at he
    exact he

#print axioms baseTorusCover_lipschitzNear
#print axioms productAttractor_mem_signed_response
#print axioms signedAttractorResponse_nowhere_lipschitz

end
end AutonomousStrange.BaseProjective
