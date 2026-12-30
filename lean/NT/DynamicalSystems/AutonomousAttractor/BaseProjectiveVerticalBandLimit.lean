import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveExpandingBandVisits

namespace AutonomousStrange.BaseProjective

open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section

/-- A common cluster point of the base coordinates gives a whole
vertical set in the closure when all its fibers are approximated
with a single error bound tending to zero. -/
theorem vertical_band_mem_closure_with_cluster {K : Set Torus} {E : Set UnitAddCircle}
    (center : ℕ→UnitAddCircle) (err : ℕ→ℝ) (hErr : Tendsto err atTop (𝓝 0))
    (hA : ∀ᶠ j in atTop, ∀ y∈E, ∃ z∈K, dist (center j,y) z ≤ err j) :
    ∃ (ζ : UnitAddCircle) (s : ℕ→ℕ), StrictMono s ∧ Tendsto (center ∘ s) atTop (𝓝 ζ) ∧
      ∀ y∈E, (ζ,y)∈closure K := by
  obtain ⟨ζ,s,hs,hζ⟩ := CompactSpace.tendsto_subseq center
  have hs' : Tendsto s atTop atTop := hs.tendsto_atTop
  refine ⟨ζ,s,hs,hζ,?_⟩
  intro y hy
  apply Metric.mem_closure_iff.2
  intro ε hε
  have ha : ∀ᶠ j in atTop, dist (center (s j)) ζ<ε/2 :=
    (Metric.tendsto_nhds.1 hζ) (ε/2) (half_pos hε)
  have hb : ∀ᶠ j in atTop, err (s j)<ε/2 :=
    (hErr.comp hs').eventually (gt_mem_nhds (half_pos hε))
  have hc := hs'.eventually hA
  obtain ⟨j,hja,hjb,hjc⟩ := (ha.and (hb.and hc)).exists
  obtain ⟨z,hz,hd⟩ := hjc y hy
  refine ⟨z,hz,?_⟩
  have hDis : dist (ζ,y) (center (s j),y)<ε/2 := by
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_comm]
    exact hja
  have htotal := dist_triangle (ζ,y) (center (s j),y) z
  linarith only [hDis,htotal,hd,hjb]

theorem vertical_band_mem_closure_of_approx {K : Set Torus} {E : Set UnitAddCircle}
    (center : ℕ→UnitAddCircle) (err : ℕ→ℝ) (hErr : Tendsto err atTop (𝓝 0))
    (hA : ∀ᶠ j in atTop, ∀ y∈E, ∃ z∈K, dist (center j,y) z ≤ err j) :
    ∃ ζ : UnitAddCircle, ∀ y∈E, (ζ,y)∈closure K := by
  obtain ⟨ζ,_,_,_,hζ⟩ := vertical_band_mem_closure_with_cluster center err hErr hA
  exact ⟨ζ,hζ⟩

def ScheduledLayer.pathBandMidpoint {b α σ : ℝ} {hb : 0<b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0)
    (path : (j : ℕ)→Fin (X.run P j).count) (τ : ℝ) (j : ℕ) : ℝ :=
  let arc := ((X.run P j).interval (path j)).state.history.motion.arcs
  (arc.left (false,false) τ+arc.right (false,false) τ)/2

def ScheduledLayer.pathBandCenter {b α σ : ℝ} {hb : 0<b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0)
    (path : (j : ℕ)→Fin (X.run P j).count) (τ : ℝ) (j : ℕ) : UnitAddCircle :=
  let p : Parameter := (α,scaleAnisotropy b hb,τ)
  phaseOrbit p (X.pathBandMidpoint P path τ j:UnitAddCircle) (((X.run P j).interval (path j)).state.next+1)

set_option maxHeartbeats 950000 in
/-- Forward orbits from the clean contracting starts have a whole
vertical expanding band in their closure. The small component
diameter gives a common base center for all the approximated
fiber values at every level. -/
theorem ScheduledLayer.path_vertical_band_with_cluster {b α σ : ℝ} {hb : 0<b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count)
    (hPath : ∀ j, τ∈((X.run P j).interval (path j)).carrier)
    (hNext : ∀ j, ((X.run P j).interval (path j)).state.IsChild
      ((X.run P (j+1)).interval (path (j+1))).state) :
    let p : Parameter := (α,scaleAnisotropy b hb,τ)
    ∀ᵐ ξ ∂(volume : Measure UnitAddCircle), ξ∉X.allBaseExclusions P path τ →
      ∀ x∈firstContracting b, ∃ (ζ : UnitAddCircle) (s : ℕ→ℕ),
        StrictMono s ∧ Tendsto (X.pathBandCenter P path τ ∘ s) atTop (𝓝 ζ) ∧
        ∀ y∈firstExpanding b, (ζ,y)∈closure (range fun k : ℕ => ((baseReturn p)^[k]) (ξ,x)) := by
  dsimp only
  let D (j : ℕ) := ((X.run P j).interval (path j)).state
  let p : Parameter := (α,scaleAnisotropy b hb,τ)
  let n (j : ℕ) := (D j).next
  let i : InitialArcLabel := (false,false)
  let u := X.pathBandMidpoint P path τ
  let cent := X.pathBandCenter P path τ
  let w (j : ℕ) : ℝ := secondBaseDiameter b (n j)
  let e (j : ℕ) : ℝ := (1/2+expandingHalfWidth b/2)*(b⁻¹)^(3*n j)
  have hN : Tendsto n atTop atTop := (X.path_limit_overlap P path hPath hNext).1
  have hHalf : Tendsto (fun j => n j/2) atTop atTop := by
    refine tendsto_atTop.2 fun m => ((tendsto_atTop.1 hN) (2*m)).mono ?_
    intro j hj
    change 2*m ≤ n j at hj
    omega
  have hThree : Tendsto (fun j => 3*n j) atTop atTop :=
    tendsto_atTop_mono (f := n) (fun _ => by omega) hN
  have hi : b⁻¹<1 := (inv_lt_one₀ hb).mpr (by have := P.base; linarith)
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hb.le) hi
  have hW : Tendsto w atTop (𝓝 0) := by
    simpa only [w,secondBaseDiameter,Function.comp_apply,mul_zero] using (hq.comp hHalf).const_mul (8/Real.pi)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e,Function.comp_apply,mul_zero] using (hq.comp hThree).const_mul (1/2+expandingHalfWidth b/2)
  have hErr : Tendsto (fun j => w j+e j) atTop (𝓝 0) := by simpa only [add_zero] using hW.add he
  filter_upwards [X.path_approaches_expanding_band P path hPath hNext] with ξ hξ hz x hx
  apply vertical_band_mem_closure_with_cluster cent (fun j => w j+e j) hErr
  filter_upwards [hξ hz x hx] with j hj y hy
  obtain ⟨v,hv,k,hk⟩ := hj i y hy
  let zz := ((baseReturn p)^[k]) (ξ,x)
  let target := backwardPhaseSeed p (n j) (v:UnitAddCircle) y
  let C := (D j).history.motion.arcs
  have hLU := (C.endpoints τ (hPath j) i).1
  have hu : u j∈Ioo (C.left i τ) (C.right i τ) := by
    change (C.left i τ+C.right i τ)/2∈Ioo (C.left i τ) (C.right i τ)
    constructor <;> linarith
  have hPiece {v : ℝ} (hv : v∈Ioo (C.left i τ) (C.right i τ)) :
      (v:UnitAddCircle)∈C.piece τ i :=
    (C.endpoints τ (hPath j) i).2.symm ▸ ⟨v,hv,rfl⟩
  have hw₀ : 0 ≤ w j := (secondBaseDiameter_pos b hb _).le
  have hd : dist (cent j,y) target ≤ w j := by
    rw [Prod.dist_eq]
    apply max_le
    · change dist ((u j:UnitAddCircle)+(n j+1) • (α:UnitAddCircle))
        ((v:UnitAddCircle)+(n j+1) • (α:UnitAddCircle)) ≤ w j
      rw [dist_add_right]
      exact C.width τ (hPath j) i _ (hPiece hu) _ (hPiece hv)
    · change dist y y ≤ w j
      rwa [dist_self]
  refine ⟨zz,⟨k,rfl⟩,?_⟩
  exact (dist_triangle _ target _).trans (add_le_add hd (by simpa only [dist_comm] using hk))

theorem ScheduledLayer.path_vertical_band_in_orbit_closure {b α σ : ℝ} {hb : 0<b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count)
    (hPath : ∀ j, τ∈((X.run P j).interval (path j)).carrier)
    (hNext : ∀ j, ((X.run P j).interval (path j)).state.IsChild
      ((X.run P (j+1)).interval (path (j+1))).state) :
    let p : Parameter := (α,scaleAnisotropy b hb,τ)
    ∀ᵐ ξ ∂(volume : Measure UnitAddCircle), ξ∉X.allBaseExclusions P path τ →
      ∀ x∈firstContracting b, ∃ ζ : UnitAddCircle, ∀ y∈firstExpanding b,
        (ζ,y)∈closure (range fun k : ℕ => ((baseReturn p)^[k]) (ξ,x)) := by
  filter_upwards [X.path_vertical_band_with_cluster P path hPath hNext] with ξ hξ hz x hx
  obtain ⟨ζ,_,_,_,hζ⟩ := hξ hz x hx
  exact ⟨ζ,hζ⟩

set_option maxHeartbeats 850000 in
/-- On a positive-measure set of the actual twists there are
forward orbit closures containing a full vertical expanding
band. This is a statement about the concrete return, not a
conditional assertion on whether the clean-start set is large. -/
theorem concrete_vertical_band_orbit_closures (σ : ℝ) (hσ : 0<σ) (M L : ℕ)
    (hM : 0<M) (hL : 512*(M+2) ≤ L+1) :
    ∃ B : ℝ, 256 ≤ B ∧ ∀ b≥B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb₀ : 0<b) (T : Set ℝ), MeasurableSet T ∧ 0<volume T ∧ T⊆initialTwistWindow ∧
        ∀ τ∈T, ∃ z : Torus, z.2∈firstContracting b ∧
          ∃ ζ : UnitAddCircle, ∀ y∈firstExpanding b,
            (ζ,y)∈closure (range fun k : ℕ => ((baseReturn (α,scaleAnisotropy b hb₀,τ))^[k]) z) := by
  obtain ⟨B,hB,h⟩ := concrete_large_clean_base σ hσ M L hM hL
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb₀,P,I,hMeas,hPos,hWin,hPath⟩ := h b hb α hα
  let X := ScheduledLayer.single I
  refine ⟨hb₀,⋂ j,(X.run P j).carrier,hMeas,hPos,hWin,?_⟩
  intro τ hτ
  obtain ⟨path,hCells,hNext,_,hClean⟩ := hPath τ hτ
  let E := X.allBaseExclusions P path τ
  let T := (E∪(fun θ : UnitAddCircle => θ+(α:UnitAddCircle)) ⁻¹' E)ᶜ
  have hT : 0<volume T := (by norm_num : (0:ℝ≥0∞)<ENNReal.ofReal (63/64:ℝ)).trans_le hClean
  have hBand := X.path_vertical_band_in_orbit_closure P path hCells hNext
  obtain ⟨ξ,hξ,hξBand⟩ := ((frequently_ae_mem_iff.2 hT.ne').and_eventually hBand).exists
  have hExc : ξ∉E := fun hx => hξ (Or.inl hx)
  let x : UnitAddCircle := ((1/2:ℝ):UnitAddCircle)
  have hx : x∈firstContracting b := interior_subset
    (firstContracting_half_interior b (by have := P.base; linarith))
  exact ⟨(ξ,x),hx,hξBand hExc x hx⟩

#print axioms vertical_band_mem_closure_of_approx
#print axioms vertical_band_mem_closure_with_cluster
#print axioms ScheduledLayer.path_vertical_band_with_cluster
#print axioms ScheduledLayer.path_vertical_band_in_orbit_closure
#print axioms concrete_vertical_band_orbit_closures

end
end AutonomousStrange.BaseProjective
