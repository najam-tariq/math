import NT.DynamicalSystems.BasinCrisis.NewtonGaugeUniformMeshInput
import NT.DynamicalSystems.BasinCrisis.NewtonVariableRoomMesh
import NT.DynamicalSystems.BasinCrisis.NewtonCompactPhysicalAngleFamily
import NT.DynamicalSystems.BasinCrisis.NewtonGaugeTransportLimit

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section

/-- With the pivot threshold already chosen, take the three
remaining seed residual estimates from one positive value
tolerance. Only openness of finitely many scalar inequalities
at zero is used. -/
private theorem choose_common_seed_amplitude
    {R ρ C D b σ₀ g : ℝ} (_hR : 0 < R) (hσ₀ : 0 < σ₀)
    (hρ : C*D < ρ) (hb : C*D < b) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧
      let σ := e*max 1 (6/R)
      let σ₂ := e*(6/R)^2
      σ ≤ σ₀ ∧ σ+C*D ≤ ρ ∧ σ₂+C*D ≤ b ∧ 3*σ₂+σ/g/2 ≤ 2*σ₀ := by
  let σ (e : ℝ) := e*max 1 (6/R)
  let σ₂ (e : ℝ) := e*(6/R)^2
  let U : Set ℝ := {e | σ e < σ₀} ∩ {e | σ e+C*D < ρ} ∩ {e | σ₂ e+C*D < b} ∩
    {e | 3*σ₂ e+σ e/g/2 < 2*σ₀}
  have hU : IsOpen U := by
    have h₀ : IsOpen {e : ℝ | σ e < σ₀} := isOpen_lt (by unfold σ; fun_prop) continuous_const
    have h₁ : IsOpen {e : ℝ | σ e+C*D < ρ} := isOpen_lt (by unfold σ; fun_prop) continuous_const
    have h₂ : IsOpen {e : ℝ | σ₂ e+C*D < b} := isOpen_lt (by unfold σ₂; fun_prop) continuous_const
    have h₃ : IsOpen {e : ℝ | 3*σ₂ e+σ e/g/2 < 2*σ₀} :=
      isOpen_lt (by unfold σ σ₂; fun_prop) continuous_const
    exact ((h₀.inter h₁).inter h₂).inter h₃
  have h0 : (0:ℝ)∈U := by
    have hm : 0 < 2*σ₀ := by positivity
    exact ⟨⟨⟨by simpa [σ] using hσ₀,by simpa [σ] using hρ⟩,
      by simpa [σ₂] using hb⟩,by simpa [σ,σ₂] using hm⟩
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let e := min 1 (r/2)
  have he : 0 < e := lt_min zero_lt_one (half_pos hr)
  have he' : e∈ball (0:ℝ) r := by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos he]
    exact (min_le_right _ _).trans_lt (half_lt_self hr)
  have hh := hBall he'
  exact ⟨e,he,min_le_left _ _,hh.1.1.1.le,hh.1.1.2.le,hh.1.2.le,hh.2.le⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4600 in
/-- One compact original-map comparison and a positive error
tolerance give a realized, paired, positive-measure family in
the repaired chart. The exact analytic limit from that family
satisfies the original lifted equation after the chart is
undone. The scalar displacement can be prescribed in advance. -/
theorem gauged_positive_angle_family_on_original_sup
    {m δ ε η a W lo hi s t w τ Dmax : ℝ} {n : ℕ} {hw : 0 < w}
    (hm : 3 ≤ m) (hε : 0 < ε) (hab : lo < hi) (haW : a < W)
    (hs : 0 < s) (ht : t < s) (hsw : s+w ≤ 1)
    (hOuter : newtonFiveOuter s w 0 ≤ a)
    (hτ : 1 < τ) (hn : τ ≤ n) (hMax : 0 < Dmax) :
    ∃ G : NewtonGaugeCoordinates m δ, ∃ K : Set NewtonParameterizedState, IsCompact K ∧ K⊆G.source ∧
      ∃ l u γ ρ D d : ℝ, lo < l ∧ l < u ∧ u < hi ∧ 0 < γ ∧ 0 < ρ ∧ 0 < D ∧ D ≤ Dmax ∧ 0 < d ∧
        ∀ A : NewtonDeckAmbient, NewtonAmbientReal A →
          (∀ p, p+newtonAmbientDeck∈A.tube ↔ p∈A.tube) →
          (∀ p∈K, complexReferenceGauge m δ p∈A.tube) →
          (∀ p∈K, ‖A.G (complexReferenceGauge m δ p)-
            complexLiteralReference m δ ε η (complexReferenceGauge m δ p)‖ ≤ d) →
          let B := G.transport A
          let S := Icc l u ∩ diophantineAngles γ τ
          ∃ F : NewtonPairedAngleFamily B s w m 0 ε ρ D hw S,
            IsCompact (F.physicalAngle '' S) ∧ 0 < volume (F.physicalAngle '' S) ∧
            ∀ α (hα : α∈S),
              let x := F.traces α hα
              (∃ r C σ σ₂ : ℝ, ∃ tube : NewtonLiteralTubeData B a α m 0 ε r C σ σ₂ ρ D,
                x.ScaledGeometry tube
                  ((newtonMesh_lower s (show 0 < 6*w/5 by positivity) 0).le.trans hOuter) ht hm) ∧
              ∀ z : fourierStrip s,
                A.passiveLift (complexReferenceGauge m δ (x.limit.tracePath z))=
                  complexReferenceGauge m δ (x.limit.tracePath ((z:ℂ)+(α:ℂ))) := by
  obtain ⟨G,R,hR,K,hK,hKsrc,C,hC,hBound⟩ := uniform_gauged_ordinary_and_projected_seed_bounds
    (show 1 < m by linarith only [hm]) δ ε η (lo:=lo) (hi:=hi) haW
  let center := (lo+hi)/2
  let h := min ((hi-lo)/4) (R/64)
  let l := center-h
  let u := center+h
  have hh : 0 < h := lt_min (div_pos (sub_pos.mpr hab) (by norm_num)) (div_pos hR (by norm_num))
  have hleft : lo < l := by dsimp only [l,center]; linarith only [min_le_left ((hi-lo)/4) (R/64),hab]
  have hright : u < hi := by dsimp only [u,center]; linarith only [min_le_left ((hi-lo)/4) (R/64),hab]
  have hlu : l < u := by dsimp only [l,u]; linarith only [hh]
  have hInner : Icc l u⊆Ioo lo hi := fun x hx =>
    ⟨hleft.trans_le hx.1,hx.2.trans_lt hright⟩
  obtain ⟨γ,hγ,hImage⟩ := diophantine_parameter_image_positive hlu hτ
  obtain ⟨b,hb,hb₁,hPick⟩ :=
    choose_literal_mixed_mesh_budgets_variable_room (n:=n) (m:=1820)
      hs hw hε hC hγ (newtonPairedLossPrefactor_nonneg n)
  let ρ := min (b/2) (R/16)
  have hρ : 0 < ρ := lt_min (half_pos hb) (div_pos hR (by norm_num))
  have hρb₂ : ρ ≤ b/2 := min_le_left _ _
  have hρb : ρ ≤ b := hρb₂.trans (half_le_self hb.le)
  have hρR : ρ ≤ R/16 := min_le_right _ _
  let D := min Dmax (ρ/(4*(C+1)))
  have hD : 0 < D := lt_min hMax (div_pos hρ (by positivity))
  have hDmax : D ≤ Dmax := min_le_left _ _
  have hDC : D*(4*(C+1)) ≤ ρ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hCD : C*D ≤ ρ/4 := by nlinarith only [hDC,hD.le]
  have hDρ : D ≤ ρ := by nlinarith only [hDC,hD.le,mul_nonneg hC hD.le,hρ]
  have hDr : D ≤ R/2 := by linarith only [hDρ,hρR,hR]
  have hRoom : ρ+2*(u-l)+D ≤ R/2 := by
    have hhR : h ≤ R/64 := min_le_right _ _
    dsimp only [u,l]
    linarith only [hDρ,hρR,hhR,hR]
  obtain ⟨σ₀,hσ₀,hσ₁,hSchedule⟩ := hPick D hD
  let gap := (newtonSeedMidWidth s w-newtonFiveWork s w 0 0)/2
  obtain ⟨e,he,he₁,hSmall⟩ := choose_common_seed_amplitude hR hσ₀
    (show C*D < ρ by linarith only [hCD,hρ])
    (show C*D < b by linarith only [hCD,hρb₂,hb]) (g:=gap)
  let σ := e*max 1 (6/R)
  let σ₂ := e*(6/R)^2
  have hσ : 0 ≤ σ := by unfold σ; positivity
  have hσ₂ : 0 ≤ σ₂ := by unfold σ₂; positivity
  obtain ⟨hσ₀',hσRoom,hσ₂Room,hMix⟩ := hSmall
  obtain ⟨Kc,E,movement,hInit,base,pair⟩ := hSchedule ρ σ₂ hρ.le hρb hσ₂ hσ₂Room
  obtain ⟨d,hd,hData⟩ := hBound e he he₁
  refine ⟨G,K,hK,hKsrc,l,u,γ,ρ,D,d,hleft,hlu,hright,hγ,hρ,hD,hDmax,hd,?_⟩
  intro A hA hDeck hDom hClose
  dsimp only
  let B := G.transport A
  let S := Icc l u ∩ diophantineAngles γ τ
  obtain ⟨hJets,hErr⟩ := hData A hDeck hDom hClose
  have hSeed (α) (hα : α∈Icc l u) (z : ℂ) (hz : z∈fourierStrip a) :=
    hErr α (hInner hα) z hz.le
  have hJ (α) (hα : α∈Icc l u) := hJets α (Ioo_subset_Icc_self (hInner hα))
  have heσ : e ≤ σ := by
    unfold σ
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) (6/R)) he.le
  have hfirstσ : e*(6/R) ≤ σ :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) he.le
  let tube (α : ℝ) (hα : α∈Icc l u) : NewtonLiteralTubeData B a α m 0 ε (R/2) C σ σ₂ ρ D :=
    zero_shear_tube_data_of_seed_bundles B (hJ α hα).1 (hJ α hα).2 hρ.le
      (hρb.trans hb₁) hDr hDρ hσ₂ hσRoom
      (fun z hz => (hSeed α hα z hz).2.1.trans hfirstσ)
      (fun z hz => (hSeed α hα z hz).2.2.2.2.1)
      (fun z hz => (hSeed α hα z hz).2.2.2.2.2)
  have hRa : newtonMeasuredOuter s w 0 ≤ a := hOuter
  obtain ⟨F⟩ := literal_uniform_angle_family_with_mesh (hw:=hw) (ηref:=η)
    (G.transport_real hA) hs hsw hOuter hm hε hC hD hγ hn hσ₁ hInit hσ hσ₀' hσ₂
    hMix hRoom base pair tube (fun α hα => (hJ α hα).2)
    (fun α hα z hz => (hSeed α hα z (hz.trans_le hRa)).1.trans heσ)
    (fun α hα z => (hSeed α hα z (z.property.trans_le hRa)).2.2.1.trans
      (hfirstσ.trans (hσ₀'.trans (by linarith only [hσ₀]))))
    (fun α hα z => (hSeed α hα z (z.property.trans_le hRa)).2.2.2.1)
  let correction (α : ℝ) := F.physicalAngle α-α
  have hCorr (α) (hα : α∈S) (β) (hβ : β∈S) :
      dist (correction α) (correction β) ≤ (1/2)*dist α β := F.physicalAngle_correction hα hβ
  have hI := hImage correction (1/2) (by norm_num) (by norm_num) hCorr
  have hEq : (fun α => α+correction α)=F.physicalAngle := funext fun α => by unfold correction; ring
  rw [hEq] at hI
  refine ⟨F,hI.1,hI.2,?_⟩
  intro α hα
  let x := F.traces α hα
  let xTube := tube α hα.1
  have hsa : s ≤ a := (newtonMesh_lower s (show 0 < 6*w/5 by positivity) 0).le.trans hOuter
  have hg := x.limit_geometry xTube (G.transport_real hA) hsa ht hm F.error_limit
  refine ⟨⟨R/2,C,σ,σ₂,xTube,hg⟩,?_⟩
  have hOrbit : ∀ z : fourierStrip s, B.G (x.limit.tracePath z)=x.limit.traceLift ((z:ℂ)+(α:ℂ)) := by
    obtain ⟨_,_,_,_,h,_,_,_,_,_⟩ := hg
    exact h
  exact G.trace_conjugacy_original A x.limit
    (x.limit.tracePath_mem_tube xTube.jets hsa xTube.room x.room) hOrbit

#print axioms gauged_positive_angle_family_on_original_sup

end
end CoupledNewtonData
end BasinCrisis
