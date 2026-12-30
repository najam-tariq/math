import NT.DynamicalSystems.BasinCrisis.PrecriticalMovingBoundary
import NT.DynamicalSystems.BasinCrisis.PhysicalContactLimit

namespace BasinCrisis

open Set Filter Function
open scoped Topology
noncomputable section

def quotientCentreStrip (A B : ℝ) : Set State := {p | p.1=0 ∧ p.2.2∈Icc A B}

theorem quotientCentreStrip_compact (A B : ℝ) : IsCompact (quotientCentreStrip A B) := by
  have e : quotientCentreStrip A B=({0}:Set Circle) ×ˢ ((univ:Set Circle) ×ˢ Icc A B) := by
    ext p
    simp [quotientCentreStrip]
  rw [e]
  exact isCompact_singleton.prod (isCompact_univ.prod isCompact_Icc)

theorem quotientCentreStrip_subset_movingUpper {l : ℝ→ℝ} (hl : Periodic l 1)
    {A B : ℝ} (hA : 0≤A) (hB : B≤highTop) :
    quotientCentreStrip A B⊆movingUpperBand l := by
  rintro ⟨x,θ,z⟩ ⟨h0,hz⟩
  change x=0 at h0
  subst x
  change movingBarrierShiftQuotient l (0,θ,z)∈upperBand
  rw [movingBarrierShift_axis hl]
  exact ⟨hA.trans hz.1,hz.2.trans hB⟩

theorem trapCore_mono_band {X : Type*} (F : X→X) {B C : Set X} (h : B⊆C) :
    trapCore F B⊆trapCore F C := by
  intro p hp
  apply mem_trapCore.mpr
  intro n
  exact image_mono h (mem_trapCore.mp hp n)

/-- The strictly inward positive bracket creates a nonempty
compact invariant centre piece of the actual upper core. -/
theorem precritical_quotient_centre_core
    {L : LiftState→LiftState} {degree : ℤ} (hL : ExactPhysicalDeck L degree) (hLC : Continuous L)
    {r d c C m M : ℝ} (hr : r≤1)
    (hAxis : ∀ θ z, z∈Icc (-2:ℝ) 2 → (L (0,θ,z)).1=0)
    {l : ℝ→ℝ} (hl : Periodic l 1)
    (hBracket : PrecriticalCenterBrackets (centreLiftStep L) r d c C m M)
    (hB : Real.sqrt (4*M/c)*Real.sqrt d≤highTop) :
    let F := quotientPhysicalLift L
    let A := Real.sqrt (m/C)*Real.sqrt d
    let B := Real.sqrt (4*M/c)*Real.sqrt d
    let S := quotientCentreStrip A B
    let K := trapCore F S
    (MapsTo F S (quotientCentreStrip A B)) ∧ IsCompact K ∧ K.Nonempty ∧ F '' K=K ∧
    K⊆trapCore F (movingUpperBand l) ∧
    ∀ p∈K, dist p (contact p.2.1)≤B := by
  dsimp only
  let F := quotientPhysicalLift L
  let A := Real.sqrt (m/C)*Real.sqrt d
  let B := Real.sqrt (4*M/c)*Real.sqrt d
  let S := quotientCentreStrip A B
  let K := trapCore F S
  obtain ⟨⟨hA,hAB,hBr⟩,hin,_,_⟩ := hBracket
  have hF := quotientPhysicalLift_continuous hLC hL
  have hS : IsCompact S := quotientCentreStrip_compact _ _
  have hne : S.Nonempty := ⟨(0,0,A),rfl,le_rfl,hAB.le⟩
  have hIn : MapsTo F S S := by
    intro p hp
    obtain ⟨h0,hz⟩ := hp
    obtain ⟨θ,hh⟩ := liftProjection_axis_representative p h0
    have hWindow : p.2.2∈Icc (-2:ℝ) 2 := by
      exact ⟨(by linarith : (-2:ℝ)≤A).trans hz.1,hz.2.trans (hBr.le.trans (hr.trans (by norm_num)))⟩
    have he : F p=liftProjection (L (0,θ,p.2.2)) := by
      calc
        _ = F (liftProjection (0,θ,p.2.2)) := congrArg F hh.symm
        _ = _ := (quotientPhysicalLift_semiconj hL (0,θ,p.2.2)).symm
    rw [he]
    refine ⟨?_,?_⟩
    · change ((((L (0,θ,p.2.2)).1):ℝ):Circle)=0
      rw [hAxis θ p.2.2 hWindow,AddCircle.coe_zero]
    · exact Ioo_subset_Icc_self (hin θ p.2.2 hz)
  refine ⟨hIn,trapCore_compact hF hS,trapCore_nonempty hF hS hne hIn,trapCore_image_eq hF hS hIn,
    trapCore_mono_band F (quotientCentreStrip_subset_movingUpper hl hA.le hB),?_⟩
  intro p hp
  obtain ⟨h0,hz⟩ := trapCore_subset F S hp
  have hpos : 0≤p.2.2 := hA.le.trans hz.1
  change max (dist p.1 0) (max (dist p.2.1 p.2.1) (dist p.2.2 0))≤B
  rw [h0,dist_self,dist_self,Real.dist_eq,sub_zero,abs_of_nonneg hpos]
  simpa only [max_eq_right hpos] using hz.2

/-- If the radius of the precritical positive bracket shrinks,
its invariant core pieces in the actual upper traps approach
every phase of the limiting irrational contact circle. -/
theorem precritical_centre_cores_approach_contact
    (Ls : ℕ→LiftState→LiftState) (hLC : ∀ n, Continuous (Ls n)) (degree : ℤ)
    (hL : ∀ n, ExactPhysicalDeck (Ls n) degree)
    {F : C(State,State)}
    (hLim : Tendsto (fun n => (⟨quotientPhysicalLift (Ls n),
      quotientPhysicalLift_continuous (hLC n) (hL n)⟩ : C(State,State))) atTop (𝓝 F))
    {α : ℝ} (hα : Irrational α) (hRot : ∀ θ, F (contact θ)=contact (θ+(α:Circle)))
    {l : ℝ→ℝ} (hl : Periodic l 1)
    (r d c C m M : ℕ→ℝ) (hr : ∀ n, r n≤1)
    (hAxis : ∀ n θ z, z∈Icc (-2:ℝ) 2 → (Ls n (0,θ,z)).1=0)
    (hBracket : ∀ n, PrecriticalCenterBrackets (centreLiftStep (Ls n)) (r n) (d n) (c n) (C n) (m n) (M n))
    (hB : ∀ n, Real.sqrt (4*M n/c n)*Real.sqrt (d n)≤highTop)
    (hShrink : Tendsto (fun n => Real.sqrt (4*M n/c n)*Real.sqrt (d n)) atTop (𝓝 0)) :
    ∀ (θ : Circle) (ε : ℝ), 0<ε →
      ∀ᶠ n in atTop, ∃ p∈trapCore (quotientPhysicalLift (Ls n)) (movingUpperBand l), dist p (contact θ)<ε := by
  let Fs : ℕ→C(State,State) := fun n => ⟨_,quotientPhysicalLift_continuous (hLC n) (hL n)⟩
  let A (n : ℕ) := Real.sqrt (m n/C n)*Real.sqrt (d n)
  let B (n : ℕ) := Real.sqrt (4*M n/c n)*Real.sqrt (d n)
  let K (n : ℕ) := trapCore (Fs n) (quotientCentreStrip (A n) (B n))
  have hAll (n : ℕ) := precritical_quotient_centre_core (hL n) (hLC n) (hr n) (hAxis n) hl (hBracket n) (hB n)
  have hC : Continuous contact := by unfold contact; fun_prop
  have hh := neutral_circle_approached_by_invariant_pieces Fs hLim contact hC hα hRot K
    (fun n => (hAll n).2.2.1)
    (fun n p hp => by
      have he : Fs n '' K n=K n := (hAll n).2.2.2.1
      have hh : (Fs n) p∈Fs n '' K n := ⟨p,hp,rfl⟩
      rwa [he] at hh)
    B hShrink (fun n p hp => ⟨p.2.1,(hAll n).2.2.2.2.2 p hp⟩)
  intro θ ε hε
  filter_upwards [hh θ ε hε] with n hn
  obtain ⟨p,hp,hε'⟩ := hn
  exact ⟨p,(hAll n).2.2.2.2.1 hp,hε'⟩

#print axioms precritical_quotient_centre_core
#print axioms precritical_centre_cores_approach_contact

end
end BasinCrisis
