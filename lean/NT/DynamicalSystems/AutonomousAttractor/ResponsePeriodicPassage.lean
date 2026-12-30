import NT.DynamicalSystems.AutonomousAttractor.ResponsePassageDeck

namespace AutonomousStrange.BaseProjective

open Function Filter Set
open scoped Topology
noncomputable section

open ResponseTriangular

/-- The lifted autonomous field repeated in the unit phase intervals.
It is constant on each pair of neighboring collars. -/
def periodicPassageVector (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) (z : ℝ×V) : ℝ×V :=
  passageVector p β i Q c (Int.fract z.1,z.2)

theorem periodicPassageVector_phase (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c s : ℝ) (v : V) (n : ℤ) :
    periodicPassageVector p β i Q c (s+(n:ℝ),v) = periodicPassageVector p β i Q c (s,v) := by
  simp only [periodicPassageVector,Int.fract_add_intCast]

theorem periodicPassageVector_deck (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c s : ℝ) (v d : V) (hd : SectionDeck d) :
    periodicPassageVector p β i Q c (s,v+d)=periodicPassageVector p β i Q c (s,v) := by
  have h := passageVector_deck p β i Q c (Int.fract s,v) d hd
  change passageVector p β i Q c (Int.fract s+0,v+d)=_ at h
  rw [add_zero] at h
  exact h

theorem periodicPassageVector_on_unit (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) (z : ℝ×V) (hz : z.1∈Icc (0:ℝ) 1) :
    periodicPassageVector p β i Q c z=passageVector p β i Q c z := by
  rcases eq_or_lt_of_le hz.2 with he|hlt
  · have hl : passageVector p β i Q c (0,z.2)=((1:ℝ),0) :=
      passageVector_collar p β i Q c (0,z.2) (Or.inl (by norm_num))
    have hr : passageVector p β i Q c z=((1:ℝ),0) :=
      passageVector_collar p β i Q c z (Or.inr (by rw [he]; norm_num))
    rw [periodicPassageVector,he,Int.fract_one,hl,hr]
  · rw [periodicPassageVector,Int.fract_eq_self.mpr ⟨hz.1,hlt⟩]

/-- The floor jump is invisible near an integer because both phase
collars give the very same constant vector. -/
theorem periodicPassageVector_near_int (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) (z : ℝ×V) (n : ℤ)
    (hl : (n:ℝ)-1/4 < z.1) (hr : z.1<(n:ℝ)+1/4) :
    periodicPassageVector p β i Q c z=((1:ℝ),0) := by
  apply passageVector_collar
  by_cases h : (n:ℝ)≤z.1
  · have hFloor : ⌊z.1⌋=n := Int.floor_eq_iff.mpr ⟨h,by linarith only [hr]⟩
    left
    change Int.fract z.1<1/3
    rw [Int.fract,hFloor]
    linarith only [hr]
  · have hFloor : ⌊z.1⌋=n-1 := Int.floor_eq_iff.mpr (by
      rw [Int.cast_sub,Int.cast_one]
      exact ⟨by linarith only [hl],by linarith only [lt_of_not_ge h]⟩)
    right
    change (2/3:ℝ)<Int.fract z.1
    rw [Int.fract,hFloor,Int.cast_sub,Int.cast_one]
    linarith only [hl]

theorem periodicPassageVector_contDiff (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ)
    {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) :
    ContDiff ℝ chartSmoothOrder (periodicPassageVector p β i Q c) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  let n := ⌊z.1⌋
  by_cases he : z.1=(n:ℝ)
  · have hn : z.1∈Ioo ((n:ℝ)-1/4) ((n:ℝ)+1/4) := by
      rw [he]
      constructor <;> linarith
    have hNear : ∀ᶠ v : ℝ×V in 𝓝 z, v.1∈Ioo ((n:ℝ)-1/4) ((n:ℝ)+1/4) :=
      continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hn)
    have hConst : ContDiffAt ℝ chartSmoothOrder (fun _ : ℝ×V => ((1:ℝ),(0:V))) z := contDiffAt_const
    apply hConst.congr_of_eventuallyEq
    filter_upwards [hNear] with v hv
    exact periodicPassageVector_near_int p β i Q c v n hv.1 hv.2
  · have hFloor : (n:ℝ)≤z.1 := Int.floor_le _
    have hTop : z.1 < (n:ℝ)+1 := Int.lt_floor_add_one _
    have hn : z.1∈Ioo (n:ℝ) ((n:ℝ)+1) := ⟨lt_of_le_of_ne hFloor (Ne.symm he),hTop⟩
    have hNear : ∀ᶠ v : ℝ×V in 𝓝 z, v.1∈Ioo (n:ℝ) ((n:ℝ)+1) :=
      continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hn)
    have hLift : ContDiff ℝ chartSmoothOrder (fun v : ℝ×V =>
        passageVector p β i Q c (v.1-(n:ℝ),v.2)) :=
      (passageVector_contDiff p β i hQ c hB hPulse hR).comp
        ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
    apply hLift.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hNear] with v hv
    rw [periodicPassageVector,Int.fract,Int.floor_eq_iff.mpr ⟨hv.1.le,hv.2⟩]

#print axioms periodicPassageVector_on_unit
#print axioms periodicPassageVector_near_int
#print axioms periodicPassageVector_contDiff

end
end AutonomousStrange.BaseProjective
