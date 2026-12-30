import NT.DynamicalSystems.BasinCrisis.TransverseLengthControl
import Mathlib.MeasureTheory.Measure.Hausdorff

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal BasinCrisis

noncomputable section

/-- A uniform lower distance bound on a subset of a horizontal
line preserves positive length. No measurability of the
chosen matching map is required. -/
theorem positive_length_of_inverse_lipschitz (t : Set ℝ) (ht : 0<volume t)
    (f : ℝ→ℝ) {c : ℝ} (hc : 0≤c)
    (h : ∀ x∈t, ∀ y∈t, dist x y≤c*dist (f x) (f y)) :
    0<volume (f '' t) := by
  have hIn : InjOn f t := by
    intro x hx y hy he
    have hh := h x hx y hy
    rw [he,dist_self,mul_zero] at hh
    exact dist_le_zero.mp hh
  let g := invFunOn f t
  have hg : LeftInvOn g f t := hIn.leftInvOn_invFunOn
  have hImage : g '' (f '' t)=t := by
    ext x
    constructor
    · intro hh
      rcases hh with ⟨_,⟨y,hy,rfl⟩,rfl⟩
      rw [hg hy]; exact hy
    · intro hx
      exact ⟨f x,mem_image_of_mem f hx,hg hx⟩
  have hLip : LipschitzOnWith (Real.toNNReal c) g (f '' t) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hg hx,hg hy,Real.coe_toNNReal _ hc]
    exact h x hx y hy
  by_contra! hNull
  have h0 := nonpos_iff_eq_zero.mp hNull
  have hMeasure := hLip.hausdorffMeasure_image_le (d:=1) zero_le_one
  rw [hausdorffMeasure_real,hImage,h0,mul_zero] at hMeasure
  exact (not_le_of_gt ht) hMeasure

private theorem volume_pos_of_positive_slices
    (E : Set LiftState) (hE : MeasurableSet E) (V : Set CenterVector) (hV : 0<volume V)
    (hSlices : ∀ z∈V, 0<(volume : Measure ℝ) {x | (x,z)∈E}) :
    0<(volume : Measure LiftState) E := by
  by_contra! hNull
  have h0 : ((volume : Measure ℝ).prod (volume : Measure CenterVector)) E=0 :=
    nonpos_iff_eq_zero.mp hNull
  have hNo : ∀ᵐ x ∂((volume : Measure ℝ).prod (volume : Measure CenterVector)), x∉E :=
    ae_iff.mpr (by simpa using h0)
  have hNo' := Measure.ae_ae_of_ae_prod hNo
  have hCom := (Measure.ae_ae_comm (μ:=(volume : Measure ℝ))
    (ν:=(volume : Measure CenterVector)) (p:=fun x z => (x,z)∉E) hE.compl).mp hNo'
  have hh : ∀ᵐ z ∂(volume : Measure CenterVector), z∉V := by
    filter_upwards [hCom] with z hz
    intro hz'
    have hZero := ae_iff.mp hz
    exact (hSlices z hz').ne' (by simpa only [not_not] using hZero)
  exact hV.ne' (by simpa only [not_not,setOf_mem_eq] using ae_iff.mp hh)

set_option maxHeartbeats 1500000 in
/-- Positive length on a starting set and a family of tracked
horizontal slices imply positive lifted volume. Slices can be
matched pointwise; inverse Lipschitz control follows from the
actual lifted secant dynamics. -/
theorem lifted_volume_of_matched_horizontal_slices {L : LiftState→LiftState} (hL : ContDiff ℝ 2 L)
    {S : Set LiftState} (hS : Convex ℝ S) {Λ A B H : ℝ}
    (hJet : HorizontalConeJetBounds L S Λ A B H) (hRoom : 2*(A+B)≤Λ)
    {M W C theta : ℝ} (hM : 1≤M) (hDer : ∀ z∈S, ‖fderiv ℝ L z‖≤M)
    (hW : 0<W) (hC : 0≤C) (hCW : 4*C≤W) (ht : 0≤theta) (ht' : theta<1)
    (E : Set LiftState) (hE : MeasurableSet E)
    (t : Set ℝ) (ht₀ : 0<volume t) (V : Set CenterVector) (hV : 0<volume V)
    (v : ℝ→CenterVector) (hSlope : ∀ a∈t, ∀ b∈t, a<b → ‖v b-v a‖≤b-a)
    (hWidth : ∀ a∈t, ∀ b∈t, a<b → b-a≤W)
    (hBase : ∀ a∈t, ∀ j : ℕ, ((L^[j]) (a,v a))∈S)
    (hMatch : ∀ z∈V, ∀ a∈t, ∃ b : ℝ, (b,z)∈E ∧
      (∀ j : ℕ, ((L^[j]) (b,z))∈S) ∧
      ∀ j : ℕ, ‖(L^[j]) (a,v a)-(L^[j]) (b,z)‖≤C*theta^j) :
    0<(volume : Measure LiftState) E := by
  obtain ⟨c,hc,hLen⟩ := tracked_horizontal_secant_length hL hS hJet hRoom hM hDer hW hC hCW ht ht'
  apply volume_pos_of_positive_slices E hE V hV
  intro z hz
  classical
  let f (a : ℝ) : ℝ := if ha : a∈t then Classical.choose (hMatch z hz a ha) else 0
  have hf (a : ℝ) (ha : a∈t) :
      (f a,z)∈E ∧ (∀ j : ℕ, ((L^[j]) (f a,z))∈S) ∧
        ∀ j : ℕ, ‖(L^[j]) (a,v a)-(L^[j]) (f a,z)‖≤C*theta^j := by
    simpa only [f,dif_pos ha] using Classical.choose_spec (hMatch z hz a ha)
  have hOrd (a : ℝ) (ha : a∈t) (b : ℝ) (hb : b∈t) (hab : a<b) :
      dist a b≤c*dist (f a) (f b) := by
    obtain ⟨hPos,hLow,_⟩ := hLen (a,v a) (b,v b) (f a,z) (f b,z) (hBase a ha) (hBase b hb)
      (hf a ha).2.1 (hf b hb).2.1 (sub_pos.mpr hab) (hWidth a ha b hb hab)
      (hSlope a ha b hb hab) rfl (hf a ha).2.2 (hf b hb).2.2
    rw [dist_comm a b,dist_comm (f a) (f b),Real.dist_eq,Real.dist_eq,
      abs_of_pos (sub_pos.mpr hab),abs_of_pos hPos]
    exact hLow
  have hLip (a : ℝ) (ha : a∈t) (b : ℝ) (hb : b∈t) : dist a b≤c*dist (f a) (f b) := by
    rcases lt_trichotomy a b with h|rfl|h
    · exact hOrd a ha b hb h
    · simp
    · rw [dist_comm a b,dist_comm (f a) (f b)]
      exact hOrd b hb a ha h
  have hPos := positive_length_of_inverse_lipschitz t ht₀ f (zero_le_one.trans hc) hLip
  exact hPos.trans_le (measure_mono (by
    rintro _ ⟨a,ha,rfl⟩
    exact (hf a ha).1))

#print axioms positive_length_of_inverse_lipschitz
#print axioms lifted_volume_of_matched_horizontal_slices

end
end BasinCrisis
