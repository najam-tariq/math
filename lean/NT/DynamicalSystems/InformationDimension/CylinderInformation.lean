import NT.DynamicalSystems.InformationDimension.AddressCylinders
import NT.DynamicalSystems.InformationDimension.CylinderReadout

open Set Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace FOY
noncomputable section

theorem prefixWord_getElem (n : ℕ) (x : Address) (i : ℕ)
    (hi : i < (prefixWord n x).length) : (prefixWord n x)[i] = x i := by
  induction n generalizing x i with
  | zero => simp [prefixWord] at hi
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < (prefixWord n (tailAddress 1 x)).length := by
        simp only [prefixWord_length] at *
        omega
      change (prefixWord n (tailAddress 1 x))[i]'hi' = x (i+1)
      rw [ih]
      exact congrArg x (Nat.add_comm 1 i)

namespace Strips

open scoped Classical

theorem addressCylinder_eq_bitCylinder (w : List Bool) :
    addressCylinder w = bitCylinder (Finset.univ.filter
      (fun i : Fin w.length => w[i.val] = true)) := by
  ext x
  constructor
  · intro h
    have he : prefixWord w.length x = w := h
    intro i
    have hget := prefixWord_getElem w.length x i.val ((prefixWord_length _ _).symm ▸ i.isLt)
    have hx : w[i.val] = x i := by
      simpa only [he] using hget
    rw [← hx]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    cases w[i.val] <;> simp
  · intro h
    change prefixWord w.length x = w
    apply List.ext_getElem
    · exact prefixWord_length _ _
    · intro i h₁ h₂
      rw [prefixWord_getElem]
      have hp : x i = if (⟨i,h₂⟩ : Fin w.length) ∈
          Finset.univ.filter (fun j : Fin w.length => w[j.val] = true) then true else false :=
        h ⟨i,h₂⟩
      rw [hp]
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      cases w[i] <;> simp

theorem addressCylinder_pos (P : Params) (w : List Bool) : P.addressLaw (addressCylinder w) ≠ 0 := by
  intro hz
  have hr : P.addressLaw.real (addressCylinder w) = 0 := by simp [measureReal_def,hz]
  rw [addressCylinder_eq_bitCylinder,P.bitCylinder_mass] at hr
  have hp : 0 < P.p := P.p_pos
  have hq : 0 < 1-P.p := sub_pos.mpr P.p_lt_one
  have hs : 0 < weight P.p (Finset.univ.filter (fun i : Fin w.length => w[i.val] = true)) := by
    unfold weight
    positivity
  exact hs.ne' hr

theorem cylinder_information (P : Params) {w : List Bool} {x : Address}
    (hx : x ∈ addressCylinder w) :
    -log (P.addressLaw.real (addressCylinder w)) = Params.walk P.info x w.length := by
  let s := Finset.univ.filter (fun i : Fin w.length => w[i.val] = true)
  have he : addressCylinder w = bitCylinder s := addressCylinder_eq_bitCylinder w
  have hb : x ∈ bitCylinder s := he ▸ hx
  rw [he,P.bitCylinder_mass,Params.walk_of_bitCylinder hb,wordSum_eq]
  unfold weight
  have hp := P.p_pos
  have hq := sub_pos.mpr P.p_lt_one
  rw [log_mul (pow_pos hp _).ne' (pow_pos hq _).ne',log_pow,log_pow]
  have hcard : s.card ≤ w.length := by
    simpa using Finset.card_le_univ s
  rw [Nat.cast_sub hcard]
  change -((s.card:ℝ)*log P.p + ((w.length:ℝ)-s.card)*log (1-P.p)) =
    (w.length:ℝ)*P.b₀+(P.b₁-P.b₀)*s.card
  unfold Params.b₀ Params.b₁
  ring

/-- Actual information at a positive-mass grid label splits into the
stable stopping statistic and the conditional cell error. -/
theorem observed_information_eq (B : Strips) {C ε : ℝ} (hC : 0<C) (hε : 0<ε)
    (hGap : sqrt 2 ≤ B.gap*C) {w : List Bool} (hw : B.Stops (stoppedScale C ε) w)
    {u : Address × ℝ} (hu : u.1 ∈ addressCylinder w) (hθ : u.2 ∈ Ico (0:ℝ) 1)
    (hQ : 0 < (B.cylinderLaw (addressCylinder w)).real (fiber (B.label ε) (B.label ε u))) :
    -log (B.chartLaw.real (fiber (B.label ε) (B.label ε u))) =
      log (1/ε) + Params.walk B.param.info u.1 (B.param.stopTime (stoppedScale C ε) u.1)
      - log ((B.cylinderLaw (addressCylinder w)).real (fiber (B.label ε) (B.label ε u))/ε) := by
  have hpos := addressCylinder_pos B.param w
  have hp : 0 < B.param.addressLaw.real (addressCylinder w) :=
    ENNReal.toReal_pos hpos (measure_ne_top _ _)
  rw [B.full_cell_mass_factor hC hε hGap hw hpos hu hθ,log_mul hp.ne' hQ.ne',
    B.stopTime_of_addressCylinder hw hu,← cylinder_information B.param hu,
    log_div one_ne_zero hε.ne',log_one,log_div hQ.ne' hε.ne']
  ring

#print axioms Strips.cylinder_information
#print axioms Strips.observed_information_eq

end Strips
end
end FOY
