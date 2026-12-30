import NT.DynamicalSystems.BasinCrisis.ReferenceTwoBranch

namespace BasinCrisis

open Set Filter Function Real
open scoped Topology BasinCrisis

noncomputable section

/-- A continuous monotone interval map with a unique fixed
point attracts every point of its invariant interval. -/
theorem monotone_interval_iterate_tendsto {f : ℝ→ℝ} (hf : Continuous f)
    {a b c x : ℝ} (hMap : MapsTo f (Icc a b) (Icc a b)) (hMono : MonotoneOn f (Icc a b))
    (hUnique : ∀ y∈Icc a b, f y=y → y=c) (hx : x∈Icc a b) :
    Tendsto (fun n : ℕ => (f^[n]) x) atTop (𝓝 c) := by
  let u (n : ℕ) := (f^[n]) x
  have hMem (n : ℕ) : u n∈Icc a b := (hMap.iterate n) hx
  have hSucc (n : ℕ) : u (n+1)=f (u n) := iterate_succ_apply' f n x
  have hLim (y : ℝ) (hy : Tendsto u atTop (𝓝 y)) : y=c := by
    have hMem' := isClosed_Icc.mem_of_tendsto hy (Eventually.of_forall hMem)
    have hLeft := (hf.continuousAt.tendsto.comp hy)
    have hRight := hy.comp (tendsto_add_atTop_nat 1)
    have hEq : f y=y := tendsto_nhds_unique hLeft
      (by simpa only [Function.comp_def,hSucc] using hRight)
    exact hUnique y hMem' hEq
  change Tendsto u atTop (𝓝 c)
  rcases le_total x (f x) with h|h
  · have hm : Monotone u := monotone_nat_of_le_succ (by
      intro n
      induction n with
      | zero => exact h
      | succ n ih =>
        calc
          u (n+1) = f (u n) := hSucc n
          _ ≤ f (u (n+1)) := hMono (hMem n) (hMem (n+1)) ih
          _ = u (n+1+1) := (hSucc (n+1)).symm)
    have ht := tendsto_atTop_ciSup hm ⟨b,forall_mem_range.mpr fun n => (hMem n).2⟩
    rwa [hLim _ ht] at ht
  · have hm : Antitone u := antitone_nat_of_succ_le (by
      intro n
      induction n with
      | zero => exact h
      | succ n ih =>
        calc
          u (n+1+1) = f (u (n+1)) := hSucc (n+1)
          _ ≤ f (u n) := hMono (hMem (n+1)) (hMem n) ih
          _ = u (n+1) := (hSucc n).symm)
    have ht := tendsto_atTop_ciInf hm ⟨a,forall_mem_range.mpr fun n => (hMem n).1⟩
    rwa [hLim _ ht] at ht

private theorem referenceQuarter_lift_eq (δ ν x : ℝ) :
    referenceAngleLift δ ν (1/4) x=x+ν+(δ/(2*π))*sin (2*π*x) := by
  unfold referenceAngleLift
  rw [show 2*π*(1/4)=π/2 by ring,show 4*π*(1/4)=π by ring,
    sin_pi_div_two,sin_pi,one_mul,zero_mul,add_zero]

private theorem referenceQuarter_lift_fixed_iff {δ ν ρ x : ℝ} (hδ : 0<δ)
    (hρ : referenceAngleLift δ ν (1/4) ρ=ρ) :
    referenceAngleLift δ ν (1/4) x=x ↔ sin (2*π*x)=sin (2*π*ρ) := by
  rw [referenceQuarter_lift_eq] at hρ ⊢
  have hh : 0<(δ/(2*π)) := by positivity
  constructor <;> intro h
  · have he : (δ/(2*π))*sin (2*π*x)=(δ/(2*π))*sin (2*π*ρ) := by linarith only [hρ,h]
    exact mul_left_cancel₀ hh.ne' he
  · rw [h]
    linarith only [hρ]

theorem referenceQuarter_lift_strictMono {δ : ℝ}
    (hδ : 0≤δ) (hδ' : δ≤1/8) (ν : ℝ) :
    StrictMono (referenceAngleLift δ ν (1/4)) := by
  have he : referenceAngleLift δ ν (1/4) = fun t : ℝ => t+ν+(δ/(2*π))*sin (2*π*t) :=
    funext (referenceQuarter_lift_eq δ ν)
  apply strictMono_of_deriv_pos
  intro t
  have hd : HasDerivAt (referenceAngleLift δ ν (1/4)) (1+δ*cos (2*π*t)) t := by
    have h := ((hasDerivAt_id t).const_mul (2*π)).sin.const_mul (δ/(2*π))
    have hh := ((hasDerivAt_id t).add_const ν).add h
    rw [he]
    convert hh using 1
    simp only [id_eq,mul_one]
    have hπ : (2*π:ℝ)≠0 := by positivity
    field_simp [hπ]
  rw [hd.deriv]
  have hh := mul_le_mul_of_nonneg_left (neg_one_le_cos (2*π*t)) hδ
  linarith only [hδ',hh]

set_option maxHeartbeats 1200000 in
/-- Between consecutive lifts of the repelling phase, the
quarter-sheet angle map has a single attracting phase. -/
theorem referenceQuarter_lift_attracts {δ ν ρ x : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1/8) (hρ₀ : -1/4<ρ) (hρ₁ : ρ<0)
    (hρ : referenceAngleLift δ ν (1/4) ρ=ρ) (hx : x∈Ioo ρ (ρ+1)) :
    Tendsto (fun n : ℕ => ((referenceAngleLift δ ν (1/4))^[n]) x) atTop (𝓝 (1/2-ρ)) := by
  let f := referenceAngleLift δ ν (1/4)
  let c : ℝ := 1/2-ρ
  have he : f = fun t : ℝ => t+ν+(δ/(2*π))*sin (2*π*t) :=
    funext (referenceQuarter_lift_eq δ ν)
  have hf : Continuous f := by rw [he]; fun_prop
  have hm : StrictMono f := referenceQuarter_lift_strictMono hδ.le hδ' ν
  have hcρ : ρ<c := by dsimp [c]; linarith only [hρ₁]
  have hcR : c<ρ+1 := by dsimp [c]; linarith only [hρ₀]
  have hFix : f c=c := (referenceQuarter_lift_fixed_iff hδ hρ).mpr (by
    dsimp [c]
    rw [show 2*π*(1/2-ρ)=π-2*π*ρ by ring,sin_pi_sub])
  have hRight : f (ρ+1)=ρ+1 := (referenceQuarter_lift_fixed_iff hδ hρ).mpr (by
    rw [show 2*π*(ρ+1)=2*π*ρ+2*π by ring,sin_add_two_pi])
  have hUnique (y : ℝ) (hy : y∈Ioo ρ (ρ+1)) (hFix' : f y=y) : y=c := by
    have hSin := (referenceQuarter_lift_fixed_iff hδ hρ).mp hFix'
    have hS : 0<sin (π*(y-ρ)) := sin_pos_of_pos_of_lt_pi (by
      exact mul_pos pi_pos (sub_pos.mpr hy.1)) (by
      nlinarith only [mul_lt_mul_of_pos_left (show y-ρ<1 by linarith only [hy.2]) pi_pos])
    have hTrig : sin (2*π*y)-sin (2*π*ρ)=2*cos (π*(y+ρ))*sin (π*(y-ρ)) := by
      rw [sin_sub_sin]
      rw [show (2*π*y+2*π*ρ)/2=π*(y+ρ) by ring,
        show (2*π*y-2*π*ρ)/2=π*(y-ρ) by ring]
      ring
    rw [hSin,sub_self] at hTrig
    have hCos : cos (π*(y+ρ))=0 :=
      (mul_eq_zero.mp hTrig.symm).resolve_right hS.ne' |> fun hh => (mul_eq_zero.mp hh).resolve_left (by norm_num)
    rcases lt_trichotomy y c with hy₁|hy₁|hy₁
    · have h₁ : -(1/2:ℝ)<y+ρ := by linarith only [hy.1,hρ₀]
      have h₂ : y+ρ<1/2 := by dsimp [c] at hy₁; linarith only [hy₁]
      have hpos : 0<cos (π*(y+ρ)) := cos_pos_of_mem_Ioo ⟨by nlinarith only [mul_lt_mul_of_pos_left h₁ pi_pos],
        by nlinarith only [mul_lt_mul_of_pos_left h₂ pi_pos]⟩
      exact False.elim (hpos.ne' hCos)
    · exact hy₁
    · have h₁ : (1/2:ℝ)<y+ρ := by dsimp [c] at hy₁; linarith only [hy₁]
      have h₂ : y+ρ<3/2 := by linarith only [hy.2,hρ₁]
      have hneg : cos (π*(y+ρ))<0 := cos_neg_of_pi_div_two_lt_of_lt
        (by nlinarith only [mul_lt_mul_of_pos_left h₁ pi_pos])
        (by nlinarith only [mul_lt_mul_of_pos_left h₂ pi_pos])
      exact False.elim (hneg.ne hCos)
  let a := min x c
  let b := max x c
  have ha : a∈Ioo ρ (ρ+1) := ⟨lt_min hx.1 hcρ,(min_le_left _ _).trans_lt hx.2⟩
  have hb : b∈Ioo ρ (ρ+1) := ⟨hx.1.trans_le (le_max_left _ _),max_lt hx.2 hcR⟩
  have hMapWide : MapsTo f (Icc ρ (ρ+1)) (Icc ρ (ρ+1)) := by
    intro y hy
    exact ⟨hρ ▸ hm.monotone hy.1,hRight ▸ hm.monotone hy.2⟩
  have hDriftBelow (y : ℝ) (hy : y∈Ioo ρ c) : y≤f y := by
    have hS : 0<sin (π*(y-ρ)) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (sub_pos.mpr hy.1))
      (by
        have h : y-ρ<1 := by linarith only [hy.2,hcR]
        nlinarith only [mul_lt_mul_of_pos_left h pi_pos])
    have h₁ : -(1/2:ℝ)<y+ρ := by linarith only [hy.1,hρ₀]
    have h₂ : y+ρ<1/2 := by have h := hy.2; dsimp [c] at h; linarith only [h]
    have hCos : 0<cos (π*(y+ρ)) := cos_pos_of_mem_Ioo
      ⟨by nlinarith only [mul_lt_mul_of_pos_left h₁ pi_pos],
       by nlinarith only [mul_lt_mul_of_pos_left h₂ pi_pos]⟩
    have hS' : 0<sin (2*π*y)-sin (2*π*ρ) := by
      rw [sin_sub_sin,show (2*π*y+2*π*ρ)/2=π*(y+ρ) by ring,
        show (2*π*y-2*π*ρ)/2=π*(y-ρ) by ring]
      positivity
    rw [referenceQuarter_lift_eq] at hρ
    change y≤referenceAngleLift δ ν (1/4) y
    rw [referenceQuarter_lift_eq]
    linarith only [hρ,mul_pos (show 0<δ/(2*π) by positivity) hS']
  have hDriftAbove (y : ℝ) (hy : y∈Ioo c (ρ+1)) : f y≤y := by
    have hS : 0<sin (π*(y-ρ)) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (sub_pos.mpr (hcρ.trans hy.1)))
      (by
        have h : y-ρ<1 := by linarith only [hy.2]
        nlinarith only [mul_lt_mul_of_pos_left h pi_pos])
    have h₁ : (1/2:ℝ)<y+ρ := by have h := hy.1; dsimp [c] at h; linarith only [h]
    have h₂ : y+ρ<3/2 := by linarith only [hy.2,hρ₁]
    have hCos : cos (π*(y+ρ))<0 := cos_neg_of_pi_div_two_lt_of_lt
      (by nlinarith only [mul_lt_mul_of_pos_left h₁ pi_pos])
      (by nlinarith only [mul_lt_mul_of_pos_left h₂ pi_pos])
    have hS' : sin (2*π*y)-sin (2*π*ρ)<0 := by
      rw [sin_sub_sin,show (2*π*y+2*π*ρ)/2=π*(y+ρ) by ring,
        show (2*π*y-2*π*ρ)/2=π*(y-ρ) by ring]
      exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) hS) hCos
    rw [referenceQuarter_lift_eq] at hρ
    change referenceAngleLift δ ν (1/4) y≤y
    rw [referenceQuarter_lift_eq]
    linarith only [hρ,mul_neg_of_pos_of_neg (show 0<δ/(2*π) by positivity) hS']
  have hfa : a≤f a := by
    rcases lt_or_eq_of_le (show a≤c from min_le_right x c) with h|h
    · exact hDriftBelow a ⟨ha.1,h⟩
    · rw [h,hFix]
  have hfb : f b≤b := by
    rcases lt_or_eq_of_le (show c≤b from le_max_right x c) with h|h
    · exact hDriftAbove b ⟨h,hb.2⟩
    · rw [←h,hFix]
  have hMap : MapsTo f (Icc a b) (Icc a b) := fun y hy =>
    ⟨hfa.trans (hm.monotone hy.1),(hm.monotone hy.2).trans hfb⟩
  exact monotone_interval_iterate_tendsto hf hMap (hm.monotone.monotoneOn _)
    (fun y hy => hUnique y ⟨ha.1.trans_le hy.1,hy.2.trans_lt hb.2⟩)
    ⟨min_le_left _ _,le_max_left _ _⟩

#print axioms monotone_interval_iterate_tendsto
#print axioms referenceQuarter_lift_strictMono
#print axioms referenceQuarter_lift_attracts

end
end BasinCrisis
