import NT.StatisticsAndLearning.Interpolation.Plateau
import NT.StatisticsAndLearning.Interpolation.Majority
import NT.StatisticsAndLearning.Interpolation.Curve
import Mathlib.Algebra.Order.Floor.Semiring

namespace EMC

open Filter Set Finset
open scoped NNReal Topology BigOperators

noncomputable section

theorem occupied_card_as_sum {k m : ℕ} (a : CellDraw k m) (c : Cell k) :
    (occupied c a).card=∑ i, if a i=c then (1:ℕ) else 0 := by
  unfold occupied
  rw [←sum_filter]
  simp

theorem widths_atTop {k : ℕ→ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun u=>(width (k u):ℝ)) atTop atTop := by
  have h := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hk).const_mul_atTop (by norm_num : (0:ℝ)<2)
  simpa [width,Function.comp_def,Nat.cast_mul] using h

theorem varying_training {k m : ℕ→ℕ} [∀ i, NeZero (k i)] {r : ℝ≥0}
    (hk : Tendsto k atTop atTop) (hr : 0<r)
    (ha : Tendsto (fun u=>(m u:ℝ)/(width (k u):ℝ)) atTop (𝓝 (r:ℝ))) :
    Tendsto (fun u=>majorityTraining (k u) (m u)) atTop (𝓝 (poissonCurve r)) ∧
    Tendsto (fun u=>trainingRisk true (k u) (m u)) atTop (𝓝 (poissonCurve r)) := by
  let b (u : ℕ) : ℝ := width (k u)
  let p (u : ℕ) : ℝ := 1/b u
  have hB : Tendsto b atTop atTop := widths_atTop hk
  have hp : Tendsto p atTop (𝓝 0) := by simpa only [p,one_div] using tendsto_inv_atTop_zero.comp hB
  have hrR : 0<(r:ℝ) := hr
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [tendsto_atTop.1 hB ((N:ℝ)/((r:ℝ)/2)),
      ha.eventually (Ioi_mem_nhds (by linarith : (r:ℝ)/2<(r:ℝ)))] with u hU hV
    have hb : 0<b u := width_real_pos (k u)
    have h₁ := (lt_div_iff₀ hb).mp hV
    have h₂ := (div_le_iff₀ (by positivity : 0<(r:ℝ)/2)).mp hU
    have he : (N:ℝ)≤m u := by linarith only [h₁,h₂]
    exact_mod_cast he
  have hm' : Tendsto (fun u=>m u-1) atTop atTop :=
    tendsto_atTop.2 (fun a=>(tendsto_atTop.1 hm (a+1)).mono (fun u hu=>by omega))
  have hp' : ∀ᶠ u in atTop, 0<p u ∧ p u≤1 := Filter.Eventually.of_forall (fun u=>by
    have h : 1≤b u := by
      dsimp [b]
      exact_mod_cast (show 1≤width (k u) from width_pos (k u))
    dsimp [p]
    exact ⟨div_pos zero_lt_one (by linarith), (div_le_iff₀ (by linarith)).mpr (by linarith)⟩)
  have ha' : Tendsto (fun u=>((m u-1:ℕ):ℝ)*p u) atTop (𝓝 (r:ℝ)) := by
    have h := ha.sub hp
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [tendsto_atTop.1 hm 1] with u hu
    rw [Nat.cast_sub hu]
    dsimp [p,b]
    ring
  have hM : Tendsto (fun u=>majorityTraining (k u) (m u)) atTop (𝓝 (poissonCurve r)) := by
    have h := expected_minority_limit hm' hp hp' ha'
    refine h.congr' ?_
    filter_upwards [tendsto_atTop.1 hm 1] with u hu
    have he : m u-1+1=m u := by omega
    rw [←he,majority_binomial]
    simp [p,b,he]
  have hErr : Tendsto (fun u=>(1+((m u-1:ℕ):ℝ)*p u)*p u) atTop (𝓝 0) := by
    have he := (tendsto_const_nhds (x:=1)).add ha'
    simpa only [mul_zero] using he.mul hp
  have hDiff : Tendsto (fun u=>trainingRisk true (k u) (m u)-majorityTraining (k u) (m u)) atTop (𝓝 0) := by
    have hClose : ∀ᶠ u in atTop,
        |trainingRisk true (k u) (m u)-majorityTraining (k u) (m u)|≤
          (1+((m u-1:ℕ):ℝ)*p u)*p u := by
      filter_upwards [tendsto_atTop.1 hm 1] with u hu
      simpa only [p,b,div_eq_mul_inv,one_mul] using plateau_training_close (k u) (m u) hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [neg_zero] using hErr.neg) hErr
    · exact hClose.mono (fun _ h=>(abs_le.mp h).1)
    · exact hClose.mono (fun _ h=>(abs_le.mp h).2)
  refine ⟨hM,?_⟩
  have he := hDiff.add hM
  simpa only [zero_add,sub_add_cancel] using he

theorem poissonCurve_sixteen : (1/8:ℝ)≤poissonCurve 16 := by
  let k (u : ℕ) := u+1
  let m (u : ℕ) := 16*width (k u)
  haveI (i : ℕ) : NeZero (k i) := ⟨by unfold k; omega⟩
  have hk : Tendsto k atTop atTop := tendsto_add_atTop_nat 1
  have he (u : ℕ) : (m u:ℝ)/(width (k u):ℝ) = 16 := by
    unfold m
    push_cast
    rw [mul_div_cancel_right₀ _ (width_real_pos (k u)).ne']
  have hA : Tendsto (fun u=>(m u:ℝ)/(width (k u):ℝ)) atTop (𝓝 ((16:ℝ≥0):ℝ)) := by
    simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(16:ℝ)) atTop (𝓝 16))
  have h := (varying_training hk (by norm_num : (0:ℝ≥0)<16) hA).2
  exact ge_of_tendsto h (Filter.Eventually.of_forall
    (fun u=>trainingRisk_large_lower true (k:=k u) (m:=m u) le_rfl))

theorem threshold_exists : ∃ r : ℝ≥0, 0<r ∧ poissonCurve r=1/10 := by
  have h₁ : (1/10:ℝ)∈Set.Icc (poissonCurve 0) (poissonCurve 16) := by
    rw [poissonCurve_zero]
    constructor
    · norm_num
    · exact (by norm_num : (1/10:ℝ)≤1/8).trans poissonCurve_sixteen
  obtain ⟨r,hr,he⟩ := (intermediate_value_Icc (by norm_num : (0:ℝ≥0)≤16)
    poissonCurve_cont.continuousOn) h₁
  refine ⟨r,?_ ,he⟩
  by_contra! h
  have hz : r=0 := le_antisymm h bot_le
  rw [hz,poissonCurve_zero] at he
  norm_num at he

theorem majority_choice (k n : ℕ) [NeZero k] (c : Cell k) :
    majorityTraining k (n+1) = avg (fun a : CellDraw k n=>minority ((occupied c a).card+1)) := by
  rw [majority_binomial]
  exact (occupancy_binomial c (fun j=>minority (j+1))).symm

theorem majority_monotone (k : ℕ) [NeZero k] : Monotone (fun n=>majorityTraining k (n+1)) := by
  apply monotone_nat_of_le_succ
  intro n
  let c : Cell k := (false,⟨0,NeZero.pos k⟩)
  rw [majority_choice _ _ c,majority_choice _ _ c]
  let E := Fin.consEquiv (fun _ : Fin (n+1)=>Cell k)
  have he :
      avg (fun a : CellDraw k (n+1)=>minority ((occupied c (Fin.tail a)).card+1)) =
        avg (fun a : CellDraw k n=>minority ((occupied c a).card+1)) := by
    rw [←avg_equiv E (fun a : CellDraw k (n+1)=>minority ((occupied c (Fin.tail a)).card+1)),avg_product]
    have h (a : Cell k) (b : CellDraw k n) : Fin.tail (E (a,b))=b :=
      congrArg Prod.snd (E.left_inv (a,b))
    simp_rw [h,avg_const]
  rw [←he]
  apply avg_mono
  intro a
  apply minority_mono
  simp_rw [occupied_card_as_sum]
  rw [Fin.sum_univ_succ]
  change (∑ i : Fin n, if a i.succ=c then (1:ℕ) else 0)+1 ≤
    (if a 0=c then 1 else 0)+(∑ i : Fin n, if a i.succ=c then (1:ℕ) else 0)+1
  omega

theorem floor_rate {k : ℕ→ℕ} [∀ i, NeZero (k i)] (hk : Tendsto k atTop atTop)
    (r : ℝ≥0) :
    Tendsto (fun u=>((⌊(r:ℝ)*(width (k u):ℝ)⌋₊:ℕ):ℝ)/(width (k u):ℝ)) atTop (𝓝 (r:ℝ)) := by
  have hB := widths_atTop hk
  have hInv : Tendsto (fun u=>(1:ℝ)/(width (k u):ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp hB
  have hL : Tendsto (fun u=>(r:ℝ)-1/(width (k u):ℝ)) atTop (𝓝 (r:ℝ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hInv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hL tendsto_const_nhds
  · intro u
    have hK := width_real_pos (k u)
    apply (le_div_iff₀ hK).mpr
    have h := Nat.lt_floor_add_one ((r:ℝ)*(width (k u):ℝ))
    field_simp [hK.ne']
    linarith
  · intro u
    apply (div_le_iff₀ (width_real_pos (k u))).mpr
    exact Nat.floor_le (by positivity)

theorem complexity_calibration {r : ℝ≥0} (hr : 0<r) (hc : poissonCurve r=1/10)
    {k : ℕ→ℕ} [∀ i, NeZero (k i)] (hk : Tendsto k atTop atTop) :
    Tendsto (fun u=>(effectiveComplexity true (k u):ℝ)/(width (k u):ℝ)) atTop (𝓝 (r:ℝ)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    by_cases hneg : a<0
    · exact Filter.Eventually.of_forall (fun _=>hneg.trans_le (by positivity))
    · let l : ℝ≥0 := ⟨(a+r)/2,by linarith⟩
      have hL : a<(l:ℝ) := by dsimp [l]; linarith
      have hl : 0<l := by change 0<(l:ℝ); linarith
      have hR : l<r := by change (l:ℝ)<r; dsimp [l]; linarith
      let m (u : ℕ) := ⌊(l:ℝ)*(width (k u):ℝ)⌋₊
      have hm := floor_rate hk l
      have hT := (varying_training hk hl hm).2
      have hc' : poissonCurve l<1/10 := hc ▸ poissonCurve_strict hR
      filter_upwards [hm.eventually (Ioi_mem_nhds hL),hT.eventually (Iio_mem_nhds hc')] with u hLo hTlo
      have hmE : m u≤effectiveComplexity true (k u) :=
        le_csSup (admissible_bdd true (k u)) (show trainingRisk true (k u) (m u)≤1/10 from hTlo.le)
      exact hLo.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hmE) (by positivity))
  · intro a ha
    let l : ℝ≥0 := ⟨(r+a)/2,by have h : 0≤(r:ℝ) := r.2; linarith⟩
    have hL : (l:ℝ)<a := by dsimp [l]; linarith
    have hl : 0<l := by change 0<(l:ℝ); dsimp [l]; have hr' : 0<(r:ℝ) := hr; linarith
    have hR : r<l := by change (r:ℝ)<l; dsimp [l]; linarith
    let m (u : ℕ) := ⌊(l:ℝ)*(width (k u):ℝ)⌋₊
    have hm := floor_rate hk l
    have hT := (varying_training hk hl hm).1
    have hGap : (1/10:ℝ)<poissonCurve l := hc ▸ poissonCurve_strict hR
    let threshold := ((1/10:ℝ)+poissonCurve l)/2
    have h₁ : 1/10<threshold := by dsimp [threshold]; linarith
    have h₂ : threshold<poissonCurve l := by dsimp [threshold]; linarith
    have hB := widths_atTop hk
    have hInv : Tendsto (fun u=>(1:ℝ)/(width (k u):ℝ)) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_inv_atTop_zero.comp hB
    have hε : Tendsto (fun u=>1/10+(17:ℝ)/(width (k u):ℝ)) atTop (𝓝 (1/10)) := by
      simpa [mul_one_div] using (tendsto_const_nhds (x:=(1/10:ℝ))).add (hInv.const_mul 17)
    have hPos : ∀ᶠ u in atTop, 0<m u := by
      filter_upwards [hm.eventually (Ioi_mem_nhds (show 0<(l:ℝ) from hl))] with u hu
      by_contra! hh
      have h0 : m u=0 := by omega
      change 0<(m u:ℝ)/(width (k u):ℝ) at hu
      simp [h0] at hu
    filter_upwards [hm.eventually (Iio_mem_nhds hL),hT.eventually (Ioi_mem_nhds h₂),
      hε.eventually (Iio_mem_nhds h₁),hPos] with u hM hT hε hp
    let E := effectiveComplexity true (k u)
    have hold : E<m u := by
      by_contra! h
      have hE : 0<E := lt_of_lt_of_le hp h
      have hmono : majorityTraining (k u) (m u)≤majorityTraining (k u) E := by
        obtain ⟨m',hm'⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
        obtain ⟨e',he'⟩ := Nat.exists_eq_succ_of_ne_zero hE.ne'
        rw [hm',he']
        exact majority_monotone _ (by omega)
      have hcut := complexity_upper true (k u)
      have hEmp : trainingRisk true (k u) E≤1/10 := complexity_mem true (k u)
      have hClose := (abs_le.mp (plateau_training_close (k u) E hE)).1
      have hBpos := width_real_pos (k u)
      have hS : 1+((E-1:ℕ):ℝ)/(width (k u):ℝ) ≤17 := by
        have h' : ((E-1:ℕ):ℝ)≤16*(width (k u):ℝ) := by
          exact_mod_cast (show E-1≤16*width (k u) by have hh : E<16*width (k u) := hcut; omega)
        have hh := (div_le_iff₀ hBpos).mpr h'
        linarith
      have hBd := div_le_div_of_nonneg_right hS hBpos.le
      linarith only [hmono,hEmp,hClose,hBd,hT,hε]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hold.le) (by positivity)).trans_lt hM

#print axioms threshold_exists
#print axioms complexity_calibration
end
end EMC
