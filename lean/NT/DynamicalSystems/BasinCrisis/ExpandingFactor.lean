import NT.DynamicalSystems.BasinCrisis.Reference
import NT.DynamicalSystems.BasinCrisis.TrapCore

namespace BasinCrisis

open Set Function Filter Real
open scoped Topology

local instance : Fact ((0:ℝ)<1) := ⟨zero_lt_one⟩

section

variable {S : Type*} (F : S→S) (m : ℕ) (φ : S→ℝ)

/-- The lift correction from the archived argument. It uses the
full forward orbit, with no skew-product assumption on F. -/
noncomputable def liftCorrection (s : S) : ℝ :=
  ∑' j : ℕ, ((m:ℝ)⁻¹)^(j+1)*φ ((F^[j]) s)

noncomputable def expandingFactor (base : S→Circle) (s : S) : Circle :=
  base s+(liftCorrection F m φ s : Circle)

variable {F m φ}

theorem inv_base_range (hm : 1 < m) : 0≤(m:ℝ)⁻¹ ∧ (m:ℝ)⁻¹<1 := by
  have h : (1:ℝ) < m := by exact_mod_cast hm
  exact ⟨inv_nonneg.mpr (zero_lt_one.trans h).le,inv_lt_one_of_one_lt₀ h⟩

theorem correction_summable (hm : 1 < m) {M : ℝ} (hφ : ∀ s, |φ s|≤M) (s : S) :
    Summable (fun j : ℕ => ((m:ℝ)⁻¹)^(j+1)*φ ((F^[j]) s)) := by
  obtain ⟨hp,hq⟩ := inv_base_range hm
  have hs := ((summable_geometric_of_lt_one hp hq).mul_left (M*(m:ℝ)⁻¹))
  apply Summable.of_norm_bounded hs
  intro j
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hp _)]
  exact (mul_le_mul_of_nonneg_left (hφ _) (pow_nonneg hp _)).trans_eq (by rw [pow_succ]; ring)

theorem correction_shift (hm : 1 < m) {M : ℝ} (hφ : ∀ s, |φ s|≤M) (s : S) :
    liftCorrection F m φ (F s) = (m:ℝ)*liftCorrection F m φ s-φ s := by
  let r := (m:ℝ)⁻¹
  have hm₀ : (m:ℝ)≠0 := by exact_mod_cast (show m≠0 by omega)
  have hs := (correction_summable (F:=F) hm hφ s).tsum_eq_zero_add
  change liftCorrection F m φ s =
    r^1*φ s+(∑' j : ℕ, r^(j+1+1)*φ ((F^[j+1]) s)) at hs
  have htail :
      (∑' j : ℕ, r^(j+1+1)*φ ((F^[j+1]) s)) = r*liftCorrection F m φ (F s) := by
    unfold liftCorrection
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [iterate_succ_apply,pow_succ]
    dsimp [r]
    ring
  rw [htail,pow_one] at hs
  have h := congrArg (fun y => (m:ℝ)*y) hs
  change (m:ℝ)*liftCorrection F m φ s =
    (m:ℝ)*(r*φ s+r*liftCorrection F m φ (F s)) at h
  rw [mul_add,← mul_assoc,← mul_assoc,show (m:ℝ)*r=1 by exact mul_inv_cancel₀ hm₀,
    one_mul,one_mul] at h
  linarith only [h]

theorem correction_continuous [TopologicalSpace S] (hF : Continuous F)
    (hm : 1 < m) (hφc : Continuous φ) {M : ℝ} (hφ : ∀ s, |φ s|≤M) :
    Continuous (liftCorrection F m φ) := by
  obtain ⟨hp,hq⟩ := inv_base_range hm
  refine continuous_tsum (fun j => continuous_const.mul (hφc.comp (hF.iterate j)))
    ((summable_geometric_of_lt_one hp hq).mul_left (M*(m:ℝ)⁻¹)) ?_
  intro j s
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hp _)]
  exact (mul_le_mul_of_nonneg_left (hφ _) (pow_nonneg hp _)).trans_eq (by rw [pow_succ]; ring)

theorem expanding_factor_semiconj (base : S→Circle) (hm : 1 < m) {M : ℝ}
    (hφ : ∀ s, |φ s|≤M) (hbase : ∀ s, base (F s)=m • base s+(φ s:Circle)) :
    Semiconj (expandingFactor F m φ base) F (fun y : Circle => m • y) := by
  intro s
  unfold expandingFactor
  rw [hbase,add_assoc,← AddCircle.coe_add,correction_shift hm hφ,
    show φ s+((m:ℝ)*liftCorrection F m φ s-φ s)=(m:ℝ)*liftCorrection F m φ s by ring,
    ← nsmul_eq_mul,AddCircle.coe_nsmul]
  exact (nsmul_add _ _ _).symm

theorem expandingFactor_continuous [TopologicalSpace S] (base : S→Circle) (hbase : Continuous base)
    (hF : Continuous F) (hm : 1 < m) (hφc : Continuous φ) {M : ℝ} (hφ : ∀ s, |φ s|≤M) :
    Continuous (expandingFactor F m φ base) :=
  hbase.add ((AddCircle.continuous_mk' (p:=1)).comp (correction_continuous hF hm hφc hφ))

theorem correction_image_onto_on_loop [TopologicalSpace S] {B : Set S}
    (base : S→Circle) (hF : Continuous F) (hm : 1 < m) (hφc : Continuous φ) {M : ℝ} (hφ : ∀ s, |φ s|≤M)
    (L : ℝ→S) (hL : ContinuousOn L (Icc 0 1)) (hloop : L 1=L 0)
    (hLbase : ∀ t∈Icc 0 1, base (L t)=(t:Circle)) (hLB : MapsTo L (Icc 0 1) B) :
    expandingFactor F m φ base '' B = univ := by
  let u := liftCorrection F m φ
  let g : ℝ→ℝ := fun t => t+u (L t)
  have hg : ContinuousOn g (Icc 0 1) := continuous_id.continuousOn.add
    ((correction_continuous hF hm hφc hφ).comp_continuousOn hL)
  have h01 : g 1=g 0+1 := by dsimp [g]; rw [hloop]; ring
  have hG := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) hg
  rw [h01] at hG
  apply eq_univ_iff_forall.mpr
  intro y
  have hy : y∈((↑) : ℝ→Circle) '' Ico (g 0) (g 0+1) := by
    rw [AddCircle.coe_image_Ico_eq]
    exact mem_univ _
  obtain ⟨z,hz,rfl⟩ := hy
  obtain ⟨t,ht,rfl⟩ := hG (Ico_subset_Icc_self hz)
  refine ⟨L t,hLB ht,?_⟩
  unfold expandingFactor
  rw [hLbase t ht,← AddCircle.coe_add]

/-- A surjective expanding factor for the trapping strip also covers
the circle on the full compact forward-image intersection. -/
theorem factor_onto_core [TopologicalSpace S] [T2Space S]
    {B : Set S} {factor : S→Circle} (hc : Continuous factor) (hF : Continuous F)
    (hB : IsCompact B) (ht : MapsTo F B B)
    (hs : Semiconj factor F (fun y : Circle => m • y)) (hm : m≠0) (honto : factor '' B=univ) :
    factor '' trapCore F B=univ := by
  have hsur : Surjective (fun y : Circle => m • y) := by
    intro y
    obtain ⟨a,_,rfl⟩ := AddCircle.eq_coe_Ico y
    refine ⟨((a/(m:ℝ):ℝ):Circle),?_⟩
    change m • ((a/(m:ℝ):ℝ):Circle)=(a:Circle)
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast hm)]
  have hOn n : factor '' forwardImage F B n=univ := by
    induction n with
    | zero => simpa only [forwardImage_zero] using honto
    | succ n ih =>
      rw [forwardImage_succ,image_image]
      change (factor ∘ F) '' forwardImage F B n=univ
      rw [hs.comp_eq]
      have h : (fun y : Circle => m • y) '' (factor '' forwardImage F B n)=univ := by
        rw [ih,image_univ,hsur.range_eq]
      rw [image_image] at h
      exact h
  apply eq_univ_iff_forall.mpr
  intro y
  let Q := fun n => forwardImage F B n ∩ factor ⁻¹' ({y} : Set Circle)
  have hQ n : (Q n).Nonempty := by
    have hy : y∈factor '' forwardImage F B n := by rw [hOn]; exact mem_univ _
    obtain ⟨x,hx,hx'⟩ := hy
    exact ⟨x,hx,hx'⟩
  have hcQ n : IsCompact (Q n) := (forwardImage_compact hF hB n).inter_right (isClosed_singleton.preimage hc)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Q
    (fun n => inter_subset_inter_left _ (forwardImage_step ht n)) hQ (hcQ 0) (fun n => (hcQ n).isClosed)
  exact ⟨x,mem_trapCore.mpr fun n => (mem_iInter.mp hx n).1,(mem_iInter.mp hx 0).2⟩

end

#print axioms expanding_factor_semiconj
#print axioms factor_onto_core

end BasinCrisis
