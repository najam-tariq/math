import NT.AlgebraicGeometry.CechCohomology.PolarGeometry

open Set Topology ContinuousMap
open scoped unitInterval InnerProductSpace RealInnerProductSpace

namespace SerreFAC.Block
noncomputable section

structure Cap where
  center : Direction
  rad : ℝ
  rad_pos : 0<rad
  small : rad<1

def capHeight (c : Cap) : ℝ := 1-c.rad^2/2

theorem capHeight_pos (c : Cap) : 0 < capHeight c := by
  unfold capHeight
  have h := mul_pos (sub_pos.mpr c.small) (show 0<1+c.rad by linarith [c.rad_pos])
  nlinarith

theorem cap_iff (c : Cap) (u : Direction) :
    u∈Metric.ball c.center c.rad ↔ capHeight c < ⟪u.val,c.center.val⟫_ℝ := by
  change dist u.val c.center.val < c.rad ↔ _
  rw [dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) c.rad_pos.le,norm_sub_sq_real,
    dir_norm,dir_norm,capHeight]
  constructor <;> intro h <;> linarith only [h]

def capMeet (K : Set Cap) : Set Direction :=
  {u | ∀ c∈K, u∈Metric.ball c.center c.rad}

theorem capMeet_univ : capMeet ∅ = univ := by ext u; simp [capMeet]

theorem capMeet_inter (K L : Set Cap) : capMeet (K∪L)=capMeet K∩capMeet L := by
  ext u
  simp [capMeet,or_imp,forall_and]

theorem capMeet_singleton (c : Cap) : capMeet {c}=Metric.ball c.center c.rad := by
  ext u; simp [capMeet]

theorem capMeet_contractible {K : Set Cap} (hK : K.Nonempty) (hN : (capMeet K).Nonempty) :
    ContractibleSpace ↥(capMeet K) := by
  obtain ⟨a,ha⟩ := hN
  let pt : ↥(capMeet K) := ⟨a,ha⟩
  let p (q : I × ↥(capMeet K)) : Plane :=
    (1-q.1.val) • q.2.val.val + q.1.val • a.val
  have cp : Continuous p := by unfold p; fun_prop
  have norm_le (q : I × ↥(capMeet K)) : ‖p q‖ ≤ 1 := by
    unfold p
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,dir_norm,dir_norm,
      abs_of_nonneg (sub_nonneg.mpr q.1.property.2),abs_of_nonneg q.1.property.1,
      mul_one,mul_one,sub_add_cancel]
  have lower (q : I × ↥(capMeet K)) (c : Cap) (hc : c∈K) :
      capHeight c < ⟪p q,c.center.val⟫_ℝ := by
    have hu := (cap_iff c q.2.val).mp (q.2.property c hc)
    have hv := (cap_iff c a).mp (ha c hc)
    let t := q.1.val
    have ht : 0≤t := q.1.property.1
    have h1 : t≤1 := q.1.property.2
    unfold p
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    change capHeight c < (1-t)*⟪q.2.val.val,c.center.val⟫_ℝ+t*⟪a.val,c.center.val⟫_ℝ
    by_cases h0 : t=0
    · simpa [h0] using hu
    · have hl := mul_le_mul_of_nonneg_left hu.le (by linarith : 0 ≤ 1-t)
      have hr := mul_lt_mul_of_pos_left hv (lt_of_le_of_ne ht (Ne.symm h0))
      nlinarith only [hl,hr]
  have pn (q : I × ↥(capMeet K)) : p q ≠ 0 := by
    intro h
    obtain ⟨c,hc⟩ := hK
    have hl := lower q c hc
    rw [h,inner_zero_left] at hl
    exact (not_lt_of_gt (capHeight_pos c)) hl
  let unit (q : I×↥(capMeet K)) := direction ⟨p q,pn q⟩
  have cu : Continuous unit := direction_continuous.comp (cp.subtype_mk pn)
  have keep (q : I×↥(capMeet K)) : unit q∈capMeet K := by
    intro c hc
    apply (cap_iff c (unit q)).mpr
    have hpos : 0 < ‖p q‖ := norm_pos_iff.mpr (pn q)
    have hsc : 1 ≤ ‖p q‖⁻¹ := (one_le_inv₀ hpos).mpr (norm_le q)
    change capHeight c < ⟪‖p q‖⁻¹ • p q,c.center.val⟫_ℝ
    rw [real_inner_smul_left]
    have H := lower q c hc
    exact H.trans_le (le_mul_of_one_le_left (lt_trans (capHeight_pos _) H).le hsc)
  have h : (ContinuousMap.id (↥(capMeet K))).Homotopic (ContinuousMap.const _ pt) := by
    exact ⟨⟨⟨fun q => ⟨unit q,keep q⟩,cu.subtype_mk keep⟩,fun x => by
      apply Subtype.ext
      apply Subtype.ext
      simp [unit,direction,p],fun x => by
      apply Subtype.ext
      apply Subtype.ext
      simp [unit,direction,p,pt]⟩⟩
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨pt,h⟩

#print axioms capMeet_contractible

end
end SerreFAC.Block
