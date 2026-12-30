import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveExclusionPartition
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveRelativeMeasure

namespace AutonomousStrange.BaseProjective.MovingArcs

open Set MeasureTheory
open scoped ENNReal
noncomputable section

/-- Choose a regular grid at a prescribed relative loss. The
first bound protects shifts in the same arc; the second pays for
the width part of the different-arc exclusions. The grid parameter
is small enough to pay for padding, and every child has a lower
length bound for the next induction step. -/
theorem relative_exclusion_step {ι : Type*} {U : Set ℝ} {w η : ℝ} (D : MovingArcs U w η 2)
    (hη : 0 < η) (hw : 0 ≤ w) {s d e κ σ : ℝ} (hd : 0 < d) (he : 0 < e) (hκ : 0 < κ)
    (hU : Ioo (s-2*d) (s+2*d)⊆U) {ω : UnitAddCircle}
    (hσ : 0 < σ) (hω : ω∈BaseDiophantine.good σ) (T : ℕ)
    (hgap : 11*w ≤ σ/(T:ℝ)^2)
    (hcost : 1536*(T:ℝ)*w ≤ κ*d*η)
    (good : ι→ℝ→Prop)
    (hlabel : ∀ t∈Ioo (s-2*d) (s+2*d), ∃ i,
      ∀ u∈Ioo (s-2*d) (s+2*d), |u-t|≤e → good i u) :
    let parent := Ioo (s-2*d) (s+2*d)
    let δ := min (d/2) (min e (κ*d*η/(2*η+1024*(T:ℝ))))
    ∃ (C : ℕ) (keep : Fin C→Bool) (label : Fin C→ι) (left right : Fin C→ℝ),
      0 < C ∧ (C:ℝ) ≤ (4*d-2*δ)/δ+1 ∧
      (∀ j, Ioo (left j) (right j)⊆parent ∧ δ/2 ≤ right j-left j ∧ right j-left j ≤ δ) ∧
      Pairwise (fun i j => Disjoint (Ioo (left i) (right i)) (Ioo (left j) (right j))) ∧
      (∀ j, keep j=true → ∀ τ∈Ioo (left j) (right j),
        good (label j) τ ∧ ∀ n : ℕ, 0 < n → n ≤ T →
          ∀ x∈D.region τ, ∀ y∈D.region τ, 10*w < dist y (x+(n:ℤ) • ω)) ∧
      volume (parent \ ⋃ j, if keep j then Ioo (left j) (right j) else ∅) ≤
        ENNReal.ofReal κ*volume parent := by
  dsimp only
  let A := 2*η+1024*(T:ℝ)
  let parent := Ioo (s-2*d) (s+2*d)
  let δ := min (d/2) (min e (κ*d*η/A))
  let l := s-2*d+δ
  let r := s+2*d-δ
  let J := Ioo l r
  have hA : 0 < A := by dsimp [A]; positivity
  have hδ : 0 < δ := lt_min (by positivity) (lt_min he (by positivity))
  have hδd : δ ≤ d/2 := min_le_left _ _
  have hδe : δ ≤ e := (min_le_right _ _).trans (min_le_left _ _)
  have hδC : δ ≤ κ*d*η/A := (min_le_right _ _).trans (min_le_right _ _)
  have hlen : r-l=4*d-2*δ := by dsimp only [r,l]; ring
  have hlr : l < r := by
    have h := hlen
    linarith only [h,hδd,hd]
  have hJP : Icc l r⊆parent := by
    intro u hu
    exact ⟨(by dsimp only [l]; linarith only [hδ] : s-2*d < l).trans_le hu.1,
      hu.2.trans_lt (by dsimp only [r]; linarith only [hδ])⟩
  have hlabel' (t : ℝ) (ht : t∈J) : ∃ i, ∀ u∈J, |u-t|≤δ → good i u := by
    obtain ⟨i,hi⟩ := hlabel t (hJP (Ioo_subset_Icc_self ht))
    exact ⟨i,fun u hu hnear => hi _ (hJP (Ioo_subset_Icc_self hu)) (hnear.trans hδe)⟩
  have hgap' : 10*w+w ≤ σ/(T:ℝ)^2 := by convert hgap using 1; ring
  obtain ⟨C,keep,label,left,right,hC,hcard,hpieces,hpair,hsep,hvalid,hloss⟩ :=
    D.exclusion_partition_with_labels hη (by norm_num) hlr hδ (hJP.trans hU) hσ hω T hgap' good hlabel'
  have hcard' : (C:ℝ)≤(4*d-2*δ)/δ+1 := by simpa only [hlen] using hcard
  have hsub (j : Fin C) : Ioo (left j) (right j)⊆J :=
    fun _ hu => ⟨(hpieces j).1.trans_lt hu.1,hu.2.trans_le (hpieces j).2.2.1⟩
  have hlow (j : Fin C) : δ/2 ≤ right j-left j := by
    rw [(hpieces j).2.2.2.2]
    have hc : 0 < (C:ℝ) := by exact_mod_cast hC
    have h := (mul_le_mul_of_nonneg_right hcard hδ.le)
    rw [add_mul,div_mul_cancel₀ _ hδ.ne',one_mul] at h
    apply (le_div_iff₀ hc).mpr
    rw [show δ/2*(C:ℝ)=(C:ℝ)*δ/2 by ring]
    linarith only [h,hlen,hd,hδd]
  refine ⟨C,keep,label,left,right,hC,hcard',fun j =>
    ⟨(hsub j).trans (Ioo_subset_Icc_self.trans hJP),hlow j,(hpieces j).2.2.2.1⟩,hpair,?_,?_⟩
  · intro j hj τ hτ
    exact ⟨hvalid j τ hτ,hsep j hj τ hτ⟩
  · let kept := ⋃ j, if keep j then Ioo (left j) (right j) else ∅
    have hends : volume (parent \ J) ≤ ENNReal.ofReal (2*δ) := by
      have hsub : parent \ J ⊆ Ioc (s-2*d) l ∪ Ico r (s+2*d) := by
        intro x hx
        by_cases hxl : x≤l
        · exact Or.inl ⟨hx.1.1,hxl⟩
        · exact Or.inr ⟨le_of_not_gt (fun hxr => hx.2 ⟨lt_of_not_ge hxl,hxr⟩),hx.1.2⟩
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
      rw [Real.volume_Ioc,Real.volume_Ico,show l-(s-2*d)=δ by dsimp only [l]; ring,
        show s+2*d-r=δ by dsimp only [r]; ring,←ENNReal.ofReal_add hδ.le hδ.le]
      congr 1
      ring
    have hLost : parent \ kept ⊆ (parent \ J) ∪ (J \ kept) := by
      intro u hu
      by_cases hj : u∈J
      · exact Or.inr ⟨hj,hu.2⟩
      · exact Or.inl ⟨hu.1,hj⟩
    change volume (parent \ kept) ≤ _
    refine (measure_mono hLost).trans ((measure_union_le _ _).trans ((add_le_add hends hloss).trans ?_))
    have hpad : 2*δ+1024*(T:ℝ)*δ/η ≤ κ*d := by
      have h := (le_div_iff₀ hA).mp hδC
      have hh : (2*δ+1024*(T:ℝ)*δ/η)*η ≤ κ*d*η := by
        calc
          _ = δ*A := by dsimp only [A]; field_simp
          _ ≤ _ := h
      exact le_of_mul_le_mul_right hh hη
    have hwcost : 1536*(T:ℝ)*w/η ≤ κ*d := (div_le_iff₀ hη).mpr hcost
    have hsum : 2*δ+128*(T:ℝ)*(10*w+2*w+4*2*δ)/η ≤ κ*(4*d) := by
      rw [show 2*δ+128*(T:ℝ)*(10*w+2*w+4*2*δ)/η=
        (2*δ+1024*(T:ℝ)*δ/η)+1536*(T:ℝ)*w/η by ring]
      nlinarith only [hpad,hwcost,mul_nonneg hκ.le hd.le]
    have hparent : volume parent=ENNReal.ofReal (4*d) := by
      unfold parent
      rw [Real.volume_Ioo]
      congr 1
      ring
    rw [←ENNReal.ofReal_add (by positivity) (by positivity),hparent,
      ←ENNReal.ofReal_mul hκ.le]
    exact ENNReal.ofReal_le_ofReal hsum

#print axioms relative_exclusion_step

end
end AutonomousStrange.BaseProjective.MovingArcs
