import NT.DynamicalSystems.SpatialUniversality.ModelBands

namespace FeigenbaumSpatial
open Set Filter Function
open scoped Topology
noncomputable section

def avoids (F : ℝ→ℝ) (a : ℝ) (n : ℕ) : Set ℝ :=
  {x | x∈core a ∧ ∀ j : ℕ, (F^[j]) x∉((shrink a)^[n]) '' core a}

variable {a : ℝ} {F : ℝ→ℝ}

theorem LinearModel.survivor (h : LinearModel a F) {x : ℝ} (hx : x∈avoids F a 1) :
    x∈Ioo a (1-a) ∧ F x∈avoids F a 1 := by
  have hp := h.a_pos
  have hu := h.a_upper
  have hm (j : ℕ) : (F^[j]) x∈core a := h.invariant.iterate j hx.1
  have hpos (j : ℕ) : a^2<(F^[j]) x := by
    by_contra! he
    apply hx.2 j
    rw [iterate_one,h.central]
    exact ⟨(hm j).1,he⟩
  have hhi (j : ℕ) : (F^[j]) x<1-a := by
    by_contra! he
    have hfa : F (1-a)=a^2 :=
      (h.cubic (show 1-a∈Icc a (1-a) from ⟨by linarith,le_rfl⟩)).trans (bridge_ends h.scale).2.1
    have hh := h.falling.antitoneOn (show 1-a∈Ici (0:ℝ) from by change 0≤1-a; linarith)
      (show (F^[j]) x∈Ici (0:ℝ) from (sq_nonneg _).trans (hpos j).le) he
    have ht := hpos (j+1)
    rw [iterate_succ_apply'] at ht
    exact ht.not_ge (hh.trans_eq hfa)
  have hx0 : a^2<x := hpos 0
  refine ⟨⟨?_,hhi 0⟩,h.invariant hx.1,fun j => ?_⟩
  · by_contra! hh
    have hfa : F a=1-a := (h.cubic ⟨le_rfl,by linarith⟩).trans (bridge_ends h.scale).1
    have hh' := h.falling.antitoneOn (show x∈Ici (0:ℝ) from (sq_nonneg a).trans hx0.le)
      hp.le hh
    exact (show F x<1-a from hhi 1).not_ge (hfa.symm.le.trans hh')
  · simpa only [iterate_succ_apply] using hx.2 (j+1)

private theorem gap_expands (h : LinearModel a F) {x y : ℝ}
    (hx : x∈Icc a (1-a)) (hy : y∈Icc a (1-a)) (hxy : x≤y) :
    (41/40)*|x-y|≤|F x-F y| := by
  have hh := (convex_Icc a (1-a)).image_sub_le_mul_sub_of_deriv_le
    h.smooth.continuous.continuousOn (h.smooth.differentiable one_ne_zero).differentiableOn
    (fun t ht => h.gap_bound t (interior_subset ht)) x hx y hy hxy
  rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
  linarith only [hh,le_abs_self (F x-F y)]

theorem LinearModel.unique_survivor (h : LinearModel a F) : (avoids F a 1).Subsingleton := by
  intro x hx y hy
  have hbound (n : ℕ) : |x-y|≤((40:ℝ)/41)^n := by
    induction n generalizing x y with
    | zero =>
      have hu := (h.survivor hx).1
      have hv := (h.survivor hy).1
      rw [pow_zero,abs_le]
      constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2,h.a_pos]
    | succ n ih =>
      obtain ⟨hu,hx'⟩ := h.survivor hx
      obtain ⟨hv,hy'⟩ := h.survivor hy
      have hh : (41/40)*|x-y|≤|F x-F y| := by
        rcases le_total x y with hl|hl
        · exact gap_expands h (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) hl
        · rw [abs_sub_comm x y,abs_sub_comm (F x)]
          exact gap_expands h (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hu) hl
      rw [pow_succ]
      linarith only [hh,ih hx' hy']
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤40/41) (by norm_num))
    (.of_forall hbound)))

theorem LinearModel.countable_pull (h : LinearModel a F) {S : Set ℝ} (hs : S.Countable) (k : ℕ) :
    ((F^[k]) ⁻¹' S).Countable := by
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    let A := (F^[k]) ⁻¹' S
    have hl : (Iic 0 ∩ F ⁻¹' A).Countable :=
      (show MapsTo F (Iic 0 ∩ F ⁻¹' A) A from fun _ ht => ht.2).countable_of_injOn
        (h.rising.injOn.mono inter_subset_left) ih
    have hr : (Ici 0 ∩ F ⁻¹' A).Countable :=
      (show MapsTo F (Ici 0 ∩ F ⁻¹' A) A from fun _ ht => ht.2).countable_of_injOn
        (h.falling.injOn.mono inter_subset_left) ih
    apply (hl.union hr).mono
    intro x hx
    have he : F x∈A := by simpa only [A,mem_preimage,iterate_succ_apply] using hx
    exact (le_total x 0).imp (fun hx => ⟨hx,he⟩) (fun hx => ⟨hx,he⟩)

theorem LinearModel.avoidance_countable (h : LinearModel a F) (n : ℕ) :
    (avoids F a n).Countable := by
  induction n with
  | zero =>
    apply countable_empty.mono
    intro x hx
    exact (hx.2 0 (by simpa using hx.1)).elim
  | succ n ih =>
    have hhit := countable_iUnion (h.countable_pull (ih.image (shrink a)))
    apply (h.unique_survivor.countable.union hhit).mono
    intro x hx
    by_cases hbad : x∈avoids F a 1
    · exact Or.inl hbad
    right
    have hh : ∃ k : ℕ, (F^[k]) x∈shrink a '' core a := by
      by_contra! hh
      exact hbad ⟨hx.1,by simpa only [iterate_one] using hh⟩
    obtain ⟨k,y,hy,he⟩ := hh
    apply mem_iUnion.mpr
    refine ⟨k,y,⟨hy,?_⟩,he⟩
    rintro j ⟨z,hz,hz'⟩
    apply hx.2 (2*j+k)
    refine ⟨z,hz,?_⟩
    rw [iterate_add_apply F,←he,h.bands.step_scale j hy,iterate_succ_apply',hz']

#print axioms LinearModel.unique_survivor
#print axioms LinearModel.countable_pull
#print axioms LinearModel.avoidance_countable

end
end FeigenbaumSpatial
