import Witness.CriticalWord
import Witness.DaughterSign

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

/-- The second half repeats the earlier word except for the first mark. -/
theorem second_half_word {n j : ℕ} (hj : 0<j) (h : j<2^(n+1)) :
    leftWord n j ↔ leftWord (n+1) (j+2^(n+1)) := by
  induction n generalizing j with
  | zero =>
    have he : j=1 := by norm_num at h; omega
    simp [he,leftWord]
  | succ n ih =>
    change (j%2=0 ∧ ¬leftWord n (j/2)) ↔
      ((j+2^(n+1+1))%2=0 ∧ ¬leftWord (n+1) ((j+2^(n+1+1))/2))
    rw [pow_succ (2:ℕ) (n+1)] at h ⊢
    rw [show (j+2^(n+1)*2)%2=j%2 by omega,
        show (j+2^(n+1)*2)/2=j/2+2^(n+1) by omega]
    apply and_congr_right
    intro he
    exact not_congr (ih (by omega) (by omega))

variable {f X : ℝ→ℝ} {c d p b x y : ℝ} {k : ℕ}

/-- A triple on the same monotone pieces stays ordered up to reversal. -/
theorem peak_piece_image (h : AppendixAShape f c d) (hp : p∈Ioo (0:ℝ) 1)
    (hper : IsPeriodicPt (fun z => p*f z) k c)
    (hy : y∈Icc (0:ℝ) 1) (hx : x∈uIcc c y)
    (hs : ∀ j : ℕ, 0<j → j<k →
      ((((fun z => p*f z)^[j]) c≤c ∧ ((fun z => p*f z)^[j]) y≤c) ∨
       (c≤((fun z => p*f z)^[j]) c ∧ c≤((fun z => p*f z)^[j]) y))) :
    ((fun z => p*f z)^[k]) x∈uIcc c (((fun z => p*f z)^[k]) y) := by
  let F := fun z => p*f z
  have hc : c∈Icc (0:ℝ) 1 := Ioo_subset_Icc_self h.peak_interior
  have hmap : MapsTo F (Icc 0 1) (Icc 0 1) := by
    intro z hz
    have hl : 0≤f z := by
      rcases hz.1.eq_or_lt with e|e
      · rw [←e,h.left_zero]
      rcases hz.2.eq_or_lt with e'|e'
      · rw [e',h.right_zero]
      exact (h.interior_positive z ⟨e,e'⟩).le
    have hu : f z≤1 := by
      by_cases e : z=c
      · rw [e,h.peak_value]
      exact (h.strict_peak z hz e).le
    exact ⟨mul_nonneg hp.1.le hl,(mul_le_of_le_one_right hp.1.le hu).trans hp.2.le⟩
  have hiter (j : ℕ) (hj : j≤k) : (F^[j]) x∈uIcc ((F^[j]) c) ((F^[j]) y) := by
    induction j with
    | zero => exact hx
    | succ j ih =>
      have hh := ih (by omega)
      have hsep : ((F^[j]) c≤c ∧ (F^[j]) y≤c) ∨ (c≤(F^[j]) c ∧ c≤(F^[j]) y) := by
        by_cases he : j=0
        · subst j; simp only [iterate_zero_apply,le_refl,true_and]; exact le_total _ _
        exact hs j (by omega) hj
      simp only [iterate_succ_apply']
      rcases hsep with hu|hl
      · have hm : MonotoneOn F (Icc 0 c) :=
          fun _ ha _ hb hab => mul_le_mul_of_nonneg_left (h.increasing.monotoneOn ha hb hab) hp.1.le
        exact (hm.mono (uIcc_subset_Icc ⟨(hmap.iterate j hc).1,hu.1⟩
          ⟨(hmap.iterate j hy).1,hu.2⟩)).mapsTo_uIcc hh
      · have hm : AntitoneOn F (Icc c 1) :=
          fun _ ha _ hb hab => mul_le_mul_of_nonneg_left (h.decreasing.antitoneOn ha hb hab) hp.1.le
        exact (hm.mono (uIcc_subset_Icc ⟨hl.1,(hmap.iterate j hc).2⟩
          ⟨hl.2,(hmap.iterate j hy).2⟩)).mapsTo_uIcc hh
  have he := hiter k le_rfl
  unfold F at he
  rwa [hper.eq] at he

theorem nonnegative_at_fixed_end {g : ℝ→ℝ}
    (hne : x≠c) (hfix : g x=x) (hd : DifferentiableAt ℝ g x)
    (hmap : MapsTo g (uIcc c x) (uIcc c x)) : 0≤deriv g x := by
  obtain ⟨hl,hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt
  rcases hne.lt_or_gt with h|h
  · rw [uIcc_of_ge h.le] at hmap
    apply ge_of_tendsto hr
    filter_upwards [Ioo_mem_nhdsGT h] with t ht
    rw [slope_def_field,hfix]
    exact div_nonneg (sub_nonneg.mpr (hmap (Ioo_subset_Icc_self ht)).1) (sub_nonneg.mpr ht.1.le)
  · rw [uIcc_of_le h.le] at hmap
    apply ge_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsLT h] with t ht
    rw [slope_def_field,hfix]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmap (Ioo_subset_Icc_self ht)).2)
      (sub_nonpos.mpr ht.2.le)

/-- Before reaching the doubled center the marked point lies between
the peak and its own half-return partner. The ordering cannot switch. -/
theorem DaughterArc.between_partner {a : ℝ} (H : DaughterArc f k c p b a X)
    (h : AppendixAShape f c d) (hk : 0<k) (hp : IsPeriodicPt (fun z => p*f z) k c)
    (hfirst : firstNewAfter (fun t x => t*f x) c (k*2) p b) (q : ℝ) (hq : q∈Ioo a b) :
    X q∈uIcc c (physicalCycleReturn f k (q,X q)) := by
  let V := fun t => physicalCycleReturn f k (t,X t)
  have hv : ContinuousOn V (Ioc a b) :=
    (physicalCycleReturn_smooth h.smooth k).continuous.comp_continuousOn (continuousOn_id.prodMk H.arc.cont)
  have hne (t : ℝ) (ht : t∈Ioc a b) : V t-X t≠0 := by
    intro e
    have he : IsPeriodicPt (fun z => t*f z) k (X t) := sub_eq_zero.mp e
    have hle := he.minimalPeriod_le hk
    rw [(H.arc.mark t ht).period] at hle
    omega
  have he := constant_side isPreconnected_Ioc (hv.sub H.arc.cont) hne
    (Ioo_subset_Ioc_self hq) (right_mem_Ioc.mpr H.bounds.2)
  have hb : V b=critRead f c k b := by unfold V; rw [H.arc.center]; rfl
  change V q-X q<0 ↔ V b-X b<0 at he
  rw [hb,H.arc.center,sub_neg,sub_neg,←H.left_side h hk hp hfirst hq] at he
  apply mem_uIcc.mpr
  by_cases heq : X q<c
  · exact Or.inr ⟨(he.mpr heq).le,heq.le⟩
  exact Or.inl ⟨le_of_not_gt heq,le_of_not_gt (mt he.mp heq)⟩

theorem DaughterArc.center_sign {a : ℝ} (H : DaughterArc f k c p b a X)
    (h : AppendixAShape f c d) (j : ℕ) (hj : 0<j) (hj' : j<k*2)
    (t : ℝ) (ht : t∈Ioc a b) :
    physicalCycleReturn f j (t,X t)<c ↔ critRead f c j b<c := by
  let U := fun s => physicalCycleReturn f j (s,X s)
  have hu : ContinuousOn U (Ioc a b) :=
    (physicalCycleReturn_smooth h.smooth j).continuous.comp_continuousOn (continuousOn_id.prodMk H.arc.cont)
  have hn (s : ℝ) (hs : s∈Ioc a b) : U s≠c := by
    rcases hs.2.eq_or_lt with e|e
    · subst s
      intro hfix
      have ha := (H.arc.mark b hs).period
      rw [H.arc.center] at ha
      unfold U at hfix
      rw [H.arc.center] at hfix
      have he : IsPeriodicPt (fun z => b*f z) j c := hfix
      exact hj'.not_ge (ha.symm.trans_le (he.minimalPeriod_le hj))
    exact H.avoids _ ⟨hs.1,e⟩ j
  have he := constant_side isPreconnected_Ioc hu hn ht (right_mem_Ioc.mpr H.bounds.2)
  unfold U at he
  rw [H.arc.center] at he
  exact he

#print axioms second_half_word
#print axioms peak_piece_image
#print axioms nonnegative_at_fixed_end
#print axioms DaughterArc.between_partner
#print axioms DaughterArc.center_sign
end
end FeigenbaumTangency.LanfordFlipBox
