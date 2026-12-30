import Witness.OldArcJoin
import Witness.ExpandingMiddle

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

variable {f X Y : ℝ→ℝ} {a b c d t p : ℝ} {k n : ℕ}

private theorem exchanged_straddle {g : ℝ→ℝ} {x y z : ℝ} {S : Set ℝ}
    (h : AntitoneOn g S) (hx : x∈S) (hy : y∈S) (hz : z∈S)
    (he : g x=y) (he' : g y=x) (hf : g z=z) (hne : x≠y) : z∈uIoo x y := by
  have hlow : min x y<z := by
    by_contra! hh
    obtain ⟨h1,h2⟩ := le_min_iff.mp hh
    have h3 := h hz hx h1
    have h4 := h hz hy h2
    rw [he,hf] at h3
    rw [he',hf] at h4
    exact hne ((h4.antisymm h1).trans (h2.antisymm h3))
  have hhigh : z < max x y := by
    by_contra! hh
    obtain ⟨h1,h2⟩ := max_le_iff.mp hh
    have h3 := h hx hz h1
    have h4 := h hy hz h2
    rw [he,hf] at h3
    rw [he',hf] at h4
    exact hne ((h1.antisymm h4).trans (h3.antisymm h2))
  exact ⟨hlow,hhigh⟩

theorem JoinedCycles.daughter_matches (J : JoinedCycles f k c p b a Y X)
    (h : AppendixAShape f c d) (ht : t∈Ioo a b) :
    Matches f c a (Y a) k t (X t) := by
  refine ⟨Ioo_subset_Icc_self (J.daughter.inside t (Ioo_subset_Ioc_self ht)),?_⟩
  intro j hj
  let V := fun q => physicalCycleReturn f j (q,X q)
  have hId : Tendsto (fun q : ℝ => q) (𝓝[>] a) (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hV : Tendsto V (𝓝[>] a) (𝓝 (physicalCycleReturn f j (a,Y a))) :=
    (physicalCycleReturn_smooth h.smooth j).continuous.continuousAt.tendsto.comp
      (hId.prodMk_nhds J.marked_limit)
  have hs : ∀ᶠ q in 𝓝[>] a, V q<c ↔ V t<c := by
    filter_upwards [Ioo_mem_nhdsGT J.interior.2] with q hq
    by_cases e : j=0
    · subst j
      exact (J.side q hq).trans (J.side t ht).symm
    have hsign := J.daughter.center_sign h j (by omega) (by omega)
    exact (hsign q (Ioo_subset_Ioc_self hq)).trans (hsign t (Ioo_subset_Ioc_self ht)).symm
  by_cases he : V t<c
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he.le)
      (sub_nonpos.mpr (le_of_tendsto hV (hs.mono fun _ e => (e.mpr he).le)))
  · exact mul_nonneg (sub_nonneg.mpr (le_of_not_gt he))
      (sub_nonneg.mpr (ge_of_tendsto hV (hs.mono fun _ e => le_of_not_gt (mt e.mp he))))

theorem Matches.partner {x z : ℝ} (hm : Matches f c a z k t x)
    (h : AppendixAShape f c d) (ht : t∈Ioo (0:ℝ) 1)
    (hs : PairedSides (fun u => t*f u) c x k) :
    Matches f c a z k t (physicalCycleReturn f k (t,x)) := by
  refine ⟨(unit_maps h ht).iterate k hm.1,?_⟩
  intro j hj
  let g := fun u => t*f u
  let A := (g^[j]) x
  let B := (g^[j+k]) x
  have he : c ∉ uIcc A B := hs j hj
  have hne : A-c≠0 := sub_ne_zero.mpr (fun e => he (e ▸ left_mem_uIcc))
  have hpos : 0≤(A-c)*(B-c) := by
    by_contra! hneg
    rcases mul_neg_iff.mp hneg with h'|h'
    · exact he (mem_uIcc.mpr (.inr ⟨(sub_neg.mp h'.2).le,(sub_pos.mp h'.1).le⟩))
    · exact he (mem_uIcc.mpr (.inl ⟨(sub_neg.mp h'.1).le,(sub_pos.mp h'.2).le⟩))
  let C := physicalCycleReturn f j (a,z)
  have hmul : 0≤(A-c)*(C-c) := hm.2 j hj
  change 0≤((g^[j]) ((g^[k]) x)-c)*(C-c)
  rw [←iterate_add_apply]
  change 0≤(B-c)*(C-c)
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero hne)
  convert mul_nonneg hpos hmul using 1
  ring

/-- The doubled pair straddles the old mark, which is strictly
repelling on the entire open interval from the join to the center. -/
theorem JoinedCycles.after (J : JoinedCycles f (2^(n+1)) c p b a Y X)
    (h : AppendixAShape f c d) (h0 : 0<p) (h1 : b<1)
    (hb : minimalPeriod (fun u => b*f u) c=2^(n+1)*2)
    (hfirst : firstNewAfter (fun t x => t*f x) c (2^(n+1)*2) p b)
    (hR : ReadsWord (fun u => b*f u) c (n+1))
    (hPairs : ∀ t∈Ioo p b, PairBounds (fun u => t*f u) c)
    (t : ℝ) (ht : t∈Ioo a b) :
    Y t∈uIoo (X t) (physicalCycleReturn f (2^(n+1)) (t,X t)) ∧
      cycleSlope f (2^(n+1)) (t,Y t)< -1 := by
  let k := (2:ℕ)^(n+1)
  let F := fun u => t*f u
  have hk : 1<k := one_lt_pow₀ (by decide) (by omega)
  have ha := J.interior
  have ht' : t∈Ioo p b := ⟨ha.1.trans ht.1,ht.2⟩
  have hti := Ioo_subset_Icc_self ht'
  have hpar : t∈Ioo (0:ℝ) 1 := ⟨h0.trans ht'.1,ht'.2.trans h1⟩
  have hpa := J.old.fixed a (Ioo_subset_Icc_self ha)
  have R : ReversingOrbit f c a (Y a) k :=
    ⟨⟨h0.trans ha.1,ha.2.trans h1⟩,(J.itinerary _ (Ioo_subset_Icc_self ha)).1,
      J.old.period _ (Ioo_subset_Icc_self ha),
      fun j _ => avoids_in_gap hfirst hb hk (Ioo_subset_Ioc_self ha) hpa j,
      J.neutral.trans_lt (by norm_num)⟩
  have hs := J.daughter.paired_sides h hR J.side ht
  have hxm := J.daughter_matches h ht
  have hvm := hxm.partner h hpar hs
  have hper : minimalPeriod F (X t)=k*2 := (J.daughter.arc.mark _ (Ioo_subset_Ioc_self ht)).period
  have he : (F^[k]) ((F^[k]) (X t))=X t := by
    have hfix := isPeriodicPt_minimalPeriod F (X t)
    rw [hper] at hfix
    change (F^[k*2]) (X t)=X t at hfix
    rw [iterate_mul,iterate_succ_apply',iterate_one] at hfix
    exact hfix
  have hne : X t≠(F^[k]) (X t) := by
    intro e
    have hshort : IsPeriodicPt F k (X t) := e.symm
    have hle := hshort.minimalPeriod_le (by omega)
    omega
  have hstr : Y t∈uIoo (X t) ((F^[k]) (X t)) :=
    exchanged_straddle (R.anti h hk hpar) hxm hvm (J.itinerary _ hti) rfl he (J.old.fixed _ hti) hne
  have hgt := (hPairs t ht' k (by omega) (X t) hxm.1 hper hs).2 (Y t) hstr (J.old.period _ hti)
  change 1 < |cycleSlope f k (t,Y t)| at hgt
  rw [abs_of_nonpos (J.old.slope _ hti)] at hgt
  exact ⟨hstr,lt_neg.mp hgt⟩

#print axioms JoinedCycles.daughter_matches
#print axioms Matches.partner
#print axioms JoinedCycles.after
end
end FeigenbaumTangency.LanfordFlipBox
