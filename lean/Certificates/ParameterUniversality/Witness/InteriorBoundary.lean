import Witness.CenterOrder

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

variable {f X : ℝ→ℝ} {c d p b a : ℝ} {n : ℕ}

theorem DaughterArc.interior (H : DaughterArc f (2^(n+1)) c p b a X)
    (h : AppendixAShape f c d) (hp : p∈Ioo (0:ℝ) 1)
    (hper : minimalPeriod (fun z => p*f z) c=2^(n+1))
    (hfirst : firstNewAfter (fun t x => t*f x) c (2^(n+1)*2) p b)
    (hL : ReadsWord (fun z => p*f z) c n) (hR : ReadsWord (fun z => b*f z) c (n+1)) :
    p<a := by
  refine H.bounds.1.lt_of_ne fun e => ?_
  subst a
  let k := (2:ℕ)^(n+1)
  have hk : 0<k := by unfold k; positivity
  let F := fun z => p*f z
  have hpc : IsPeriodicPt F k c := by rw [show k=minimalPeriod F c from hper.symm]; exact isPeriodicPt_minimalPeriod _ _
  obtain ⟨x,hx,q,_,hmem,hl,hy⟩ := H.cluster
  have hlim := H.limits q x (fun j => Ioo_subset_Ioc_self (hmem j)) hl hy
  let y := (F^[k]) x
  have hperx : IsPeriodicPt F (k*2) x := by
    rcases hlim with hh|hh
    · rw [←hh.1]; exact isPeriodicPt_minimalPeriod _ _
    · rw [show k=minimalPeriod F x from hh.1.symm]; exact (isPeriodicPt_minimalPeriod _ _).mul_const 2
  have hyx : (F^[k]) y=x := by
    have h := hperx.eq
    rw [iterate_mul,iterate_succ_apply',iterate_one] at h
    exact h
  let V := fun j i => physicalCycleReturn f j (q i,X (q i))
  have hv (j : ℕ) : Tendsto (V j) atTop (𝓝 ((F^[j]) x)) :=
    (physicalCycleReturn_smooth h.smooth j).continuous.continuousAt.tendsto.comp (hl.prodMk_nhds hy)
  have hbetween : x∈uIcc c y := by
    have hbt (i : ℕ) : X (q i)∈uIcc c (V k i) :=
      H.between_partner h hk hpc hfirst _ (hmem i)
    have hc : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
    exact ⟨le_of_tendsto_of_tendsto' (hc.min (hv k)) hy (fun i => (hbt i).1),
      le_of_tendsto_of_tendsto' hy (hc.max (hv k)) (fun i => (hbt i).2)⟩
  have hside (j : ℕ) (hj : 0<j) (hj' : j<k) :
      ((F^[j]) c≤c ∧ (F^[j]) y≤c) ∨ (c≤(F^[j]) c ∧ c≤(F^[j]) y) := by
    have he (i : ℕ) : V (j+k) i<c ↔ (F^[j]) c<c :=
      (H.center_sign h (j+k) (by omega) (by change j+k<k*2; omega) _ (Ioo_subset_Ioc_self (hmem i))).trans
        ((hR (j+k) (by omega) (by rw [pow_succ (2:ℕ) (n+1)]; change j+k<k*2; omega)).trans
          ((second_half_word hj hj').symm.trans (hL j hj hj').symm))
    have hlim := hv (j+k)
    rw [iterate_add_apply] at hlim
    by_cases hlt : (F^[j]) c<c
    · exact .inl ⟨hlt.le,le_of_tendsto hlim (.of_forall fun i => ((he i).mpr hlt).le)⟩
    · exact .inr ⟨le_of_not_gt hlt,ge_of_tendsto hlim (.of_forall fun i =>
        le_of_not_gt (mt (he i).mp hlt))⟩
  have hm : MapsTo F (Icc 0 1) (Icc 0 1) := by
    intro z hz
    have hle : 0≤f z := by
      rcases hz.1.eq_or_lt with e|e
      · rw [←e,h.left_zero]
      rcases hz.2.eq_or_lt with e'|e'
      · rw [e',h.right_zero]
      exact (h.interior_positive z ⟨e,e'⟩).le
    have hu : f z≤1 := by
      by_cases e : z=c
      · rw [e,h.peak_value]
      exact (h.strict_peak z hz e).le
    exact ⟨mul_nonneg hp.1.le hle,(mul_le_of_le_one_right hp.1.le hu).trans hp.2.le⟩
  have hys : y∈Icc (0:ℝ) 1 := hm.iterate k hx
  have hbt : y∈uIcc c x := by
    have he := peak_piece_image h hp hpc hys hbetween hside
    change y∈uIcc c ((F^[k]) y) at he
    rwa [hyx] at he
  have heq : x=y := by
    rcases mem_uIcc.mp hbt with he|he <;> rcases mem_uIcc.mp hbetween with hx'|hx' <;>
      linarith only [he.1,he.2,hx'.1,hx'.2]
  have hshort : IsPeriodicPt F k x := heq.symm
  rcases hlim with hh|hh
  · have hl' := hshort.minimalPeriod_le hk
    have he : minimalPeriod F x=k*2 := hh.1
    omega
  · have hneq : x≠c := by
      intro e
      have hmx := hh.2.1
      rw [e] at hmx
      have hd : cycleSlope f k (p,c)=0 := (h.superstable_center hk hpc).1.deriv
      exact (by norm_num : (0:ℝ)≠ -1) (hd.symm.trans hmx)
    have hkeep : MapsTo (F^[k]) (uIcc c x) (uIcc c x) := by
      intro z hz
      have hz' : z∈uIcc c y := heq ▸ hz
      have ht := peak_piece_image h hp hpc hys hz' hside
      change (F^[k]) z∈uIcc c ((F^[k]) y) at ht
      rwa [hyx] at ht
    have hd : Differentiable ℝ F :=
      (h.smooth.differentiable (by simp [shapeSmoothOrder])).const_mul p
    have hge := nonnegative_at_fixed_end hneq hshort.eq (hd.iterate k x) hkeep
    have hminus : deriv (F^[k]) x= -1 := hh.2.1
    linarith only [hminus,hge]

/-- The attracting interval terminates strictly inside the parameter
gap, and the doubled multiplier converges along the entire graph. -/
def InteriorContinuation (f : ℝ→ℝ) (k : ℕ) (c p b : ℝ) : Prop :=
  ∃ a∈Ioo p b, ∃ X, DaughterArc f k c p b a X ∧
    (∀ t∈Ioo a b, X t<c ↔ critRead f c k b<c) ∧
    (∀ t∈Ioc a b, cycleSlope f (k*2) (t,X t)∈Ico (0:ℝ) 1) ∧
    Tendsto (fun t => cycleSlope f (k*2) (t,X t)) (𝓝[>] a) (𝓝 1) ∧
    ∀ (q : ℕ→ℝ) (x : ℝ), (∀ j, q j∈Ioc a b) → Tendsto q atTop (𝓝 a) →
      Tendsto (X ∘ q) atTop (𝓝 x) → x≠c ∧ cycleSlope f (k*2) (a,x)=1 ∧
      (minimalPeriod (fun z => a*f z) x=k*2 ∨
       (minimalPeriod (fun z => a*f z) x=k ∧ cycleSlope f k (a,x)= -1))

theorem interior_continuation (h : AppendixAShape f c d) (hp : p∈Ioo (0:ℝ) 1)
    (hper : minimalPeriod (fun z => p*f z) c=2^(n+1))
    (hfirst : firstNewAfter (fun t x => t*f x) c (2^(n+1)*2) p b)
    (hL : ReadsWord (fun z => p*f z) c n) (hR : ReadsWord (fun z => b*f z) c (n+1))
    (hback : BackwardContinuation f (2^(n+1)) c p b) :
    InteriorContinuation f (2^(n+1)) c p b := by
  obtain ⟨a,X,H,hside,hsign,hlim⟩ := hback
  have hi := H.interior h hp hper hfirst hL hR
  let m := (2:ℕ)^(n+1)*2
  have hone (q : ℕ→ℝ) (x : ℝ) (hq : ∀ j, q j∈Ioc a b) (ht : Tendsto q atTop (𝓝 a))
      (hx : Tendsto (X ∘ q) atTop (𝓝 x)) : cycleSlope f m (a,x)=1 := by
    rcases (hlim q x hq ht hx).2 with hh|hh
    · exact hh.2.resolve_left hi.ne'
    · exact hh.2.2
  refine ⟨a,⟨hi,H.bounds.2⟩,X,H,hside,hsign,?_,?_⟩
  · by_contra hn
    obtain ⟨s,hs,hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
    have hint : ∀ᶠ t in 𝓝[>] a, t∈Ioc a b :=
      mem_of_superset (Ioo_mem_nhdsGT H.bounds.2) Ioo_subset_Ioc_self
    obtain ⟨q,hq,he⟩ := exists_seq_forall_of_frequently (hbad.and_eventually hint)
    obtain ⟨x,_,φ,hφ,hx⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).tendsto_subseq
      (x:=X ∘ q) (fun j => Ioo_subset_Icc_self (H.inside _ (he j).2))
    have ht : Tendsto (q ∘ φ) atTop (𝓝 a) :=
      (hq.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop
    have hd : Tendsto (fun i => cycleSlope f m (q (φ i),X (q (φ i)))) atTop
        (𝓝 (cycleSlope f m (a,x))) :=
      (cycleSlope_continuous h.smooth m).continuousAt.tendsto.comp (ht.prodMk_nhds hx)
    rw [hone _ x (fun j => (he (φ j)).2) ht hx] at hd
    obtain ⟨j,hj⟩ := (hd.eventually_mem hs).exists
    exact (he (φ j)).1 hj
  · intro q x hq ht hx
    obtain ⟨hne,hh⟩ := hlim q x hq ht hx
    exact ⟨hne,hone q x hq ht hx,hh.imp (fun h => h.1) (fun h => ⟨h.1,h.2.1⟩)⟩

#print axioms DaughterArc.interior
#print axioms interior_continuation
end
end FeigenbaumTangency.LanfordFlipBox
