import Witness.AttractingGerms

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

variable {f : ℝ→ℝ} {n : ℕ} {a x : ℝ} {q y : ℕ→ℝ}

private theorem exchanged_slope {g : ℝ→ℝ} (hg : Differentiable ℝ g)
    {r s : ℝ} (hrs : r≠s) (hr : g r=s) (hs : g s=r) :
    ∃ z∈Icc (min r s) (max r s), deriv g z= -1 := by
  have aux (u v : ℝ) (h : u<v) (hu : g u=v) (hv : g v=u) :
      ∃ z∈Icc u v, deriv g z= -1 := by
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope g h hg.continuous.continuousOn hg.differentiableOn
    refine ⟨z,Ioo_subset_Icc_self hz,?_⟩
    rw [he,hu,hv,div_eq_iff (sub_pos.mpr h).ne']
    ring
  rcases hrs.lt_or_gt with h|h
  · rw [min_eq_left h.le,max_eq_right h.le]
    exact aux r s h hr hs
  · rw [min_eq_right h.le,max_eq_left h.le]
    exact aux s r h hs hr

theorem return_square_slope {g : ℝ→ℝ} (hg : Differentiable ℝ g) {k : ℕ}
    (hp : IsPeriodicPt g k x) :
    deriv (g^[k*2]) x=deriv (g^[k]) x * deriv (g^[k]) x := by
  rw [iterate_mul,iterate_succ',iterate_one,deriv_comp x (hg.iterate k _) (hg.iterate k _),hp.eq]

private theorem exact_half {g : ℝ→ℝ} (hg : Differentiable ℝ g)
    (h : IsPeriodicPt g (2^n) x) (hd : deriv (g^[2^n]) x= -1) :
    minimalPeriod g x=2^n := by
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h.minimalPeriod_dvd
  rcases hj.eq_or_lt with e|e
  · rwa [e] at he
  have hk : IsPeriodicPt g (2^(n-1)) x :=
    isPeriodicPt_iff_minimalPeriod_dvd.mpr (he.symm ▸ pow_dvd_pow 2 (show j≤n-1 by omega))
  have hh := return_square_slope hg hk
  rw [←pow_succ,show n-1+1=n by omega,hd] at hh
  nlinarith only [hh,sq_nonneg (deriv (g^[2^(n-1)]) x)]

/-- No loss by two or more dyadic levels is possible. If an exact
doubled orbit loses period in the limit, the two exchanged points
coalesce and the limiting half-return has slope minus one. -/
theorem dyadic_period_limit (hf : ContDiff ℝ shapeSmoothOrder f)
    (hq : Tendsto q atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 x))
    (hper : ∀ j, minimalPeriod (fun z => q j*f z) (y j)=2^(n+1)) :
    minimalPeriod (fun z => a*f z) x=2^(n+1) ∨
      (minimalPeriod (fun z => a*f z) x=2^n ∧
       cycleSlope f (2^n) (a,x)= -1 ∧ cycleSlope f (2^(n+1)) (a,x)=1) := by
  let F := fun p z => p*f z
  let k := (2:ℕ)^n
  let v := fun j => ((F (q j))^[k]) (y j)
  have hf' (p : ℝ) : Differentiable ℝ (F p) :=
    (hf.differentiable (by simp [shapeSmoothOrder])).const_mul p
  have hc (m : ℕ) : Tendsto (fun j => ((F (q j))^[m]) (y j)) atTop (𝓝 (((F a)^[m]) x)) :=
    (physicalCycleReturn_smooth hf m).continuous.continuousAt.tendsto.comp (hq.prodMk_nhds hy)
  have hp (j : ℕ) : IsPeriodicPt (F (q j)) (2^(n+1)) (y j) := by
    rw [←hper j]
    exact isPeriodicPt_minimalPeriod _ _
  have hlim : IsPeriodicPt (F a) (2^(n+1)) x :=
    tendsto_nhds_unique (hc (2^(n+1))) (hy.congr (fun j => (hp j).eq.symm))
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hlim.minimalPeriod_dvd
  rcases hi.eq_or_lt with e|e
  · exact Or.inl (he.trans (congrArg (fun i : ℕ => (2:ℕ)^i) e))
  right
  have hh : IsPeriodicPt (F a) k x := isPeriodicPt_iff_minimalPeriod_dvd.mpr
    (he.symm ▸ pow_dvd_pow 2 (show i≤n by omega))
  have hv : Tendsto v atTop (𝓝 x) := by
    have h := hc k
    rw [hh.eq] at h
    exact h
  have hw (j : ℕ) : ∃ z∈Icc (min (y j) (v j)) (max (y j) (v j)),
      cycleSlope f k (q j,z)= -1 := by
    have hdiff : y j≠v j := by
      intro e'
      have hsmall : IsPeriodicPt (F (q j)) k (y j) := e'.symm
      have hle := hsmall.minimalPeriod_le (by unfold k; positivity)
      change minimalPeriod (fun z => q j*f z) (y j)≤2^n at hle
      rw [hper j,pow_succ] at hle
      have hpos : 0<(2:ℕ)^n := by positivity
      omega
    have hex : ((F (q j))^[k]) (v j)=y j := by
      have h := (hp j).eq
      rw [pow_succ,iterate_mul,iterate_succ_apply',iterate_one] at h
      exact h
    exact exchanged_slope ((hf' (q j)).iterate k) hdiff rfl hex
  choose z hz hd using hw
  have hz' : Tendsto z atTop (𝓝 x) := by
    have hu := hy.max hv
    have hl := hy.min hv
    rw [max_self] at hu
    rw [min_self] at hl
    exact hl.squeeze hu (fun j => (hz j).1) (fun j => (hz j).2)
  have hminus : cycleSlope f k (a,x)= -1 :=
    tendsto_nhds_unique ((cycleSlope_continuous hf k).continuousAt.tendsto.comp (hq.prodMk_nhds hz'))
      (tendsto_const_nhds.congr (fun j => (hd j).symm))
  change deriv ((F a)^[2^n]) x= -1 at hminus
  refine ⟨exact_half (hf' a) hh hminus,hminus,?_⟩
  change deriv ((F a)^[2^(n+1)]) x=1
  rw [pow_succ,return_square_slope (hf' a) hh,hminus]
  norm_num

#print axioms dyadic_period_limit
#print axioms return_square_slope
end
end FeigenbaumTangency.LanfordFlipBox
