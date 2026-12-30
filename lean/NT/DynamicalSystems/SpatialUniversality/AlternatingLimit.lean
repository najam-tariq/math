import NT.DynamicalSystems.SpatialUniversality.AlternatingRoots

namespace FeigenbaumSpatial.Parameter
open Set Filter Function
open scoped Topology
noncomputable section

variable {f : ℝ→ℝ} {c b s : ℝ}

theorem first_below_alternating (hf : ContDiff ℝ 1 f) (hc : deriv f c=0)
    (hseed : leastPeriodAt f c s=1) (hs : s<b) (hb : Alternating f c b) :
    let A := firstSequence f c s
    (∀ n, leastPeriodAt f c (A n)=2^n ∧ A n<b) ∧
    ∀ n, IsLeast (after f c (2^(n+1)) (A n)) (A (n+1)) := by
  intro A
  have step (n : ℕ) (hi : leastPeriodAt f c (A n)=2^n ∧ A n<b) :
      IsLeast (after f c (2^(n+1)) (A n)) (A (n+1)) ∧ A (n+1)<b := by
    obtain ⟨t,ht,he⟩ := next_exact_below_alternating hf hc hb hi.2 hi.1
    obtain ⟨u,hu,hut⟩ := exists_first_in_bracket hf hc ht.1
      (pow_two_strictMono (Nat.lt_succ_self n)) hi.1 he
    have hae : A (n+1)=u := hu.csInf_eq
    exact ⟨hae.symm ▸ hu,hae.trans_le hut |>.trans_lt ht.2⟩
  have main (n : ℕ) : leastPeriodAt f c (A n)=2^n ∧ A n<b := by
    induction n with
    | zero => exact ⟨hseed,hs⟩
    | succ n ih => exact ⟨(step n ih).1.1.2,(step n ih).2⟩
  exact ⟨main,fun n => (step n (main n)).1⟩

def RawSelection (f : ℝ→ℝ) (c : ℝ) (A : ℕ→ℝ) : Prop :=
  ∀ n, IsLeast (rawAfter f c (2^(n+1)) (A n)) (A (n+1))

/-- Because the periods double, checking the old return alone on
the open gap excludes *all* proper-divisor recrossings. -/
theorem raw_iff_old_nonzero {A : ℕ→ℝ}
    (hA : ∀ n, IsLeast (after f c (2^(n+1)) (A n)) (A (n+1))) :
    RawSelection f c A ↔ ∀ n, ∀ t∈Ioo (A n) (A (n+1)), signedReturn f c n t≠0 := by
  constructor
  · intro h n t ht he
    exact ht.2.not_ge ((h n).2 ⟨ht.1,(signed_zero.mp he).trans_dvd
      (pow_dvd_pow 2 (Nat.le_succ n))⟩)
  · intro h n
    apply (first_raw_iff_no_shorter_recrossing (by positivity) (hA n)).mpr
    rintro t ht ⟨d,_,hsmall,hdiv,hper⟩
    obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
    have hkn : k≤n := Nat.le_of_lt_succ (pow_two_strictMono.lt_iff_lt.mp hsmall)
    exact h n t ht (signed_zero.mpr (hper.trans_dvd (pow_dvd_pow _ hkn)))

theorem raw_no_return_before_limit {A : ℕ→ℝ} {L : ℝ}
    (ha : ∀ n, leastPeriodAt f c (A n)=2^n)
    (hm : StrictMono A) (hr : RawSelection f c A) (hl : Tendsto A atTop (𝓝 L))
    (n : ℕ) (t : ℝ) (ht : t∈Ioo (A n) L) : signedReturn f c n t≠0 := by
  intro hz
  have ex : ∃ m, t≤A m := (hl.eventually (lt_mem_nhds ht.2)).exists.imp fun _ h => h.le
  let m := Nat.find ex
  have htm : t≤A m := Nat.find_spec ex
  have hnm : n< m := hm.lt_iff_lt.mp (ht.1.trans_le htm)
  have hper := (signed_zero.mp hz).trans_dvd (pow_dvd_pow 2 hnm.le)
  have he : t=A m := by
    have hlt : A (m-1)<t := lt_of_not_ge (Nat.find_min ex (show m-1< m by omega))
    have hi := hr (m-1)
    rw [show m-1+1=m by omega] at hi
    exact le_antisymm htm (hi.2 ⟨hlt,hper⟩)
  rw [he] at hz
  have hle : leastPeriodAt f c (A m)≤2^n := (signed_zero.mp hz).minimalPeriod_le (by positivity)
  rw [ha] at hle
  exact (pow_two_strictMono hnm).not_ge hle

private theorem positive_on_gap {D : ℝ→ℝ} {x y : ℝ} (hd : Continuous D)
    (hxy : x≤y) (hy : 0<D y) (hn : ∀ z∈Ico x y, D z≠0) : 0<D x := by
  by_contra! h
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hxy hd.continuousOn
    (show (0:ℝ)∈Icc (D x) (D y) from ⟨h,hy.le⟩)
  exact hn z ⟨hz.1,lt_of_le_of_ne hz.2 (fun eq => hy.ne' (eq ▸ he))⟩ he

/-- A literal first-zero test using signs of the actual dyadic returns.
No realization, interpolation or least-word premise is required. -/
theorem literal_limit_iff (hf : ContDiff ℝ 1 f) (hc : deriv f c=0)
    (hseed : leastPeriodAt f c s=1) (hs : s<b) (hb : Alternating f c b) :
    let A := firstSequence f c s
    (Tendsto A atTop (𝓝 b) ∧ RawSelection f c A) ↔
      (∀ p∈Ioo s b, ¬Alternating f c p) ∧
      (∀ n, 0<signedReturn f c n (A (n+1))) ∧
      (∀ n, ∀ t∈Ioo (A n) (A (n+1)), signedReturn f c n t≠0) := by
  intro A
  obtain ⟨ha,hfirst⟩ := first_below_alternating hf hc hseed hs hb
  have hper (n : ℕ) : leastPeriodAt f c (A n)=2^n := (ha n).1
  have hm : StrictMono A := strictMono_nat_of_lt_succ fun n => (hfirst n).1.1
  constructor
  · rintro ⟨ht,hr⟩
    refine ⟨?_,?_,(raw_iff_old_nonzero hfirst).mp hr⟩
    · intro p hp h
      have he := (first_below_alternating hf hc hseed hp.1 h).1
      exact hp.2.not_ge (le_of_tendsto ht (.of_forall fun n => (he n).2.le))
    · intro n
      apply positive_on_gap (signed_continuous hf.continuous c n) (ha (n+1)).2.le (hb n)
      exact fun t hi => raw_no_return_before_limit hper hm hr ht n t
        ⟨(hm (Nat.lt_succ_self n)).trans_le hi.1,hi.2⟩
  · rintro ⟨he,hp,hn⟩
    have hr := (raw_iff_old_nonzero hfirst).mpr hn
    have hbd : BddAbove (range A) := ⟨b,forall_mem_range.mpr fun n => (ha n).2.le⟩
    let L := ⨆ n, A n
    have hlim : Tendsto A atTop (𝓝 L) := tendsto_atTop_ciSup hm.monotone hbd
    have hlt (n : ℕ) : A n<L := (hm (Nat.lt_succ_self n)).trans_le (le_ciSup hbd _)
    have hl : L≤b := ciSup_le fun n => (ha n).2.le
    refine ⟨?_,hr⟩
    suffices eq : L=b from eq ▸ hlim
    by_contra hne
    apply he L ⟨hlt 0,lt_of_le_of_ne hl hne⟩
    intro n
    have hneL : signedReturn f c n L≠0 := fun hz =>
      unbounded_period_limit_nonperiodic hf hc hlim hper _ (by positivity) (signed_zero.mp hz)
    have hle : 0≤ signedReturn f c n L := by
      by_contra! hneg
      obtain ⟨t,ht,heq⟩ := intermediate_value_Ioo' (hlt (n+1)).le
        (signed_continuous hf.continuous c n).continuousOn
        (show (0:ℝ)∈Ioo (signedReturn f c n L) (signedReturn f c n (A (n+1))) from ⟨hneg,hp n⟩)
      exact raw_no_return_before_limit hper hm hr hlim n t
        ⟨(hm (Nat.lt_succ_self n)).trans ht.1,ht.2⟩ heq
    exact lt_of_le_of_ne hle hneL.symm

#print axioms first_below_alternating
#print axioms raw_iff_old_nonzero
#print axioms raw_no_return_before_limit
#print axioms literal_limit_iff
end
end FeigenbaumSpatial.Parameter
