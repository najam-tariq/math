import Witness.ExpandingMiddle
import Witness.PairTrapping

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

theorem no_full_contact_of_conjugacy {f g θ : ℝ→ℝ} {p c d r : ℝ} {J : Set ℝ}
    (H : AppendixAShape f c d) (hp : p∈Ioo (0:ℝ) 1)
    (hslope : StrictSlope g r)
    (h0 : (0:ℝ)∈J) (hc : θ 0=c) (hJ : OrdConnected J)
    (hmap : MapsTo g J J) (hmono : StrictMonoOn θ J)
    (hθ : ∀ y∈J, ∃ v : ℝ, v≠0 ∧ HasDerivAt θ v y)
    (hg : ∀ y∈J, |y|≤r ∧ DifferentiableAt ℝ g y)
    (hcon : ∀ y∈J, θ (g y)=p*f (θ y)) :
    PairBounds (fun z => p*f z) c := by
  intro k hk x hx hper hside
  let M := fun z => p*f z
  have hm : Differentiable ℝ M := (H.smooth.differentiable (by simp [shapeSmoothOrder])).const_mul p
  have hit (j : ℕ) (y : ℝ) (hy : y∈J) : θ ((g^[j]) y)=(M^[j]) (θ y) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply',iterate_succ_apply',←ih]
      exact hcon _ (hmap.iterate j hy)
  have hint := pair_trapped H hp hk hx hper hside
  rw [←hc,←hcon _ h0,←hcon _ (hmap h0)] at hint
  have hl := hmap (hmap h0)
  have hr := hmap h0
  have hlt := (hmono.lt_iff_lt hl hr).mp (hint.1.trans hint.2)
  have hcont : ContinuousOn θ J := by
    intro y hy
    obtain ⟨v,_,hd⟩ := hθ y hy
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨y,hy,he⟩ := intermediate_value_Ioo hlt.le (hcont.mono (hJ.out hl hr)) hint
  have hn : J∈𝓝 y := mem_of_superset (Icc_mem_nhds hy.1 hy.2) (hJ.out hl hr)
  have hyJ := mem_of_mem_nhds hn
  have hpk : minimalPeriod g y=k*2 := by
    have heq : minimalPeriod g y=minimalPeriod M (θ y) := by
      apply minimalPeriod_eq_minimalPeriod_iff.mpr
      intro j
      change (g^[j]) y=y ↔ (M^[j]) (θ y)=θ y
      rw [←hit j y hyJ]
      exact ⟨congrArg θ,fun h => hmono.injOn (hmap.iterate j hyJ) hyJ h⟩
    rw [he] at heq
    exact heq.trans hper
  have hs : PairedSides g 0 y k := by
    intro j hj hmem
    apply hside j hj
    change c∈uIcc ((M^[j]) x) ((M^[j+k]) x)
    rw [←he,←hit j y hyJ,←hit (j+k) y hyJ,←hc]
    exact (hmono.monotoneOn.mono
      (hJ.uIcc_subset (hmap.iterate j hyJ) (hmap.iterate (j+k) hyJ))).mapsTo_uIcc hmem
  constructor
  · obtain ⟨μ,hμ,hd⟩ := hslope.pair_orbit hk hpk hs (fun j => hg _ (hmap.iterate j hyJ))
    obtain ⟨v,hv,hθd⟩ := hθ y hyJ
    have hdM := (neutral_transport hn hmap hmono.injOn hcon hθd hv hm hpk hd).2
    rw [he] at hdM
    exact hdM.deriv.trans_lt hμ

  intro z hz hpz
  have hw := hmap.iterate k hyJ
  have hI := hJ.uIcc_subset hyJ hw
  change z∈uIoo x ((M^[k]) x) at hz
  rw [←he,←hit k y hyJ] at hz
  obtain ⟨u,hu,huθ⟩ := intermediate_value_uIcc (hcont.mono hI) (uIoo_subset_uIcc_self hz)
  have huJ := hI hu
  have hn1 : u≠y := fun e => left_notMem_uIoo (by rwa [←huθ,e] at hz)
  have hn2 : u≠(g^[k]) y := fun e => right_notMem_uIoo (by rwa [←huθ,e] at hz)
  have hu' : u∈uIoo y ((g^[k]) y) := by
    rcases mem_uIcc.mp hu with ht|ht
    · exact mem_uIoo_of_lt (ht.1.lt_of_ne hn1.symm) (ht.2.lt_of_ne hn2)
    · exact mem_uIoo_of_gt (ht.1.lt_of_ne hn2.symm) (ht.2.lt_of_ne hn1)
  have hnU : J∈𝓝 u := mem_of_superset (Icc_mem_nhds hu'.1 hu'.2) hI
  have hpk' : minimalPeriod g u=k := by
    have het : minimalPeriod g u=minimalPeriod M (θ u) := by
      apply minimalPeriod_eq_minimalPeriod_iff.mpr
      intro j
      change (g^[j]) u=u ↔ (M^[j]) (θ u)=θ u
      rw [←hit j u huJ]
      exact ⟨congrArg θ,fun h => hmono.injOn (hmap.iterate j huJ) huJ h⟩
    rw [huθ] at het
    exact het.trans hpz
  have hperU : IsPeriodicPt g k u := by rw [←hpk']; exact isPeriodicPt_minimalPeriod _ _
  have hreg (j : ℕ) := (hg _ (hmap.iterate j huJ)).2
  have hgt := hslope.expand_middle hk hpk hs (fun j => (hg _ (hmap.iterate j hyJ)).1)
    hu' hperU hreg
  have hdiff (j : ℕ) : DifferentiableAt ℝ (g^[j]) u := by
    induction j with
    | zero => exact differentiableAt_id
    | succ i ih => rw [iterate_succ']; exact (hreg i).comp _ ih
  obtain ⟨v,hv,hθd⟩ := hθ u huJ
  have hdM := (neutral_transport hnU hmap hmono.injOn hcon hθd hv hm hpk' (hdiff k).hasDerivAt).2
  rw [huθ] at hdM
  change 1 < |deriv (M^[k]) z|
  rwa [hdM.deriv]

#print axioms no_full_contact_of_conjugacy
end
end FeigenbaumTangency.LanfordFlipBox
