import NT.DynamicalSystems.BasinCrisis.ReferenceTrap
import Mathlib.Dynamics.Ergodic.AddCircle

namespace BasinCrisis

open Set Function Filter MeasureTheory
open scoped Topology

local instance : Fact ((0:ℝ)<1) := ⟨zero_lt_one⟩

def Enters {X : Type*} (F : X→X) (B : Set X) : Set X :=
  {s | ∃ n : ℕ, (F^[n]) s∈B}

theorem enters_disjoint {X : Type*} {F : X→X} {B L : Set X} (hBL : Disjoint B L)
    (hB : MapsTo F B B) (hL : MapsTo F L L) : Disjoint (Enters F B) (Enters F L) := by
  apply disjoint_left.mpr
  rintro s ⟨n,hn⟩ ⟨m,hm⟩
  obtain hnm|hmn := le_total n m
  · have hn' := (hB.iterate (m-n)) hn
    rw [← iterate_add_apply F] at hn'
    have he : m-n+n=m := Nat.sub_add_cancel hnm
    rw [he] at hn'
    exact disjoint_left.mp hBL hn' hm
  · have hm' := (hL.iterate (n-m)) hm
    rw [← iterate_add_apply F,Nat.sub_add_cancel hmn] at hm'
    exact disjoint_left.mp hBL hn hm'

theorem first_iterate (k : ℕ) (δ ν ε η μ : ℝ) (s : State) (n : ℕ) :
    (((reference k δ ν ε η μ)^[n]) s).1 =
      ((fun x : Circle => (4*k+1) • x)^[n]) s.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    change (4*k+1) • (((reference k δ ν ε η μ)^[n]) s).1 = _
    rw [ih]

theorem orbit_height_succ (k : ℕ) (δ ν ε η μ : ℝ) (s : State) (n : ℕ) :
    (((reference k δ ν ε η μ)^[n+1]) s).2.2 =
      realHeight ε η μ (((reference k δ ν ε η μ)^[n]) s).1
        (((reference k δ ν ε η μ)^[n]) s).2.2 := by
  rw [iterate_succ_apply']
  rfl

theorem sufficient_steps {c : ℝ} (hc : 0<c) (b : ℝ) : ∃ N : ℕ, b<(N:ℝ)*c := by
  obtain ⟨N,hN⟩ := exists_nat_gt (b/c)
  exact ⟨N,(div_lt_iff₀ hc).mp hN⟩

/-- A uniform loss c at each of the first N steps cannot occur
while staying above the lower threshold. -/
theorem finite_drift {z : ℕ→ℝ} (c : ℝ) {N : ℕ}
    (h : ∀ j<N, z (j+1)≤z j-c) : z N≤z 0-(N:ℝ)*c := by
  have hh (n : ℕ) (hn : n≤N) : z n≤z 0-(n:ℝ)*c := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h' := h n hn
      have hp := ih (Nat.le_of_succ_le hn)
      rw [Nat.cast_succ]
      linarith only [h',hp]
  exact hh N le_rfl

namespace GoodParameters

variable {ε η ρ : ℝ} (P : GoodParameters ε η ρ)
include P

theorem low_forward {μ : ℝ} (hμ : |μ|≤ρ) (k : ℕ) (δ ν : ℝ) :
    MapsTo (reference k δ ν ε η μ) lowBand lowBand :=
  fun _ hs => openSlab_subset _ _ (P.low_strict hμ hs)

theorem midPhysical_forward {μ : ℝ} (hμ : |μ|≤ρ) (k : ℕ) (δ ν : ℝ) :
    MapsTo (reference k δ ν ε η μ) midPhysicalBand midPhysicalBand :=
  fun _ hs => openSlab_subset _ _ (P.midPhysical_strict hμ hs)

theorem mid_on_orbit {μ : ℝ} (hμ : |μ|≤ρ) {k : ℕ} {δ ν : ℝ}
    {s : State} (hs : s∈midPhysicalBand) (n : ℕ) :
    (((reference k δ ν ε η μ)^[n]) s).2.2∈Icc bottom 2 :=
  (P.midPhysical_forward hμ k δ ν).iterate n hs

/-- Every center point with height just below the critical circle
enters the low trap in finite time. -/
theorem critical_below_enters {k : ℕ} {δ ν : ℝ} (θ : Circle) {a : ℝ}
    (ha : lowTop<a) (ha₀ : a<0) :
    ((0,θ,a) : State)∈Enters (reference k δ ν ε η 0) lowBand := by
  let F := reference k δ ν ε η 0
  let s : State := (0,θ,a)
  let z := fun n => ((F^[n]) s).2.2
  have hs : s∈midPhysicalBand := ⟨(show bottom≤lowTop by norm_num).trans ha.le,by dsimp [s]; linarith only [ha₀]⟩
  have hpar : |(0:ℝ)|≤ρ := by simpa using P.positive_window.le
  have hstay n := P.mid_on_orbit (k:=k) (δ:=δ) (ν:=ν) hpar hs n
  have hx (n : ℕ) : ((F^[n]) s).1=0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      change (4*k+1) • ((F^[n]) s).1=0
      simp [ih]
  by_contra! h
  have hhigh (n : ℕ) : lowTop<z n := by
    by_contra! hn
    exact h ⟨n,(hstay n).1,hn⟩
  have hrec (n : ℕ) : z (n+1)=z n-ε*radial (z n) := by
    rw [show z (n+1)=realHeight ε η 0 ((F^[n]) s).1 (z n) from orbit_height_succ _ _ _ _ _ _ s n,
      hx]
    simp [realHeight]
  have hdown (n : ℕ) : z n≤a := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have hh : 0≤radial (z n) := radial_nonneg_upper ⟨(hhigh n).le,(hstay n).2⟩
      rw [hrec]
      exact (sub_le_self _ (mul_nonneg P.positive_step.le hh)).trans ih
  obtain ⟨t,ht,htmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha.le)
    ((radial_contDiff 0).continuous.continuousOn (s:=Icc lowTop a))
  have hc : 0<radial t := radial_pos ⟨(show (-2:ℝ)≤lowTop by norm_num).trans ht.1,by linarith only [ht.2,ha₀]⟩
    ((show (-1:ℝ)<lowTop by norm_num).trans_le ht.1) (ne_of_lt (ht.2.trans_lt ha₀))
  obtain ⟨N,hN⟩ := sufficient_steps (mul_pos P.positive_step hc) (a-lowTop)
  have hdrift := finite_drift (z:=z) (ε*radial t) (N:=N) (fun j _ => by
    rw [hrec]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (htmin ⟨(hhigh j).le,hdown j⟩) P.positive_step.le) _)
  change z N ≤ a-(N:ℝ)*(ε*radial t) at hdrift
  linarith only [hN,hdrift,hhigh N]

omit P in
theorem low_upper_disjoint : Disjoint lowBand upperBand := by
  apply disjoint_left.mpr
  intro s hs hs'
  have hlow : s.2.2≤lowTop := hs.2
  have hup : 0 ≤ s.2.2 := hs'.1
  exact (not_lt_of_ge (hup.trans hlow)) (by norm_num : lowTop<0)

/-- In the reference, the boundary of the upper entry basin touches
the maximal trapping core precisely on the irrational contact circle. -/
theorem critical_frontier_contact (k : ℕ) (δ ν : ℝ) :
    trapCore (reference k δ ν ε η 0) upperBand ∩
      frontier (Enters (reference k δ ν ε η 0) upperBand)=range contact := by
  let F := reference k δ ν ε η 0
  let H := Enters F upperBand
  have hpar : |(0:ℝ)|≤ρ := by simpa using P.positive_window.le
  have h₁ : openSlab 0 highTop ⊆ H := fun s hs => ⟨0,openSlab_subset _ _ hs⟩
  have hdis := enters_disjoint low_upper_disjoint (P.low_forward hpar k δ ν)
    (P.critical_upper (k:=k) (δ:=δ) (ν:=ν))
  have hcontact := P.reference_exact_contact k δ ν
  ext s
  constructor
  · rintro ⟨hs,hfront⟩
    have hz : s.2.2∈Icc 0 highTop := trapCore_subset F upperBand hs
    have hz' : s.2.2<highTop := by
      obtain ⟨t,ht,he⟩ := mem_trapCore.mp hs 1
      have ht' : t.2.2∈Icc 0 highTop := ht
      have hmem : t.2.2∈Icc (-2:ℝ) 2 := ⟨by linarith only [ht'.1],ht'.2.trans (by norm_num)⟩
      have hle := (P.increasing t.1 0).monotoneOn hmem (by norm_num : highTop∈Icc (-2:ℝ) 2) ht'.2
      have hlt := P.upper_endpoint_inward_of_bound (μ:=0) (neg_nonpos.mpr P.positive_window.le)
        P.high_inward t.1
      rw [← he]
      exact hle.trans_lt hlt
    have hz0 : s.2.2=0 := by
      by_contra! h
      have hh : s∈openSlab 0 highTop := ⟨lt_of_le_of_ne hz.1 (Ne.symm h),hz'⟩
      change s∈closure H \ interior H at hfront
      exact hfront.2 ((interior_maximal h₁ (openSlab_isOpen _ _)) hh)
    exact hcontact ▸ ⟨hs,hz0⟩
  · rintro ⟨θ,rfl⟩
    have hc : contact θ∈range contact := ⟨θ,rfl⟩
    have hcore : contact θ∈trapCore F upperBand := ((hcontact.symm ▸ hc) :
      contact θ∈trapCore F upperBand ∩ {s : State | s.2.2=0}).1
    refine ⟨hcore,?_⟩
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure ⟨0,trapCore_subset F upperBand hcore⟩,?_⟩
    let g (n : ℕ) : State := (0,θ,-(1/((n:ℝ)+2)))
    have hg : Tendsto g atTop (𝓝 (contact θ)) := by
      have hh : Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [neg_zero] using tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds hh.neg)
    apply mem_closure_of_tendsto hg
    apply Eventually.of_forall
    intro n
    have hn : (0:ℝ)≤n := by positivity
    have hb : 1/((n:ℝ)+2)≤1/2 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hn])
    have hlo : lowTop< -(1/((n:ℝ)+2)) := by linarith only [hb]
    have hhi : -(1/((n:ℝ)+2))<0 := neg_lt_zero.mpr (one_div_pos.mpr (by positivity))
    exact disjoint_left.mp hdis (P.critical_below_enters θ hlo hhi)

end GoodParameters

#print axioms GoodParameters.critical_frontier_contact

end BasinCrisis
