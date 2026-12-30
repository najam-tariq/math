import NT.DynamicalSystems.BasinCrisis.Reference
import NT.DynamicalSystems.BasinCrisis.TrapCore

namespace BasinCrisis

open Set Function Real
open scoped Topology

noncomputable abbrev bottom : ℝ := -(3/2)
noncomputable abbrev lowTop : ℝ := -(3/4)
noncomputable abbrev highTop : ℝ := 1/4

def slab (a b : ℝ) : Set State := {s | s.2.2∈Icc a b}

def openSlab (a b : ℝ) : Set State := {s | s.2.2∈Ioo a b}

def lowBand : Set State := slab bottom lowTop
def upperBand : Set State := slab 0 highTop
def physicalBand : Set State := slab (-2) 2
def midPhysicalBand : Set State := slab bottom 2

theorem slab_compact (a b : ℝ) : IsCompact (slab a b) := by
  rw [show slab a b = (univ : Set Circle) ×ˢ ((univ : Set Circle) ×ˢ Icc a b) by ext s; simp [slab]]
  exact isCompact_univ.prod (isCompact_univ.prod isCompact_Icc)

theorem openSlab_isOpen (a b : ℝ) : IsOpen (openSlab a b) :=
  isOpen_Ioo.preimage (show Continuous (fun s : State => s.2.2) from continuous_snd.comp continuous_snd)

theorem openSlab_subset (a b : ℝ) : openSlab a b ⊆ slab a b :=
  fun _ hz => Ioo_subset_Icc_self hz

theorem upper_nonempty : upperBand.Nonempty :=
  ⟨contact 0,by change (0:ℝ)∈Icc 0 highTop; norm_num⟩

structure GoodParameters (ε η ρ : ℝ) : Prop where
  positive_step : 0<ε
  positive_forcing : 0<η
  positive_window : 0<ρ
  increasing : ∀ x, ∀ μ, StrictMonoOn (realHeight ε η μ x) (Icc (-2:ℝ) 2)
  below_physical : ρ< -radial (-2)
  below_low : ρ< -radial bottom
  low_inward : 2*η+ρ<radial lowTop
  high_inward : 2*η+ρ<radial highTop
  physical_inward : 2*η+ρ<radial 2

/-- Small parameters exist for the exact trigonometric radial term,
simultaneously for the two trapping bands and the larger physical band. -/
theorem exists_good_parameters : ∃ ε η ρ, GoodParameters ε η ρ := by
  obtain ⟨B,hB,hder⟩ := radial_derivative_bound
  let K := min (-radial (-2)) (min (-radial bottom)
    (min (radial lowTop) (min (radial highTop) (radial 2))))
  have hK : 0<K := by
    refine lt_min (by have h := radial_neg (z:=(-2)) (by norm_num) (by norm_num); linarith only [h])
      (lt_min (by have h := radial_neg (z:=bottom) (by norm_num) (by norm_num); linarith only [h]) ?_)
    exact lt_min (radial_pos (z:=lowTop) (by norm_num) (by norm_num) (by norm_num))
      (lt_min (radial_pos (z:=highTop) (by norm_num) (by norm_num) (by norm_num))
        (radial_pos (z:=2) (by norm_num) (by norm_num) (by norm_num)))
  have h1 : K≤ -radial (-2) := min_le_left _ _
  have h2 : K≤ -radial bottom := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : K≤radial lowTop := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : K≤radial highTop := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have h5 : K≤radial 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  let ε := 1/(2*(B+1))
  have hε : 0<ε := by dsimp [ε]; positivity
  have hεB : ε*B<1 := by
    dsimp [ε]
    rw [one_div,mul_comm,← div_eq_mul_inv,div_lt_one (by positivity)]
    linarith only [hB]
  refine ⟨ε,K/16,K/8,⟨hε,by positivity,by positivity,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x μ
    exact height_strict_mono hε.le hεB hder _ _ _
  all_goals linarith only [hK,h1,h2,h3,h4,h5]

namespace GoodParameters

variable {ε η ρ : ℝ} (P : GoodParameters ε η ρ)
include P

theorem bottom_inward {μ : ℝ} (hμ : μ≤ρ) (x : Circle) :
    bottom < realHeight ε η μ x bottom := by
  have hq := (forcing_bounds P.positive_forcing.le x).1
  have hn : 0<forcing η x-μ-radial bottom := by linarith only [hμ,hq,P.below_low]
  have hh := mul_pos P.positive_step hn
  unfold realHeight
  linarith only [hh]

theorem lower_endpoint_inward {μ : ℝ} (hμ : μ≤ρ) (x : Circle) :
    -2 < realHeight ε η μ x (-2) := by
  have hq := (forcing_bounds P.positive_forcing.le x).1
  have hn : 0<forcing η x-μ-radial (-2) := by linarith only [hμ,hq,P.below_physical]
  have hh := mul_pos P.positive_step hn
  unfold realHeight
  linarith only [hh]

theorem upper_endpoint_inward_of_bound {μ top : ℝ} (hμ : -ρ≤μ)
    (hTop : 2*η+ρ<radial top) (x : Circle) :
    realHeight ε η μ x top<top := by
  have hq := (forcing_bounds P.positive_forcing.le x).2
  have hn : forcing η x-μ-radial top<0 := by linarith only [hμ,hq,hTop]
  have hh := mul_neg_of_pos_of_neg P.positive_step hn
  unfold realHeight
  linarith only [hh]

theorem strict_slab {μ a b : ℝ} {k : ℕ} {δ ν : ℝ} (ha : -2≤a) (hb : b≤2)
    (h₁ : ∀ x, a < realHeight ε η μ x a) (h₂ : ∀ x, realHeight ε η μ x b < b) :
    MapsTo (reference k δ ν ε η μ) (slab a b) (openSlab a b) := by
  intro s hs
  change s.2.2∈Icc a b at hs
  have hx := (P.increasing s.1 μ).monotoneOn
  have hm : s.2.2 ∈ Icc (-2:ℝ) 2 := ⟨ha.trans hs.1,hs.2.trans hb⟩
  exact ⟨(h₁ s.1).trans_le (hx ⟨ha,hs.1.trans (hs.2.trans hb)⟩ hm hs.1),
    (hx hm ⟨(ha.trans hs.1).trans hs.2,hb⟩ hs.2).trans_lt (h₂ s.1)⟩

theorem physical_strict {k : ℕ} {δ ν μ : ℝ} (hμ : |μ|≤ρ) :
    MapsTo (reference k δ ν ε η μ) physicalBand (openSlab (-2) 2) :=
  P.strict_slab le_rfl le_rfl (P.lower_endpoint_inward (abs_le.mp hμ).2)
    (P.upper_endpoint_inward_of_bound (abs_le.mp hμ).1 P.physical_inward)

theorem low_strict {k : ℕ} {δ ν μ : ℝ} (hμ : |μ|≤ρ) :
    MapsTo (reference k δ ν ε η μ) lowBand (openSlab bottom lowTop) :=
  P.strict_slab (by norm_num) (by norm_num) (P.bottom_inward (abs_le.mp hμ).2)
    (P.upper_endpoint_inward_of_bound (abs_le.mp hμ).1 P.low_inward)

theorem midPhysical_strict {k : ℕ} {δ ν μ : ℝ} (hμ : |μ|≤ρ) :
    MapsTo (reference k δ ν ε η μ) midPhysicalBand (openSlab bottom 2) :=
  P.strict_slab (by norm_num) le_rfl (P.bottom_inward (abs_le.mp hμ).2)
    (P.upper_endpoint_inward_of_bound (abs_le.mp hμ).1 P.physical_inward)

theorem precritical_strict {k : ℕ} {δ ν μ : ℝ} (hμ : |μ|≤ρ) (h : μ<0) :
    MapsTo (reference k δ ν ε η μ) upperBand (openSlab 0 highTop) := by
  refine P.strict_slab (by norm_num) (by norm_num) ?_
    (P.upper_endpoint_inward_of_bound (abs_le.mp hμ).1 P.high_inward)
  intro x
  simp only [realHeight,radial_zero,mul_zero,sub_zero,zero_add]
  exact mul_pos P.positive_step (sub_pos.mpr (h.trans_le (forcing_bounds P.positive_forcing.le x).1))

theorem critical_upper {k : ℕ} {δ ν : ℝ} :
    MapsTo (reference k δ ν ε η 0) upperBand upperBand := by
  intro s hs
  change s.2.2∈Icc 0 highTop at hs
  have hx := (P.increasing s.1 0).monotoneOn
  have hm : s.2.2∈Icc (-2:ℝ) 2 := ⟨by linarith only [hs.1],hs.2.trans (by norm_num)⟩
  have hq := (forcing_bounds P.positive_forcing.le s.1).1
  have h₀ : 0≤realHeight ε η 0 s.1 0 := by
    simpa only [realHeight,radial_zero,mul_zero,sub_zero,zero_add] using mul_nonneg P.positive_step.le hq
  have hh := P.upper_endpoint_inward_of_bound (μ:=0) (neg_nonpos.mpr P.positive_window.le)
    P.high_inward s.1
  exact ⟨h₀.trans (hx (by norm_num) hm hs.1),((hx hm (by norm_num) hs.2).trans_lt hh).le⟩

theorem critical_zero_preimage {k : ℕ} {δ ν : ℝ} {s : State} (hs : s∈upperBand)
    (hz : (reference k δ ν ε η 0 s).2.2=0) : s∈range contact := by
  change s.2.2∈Icc 0 highTop at hs
  change realHeight ε η 0 s.1 s.2.2=0 at hz
  have hval : realHeight ε η 0 s.1 0=ε*forcing η s.1 := by simp [realHeight]
  have hq := (forcing_bounds P.positive_forcing.le s.1).1
  have hpos : 0≤realHeight ε η 0 s.1 0 := hval ▸ mul_nonneg P.positive_step.le hq
  have hz₀ : s.2.2=0 := by
    by_contra hh
    have hstrict := P.increasing s.1 0 (by norm_num : (0:ℝ)∈Icc (-2) 2)
      (show s.2.2∈Icc (-2:ℝ) 2 from ⟨by linarith only [hs.1],hs.2.trans (by norm_num)⟩)
      (lt_of_le_of_ne hs.1 (Ne.symm hh))
    linarith only [hstrict,hpos,hz]
  have hforcing : forcing η s.1=0 := by
    rw [hz₀,hval] at hz
    exact (mul_eq_zero.mp hz).resolve_left P.positive_step.ne'
  have hx := (forcing_zero_iff P.positive_forcing s.1).mp hforcing
  exact ⟨s.2.1,Prod.ext hx.symm (Prod.ext rfl hz₀.symm)⟩

omit P in
theorem contact_onto (k : ℕ) (δ ν : ℝ) :
    reference k δ ν ε η 0 '' range contact = range contact := by
  ext s
  constructor
  · rintro ⟨_,⟨θ,rfl⟩,rfl⟩
    rw [critical_reference_circle]
    exact ⟨_,rfl⟩
  · rintro ⟨θ,rfl⟩
    refine ⟨contact (θ-(ν:Circle)),⟨_,rfl⟩,?_⟩
    rw [critical_reference_circle,sub_add_cancel]

theorem reference_exact_contact (k : ℕ) (δ ν : ℝ) :
    trapCore (reference k δ ν ε η 0) upperBand ∩ {s | s.2.2=0}=range contact := by
  refine exact_core_contact (reference_continuous k δ ν ε η 0) (slab_compact _ _)
    P.critical_upper ?_ ?_ (contact_onto k δ ν) (fun s hs hz => P.critical_zero_preimage hs hz)
  · rintro _ ⟨θ,rfl⟩
    change (0:ℝ)∈Icc 0 highTop
    norm_num
  · rintro _ ⟨θ,rfl⟩
    rfl

end GoodParameters

#print axioms exists_good_parameters
#print axioms GoodParameters.reference_exact_contact

end BasinCrisis
