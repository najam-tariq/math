import NT.DynamicalSystems.BasinCrisis.ReferenceEscape

namespace BasinCrisis

open Set Function Filter MeasureTheory
open scoped Topology

local instance : Fact ((0:ℝ)<1) := ⟨zero_lt_one⟩

/-- The exact expanding base map of the reference. -/
noncomputable def expandingBase (k : ℕ) (x : Circle) : Circle := (4*k+1) • x

theorem expandingBase_continuous (k : ℕ) : Continuous (expandingBase k) :=
  continuous_nsmul _

@[simp] theorem expandingBase_iterate_zero (k n : ℕ) : (((expandingBase k)^[n]) 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterate_succ_apply',ih,expandingBase]

theorem eventually_hits_open_base {k : ℕ} (hk : 0<k) {U : Set Circle}
    (hU : IsOpen U) (hn : U.Nonempty) :
    ∀ᵐ x ∂(volume : Measure Circle), ∃ n : ℕ, ((expandingBase k)^[n]) x∈U := by
  let f := expandingBase k
  let V := ⋃ n : ℕ, (f^[n]) ⁻¹' U
  have hv : IsOpen V := isOpen_iUnion fun n => hU.preimage ((expandingBase_continuous k).iterate n)
  have hsub : f ⁻¹' V⊆V := by
    intro x hx
    obtain ⟨n,hnx⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n+1,by simpa only [mem_preimage,iterate_succ_apply] using hnx⟩
  have hE : Ergodic f (volume : Measure Circle) := AddCircle.ergodic_nsmul (by omega : 1<4*k+1)
  have hpos : 0 < (volume : Measure Circle) V :=
    hv.measure_pos _ (hn.mono fun x hx => mem_iUnion.mpr ⟨0,hx⟩)
  rcases hE.ae_empty_or_univ_of_preimage_ae_le hv.measurableSet.nullMeasurableSet
    (Eventually.of_forall fun x => show (x∈f ⁻¹' V) → x∈V from fun hx => hsub hx) with hb|hg
  · exact (hpos.ne' (ae_eq_empty.mp hb)).elim
  · filter_upwards [hg] with x h
    have hx : x∈V := Eq.mpr h (mem_univ x)
    exact mem_iUnion.mp hx

namespace GoodParameters

variable {ε η ρ : ℝ} (P : GoodParameters ε η ρ)
include P

/-- A finite window of small forcing is an escape tube simultaneously
for every angle and all heights between the bottom of the low trap
and the physical upper endpoint. -/
theorem postcritical_escape_tube {μ : ℝ} (hμ : 0<μ) (hρ : |μ|≤ρ)
    (k : ℕ) (δ ν : ℝ) :
    ∃ N : ℕ, ∃ U : Set Circle, IsOpen U ∧ 0∈U ∧
      ∀ x∈U, ∀ θ : Circle, ∀ z∈Icc bottom 2, ∃ n≤N,
        (((reference k δ ν ε η μ)^[n]) (x,θ,z))∈lowBand := by
  let f := expandingBase k
  let F := reference k δ ν ε η μ
  let c := ε*(μ/2)
  obtain ⟨N,hN⟩ := sufficient_steps (c:=c) (mul_pos P.positive_step (half_pos hμ)) (2-lowTop)
  let U : Set Circle := ⋂ j : Fin N, {x | forcing η (((f^[j.val]) x))<μ/2}
  have hU : IsOpen U := isOpen_iInter_of_finite fun j =>
    isOpen_lt ((forcing_continuous η).comp ((expandingBase_continuous k).iterate j.val))
      continuous_const
  have h0 : (0:Circle)∈U := by
    apply mem_iInter.mpr
    intro j
    change forcing η (((f^[j.val]) 0))<μ/2
    simp [f,hμ]
  refine ⟨N,U,hU,h0,?_⟩
  intro x hx θ z hz
  let s : State := (x,θ,z)
  let a : ℕ→ℝ := fun j => ((F^[j]) s).2.2
  have hzB (j : ℕ) : a j∈Icc bottom 2 :=
    P.mid_on_orbit (k:=k) (δ:=δ) (ν:=ν) hρ (s:=s) hz j
  by_contra! h
  have hhigh (j : ℕ) (hj : j≤N) : lowTop<a j := by
    by_contra! hh
    exact h j hj ⟨(hzB j).1,hh⟩
  have hd : ∀ j<N, a (j+1)≤a j-c := by
    intro j hj
    have hforce := (mem_iInter.mp hx (⟨j,hj⟩ : Fin N))
    change forcing η (((f^[j]) x))<μ/2 at hforce
    have hxj : ((F^[j]) s).1=((f^[j]) x) := first_iterate _ _ _ _ _ _ s j
    have hp : 0≤radial (a j) := radial_nonneg_upper ⟨(hhigh j hj.le).le,(hzB j).2⟩
    rw [show a (j+1)=realHeight ε η μ ((F^[j]) s).1 (a j) from orbit_height_succ _ _ _ _ _ _ s j,
      hxj]
    unfold realHeight c
    have hdrop := mul_le_mul_of_nonneg_left
      (show forcing η ((f^[j]) x)-μ≤ -(μ/2) by linarith only [hforce])
      P.positive_step.le
    have hsign := mul_nonneg P.positive_step.le hp
    linarith only [hdrop,hsign]
  have hh := finite_drift c hd
  change a N≤z-(N:ℝ)*c at hh
  linarith only [hh,hN,hz.2,hhigh N le_rfl]

/-- From almost every base coordinate, every angle and each initial
height in the stated physical subband eventually stays in the low
trap. This uses exactly the reference map's uncoupled expanding base. -/
theorem postcritical_ae_low {μ : ℝ} (hμ : 0<μ) (hρ : |μ|≤ρ)
    {k : ℕ} (hk : 0<k) (δ ν : ℝ) :
    ∀ᵐ x ∂(volume : Measure Circle), ∀ θ : Circle, ∀ z∈Icc bottom 2,
      ∃ N, ∀ n≥N, (((reference k δ ν ε η μ)^[n]) (x,θ,z))∈lowBand := by
  let F := reference k δ ν ε η μ
  obtain ⟨N,U,hU,hU₀,hgo⟩ := P.postcritical_escape_tube hμ hρ k δ ν
  filter_upwards [eventually_hits_open_base hk hU ⟨0,hU₀⟩] with x hx
  intro θ z hz
  let s : State := (x,θ,z)
  obtain ⟨n,hn⟩ := hx
  have hxin : ((F^[n]) s).1∈U := by
    change (expandingBase k)^[n] x∈U at hn
    rw [first_iterate]
    exact hn
  obtain ⟨j,_,hj⟩ := hgo _ hxin ((F^[n]) s).2.1 ((F^[n]) s).2.2
    (P.mid_on_orbit (k:=k) (δ:=δ) (ν:=ν) hρ (s:=s) hz n)
  have ht : (F^[j+n]) s∈lowBand := by
    rw [iterate_add_apply]
    exact hj
  refine ⟨j+n,fun m hm => ?_⟩
  have hg := (P.low_forward hρ k δ ν).iterate (m-(j+n)) ht
  rwa [← iterate_add_apply F,Nat.sub_add_cancel hm] at hg

end GoodParameters

#print axioms GoodParameters.postcritical_ae_low

end BasinCrisis
