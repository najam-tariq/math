import NT.DynamicalSystems.AutonomousAttractor.PhaseWindow
import NT.DynamicalSystems.AutonomousAttractor.ClockModes
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace AutonomousStrange

open Function Set Filter
open scoped Topology NNReal
noncomputable section

/-- A periodic Lipschitz real function is Lipschitz for circle distance with
the same constant. Use the lift of the second point nearest to the first. -/
theorem periodic_lift_lipschitz {f : ℝ→ℝ} (hp : Periodic f 1) {L : ℝ≥0}
    (hL : LipschitzWith L f) : LipschitzWith L (hp.lift : UnitAddCircle→ℝ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective y
  let j := round (x-y)
  have hj : f (y+(j:ℝ))=f y := by
    simpa only [mul_one] using hp.int_mul j y
  have h := hL.dist_le_mul x (y+(j:ℝ))
  simp only [hj,Real.dist_eq,show x-(y+(j:ℝ))=x-y-j by ring] at h
  simpa only [Periodic.lift_coe,Real.dist_eq,dist_eq_norm,← AddCircle.coe_sub,
    UnitAddCircle.norm_eq,j] using h

theorem exists_lipschitz_smoothTransition : ∃ L : ℝ≥0, LipschitzWith L Real.smoothTransition := by
  obtain ⟨L,hL⟩ := (Real.smoothTransition.contDiff (n := 1)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc (0:ℝ) 1) isCompact_Icc
  refine ⟨L,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  let px := projIcc (0:ℝ) 1 zero_le_one x
  let py := projIcc (0:ℝ) 1 zero_le_one y
  calc
    dist (Real.smoothTransition x) (Real.smoothTransition y) =
      dist (Real.smoothTransition px) (Real.smoothTransition py) := by simp only [px,py,Real.smoothTransition.projIcc]
    _ ≤ (L:ℝ)*dist (px:ℝ) (py:ℝ) := hL.dist_le_mul _ px.2 _ py.2
    _ ≤ (L:ℝ)*dist x y := by
      exact mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_one,one_mul] using
        (LipschitzWith.projIcc (a := (0:ℝ)) (b := 1) zero_le_one).dist_le_mul x y) L.coe_nonneg

def phaseCostReal (c x : ℝ) : ℝ := 1 - Real.cos (2*Real.pi*(x-c))

theorem phaseCost_periodic (c : ℝ) : Periodic (phaseCostReal c) 1 := by
  intro x
  unfold phaseCostReal
  rw [show 2*Real.pi*(x+1-c)=2*Real.pi*(x-c)+2*Real.pi by ring,Real.cos_add_two_pi]

def phaseCost (c : ℝ) (x : UnitAddCircle) : ℝ := (phaseCost_periodic c).lift x

@[simp] theorem phaseCost_coe (c x : ℝ) : phaseCost c (x:UnitAddCircle)=phaseCostReal c x := rfl

theorem phaseCost_self (c : ℝ) : phaseCost c (c:UnitAddCircle)=0 := by simp [phaseCostReal]

theorem phaseCost_pos {c : ℝ} {x : UnitAddCircle} (h : x ≠ (c:UnitAddCircle)) :
    0 < phaseCost c x := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [phaseCost_coe,phaseCostReal,sub_pos]
  refine lt_of_le_of_ne (Real.cos_le_one _) ?_
  intro he
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp he
  have hx : (n:ℝ)=x-c := by
    apply mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity)
    linarith only [hn]
  apply h
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub]
  exact (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mpr ⟨n, by simpa using hx⟩

theorem continuous_phaseCost_center (x : UnitAddCircle) : Continuous (fun c => phaseCost c x) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [phaseCost_coe,phaseCostReal]
  fun_prop

theorem exists_lipschitz_phaseCost (c : ℝ) : ∃ L : ℝ≥0, LipschitzWith L (phaseCost c) := by
  let L : ℝ≥0 := ⟨2*Real.pi,by positivity⟩
  have hL : LipschitzWith L (fun x : ℝ => 2*Real.pi*(x-c)) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq,Real.dist_eq,show 2*Real.pi*(u-c)-2*Real.pi*(v-c)=2*Real.pi*(u-v) by ring,
      abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
    exact le_rfl
  have hs : LipschitzWith L (phaseCostReal c) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have hc := (Real.lipschitzWith_cos.comp hL).dist_le_mul u v
    simpa only [phaseCostReal,Real.dist_eq,Function.comp_apply,one_mul,sub_sub_sub_cancel_left,abs_sub_comm] using hc
  exact ⟨L,periodic_lift_lipschitz (phaseCost_periodic c) hs⟩

/-- Rational center and rational inner and outer phase cost. -/
abbrev RationalWindow := {v : ℚ × ℚ × ℚ // 0 < v.2.1 ∧ v.2.1 < v.2.2}

def rationalBump (v : RationalWindow) (x : UnitAddCircle) : ℝ :=
  Real.smoothTransition (((v.1.2.2:ℝ)-phaseCost v.1.1 x)/((v.1.2.2:ℝ)-v.1.2.1))

theorem rationalBump_bounds (v : RationalWindow) (x : UnitAddCircle) :
    0 ≤ rationalBump v x ∧ rationalBump v x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem rationalBump_one {v : RationalWindow} {x : UnitAddCircle}
    (hx : phaseCost v.1.1 x ≤ (v.1.2.1:ℝ)) : rationalBump v x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hv : (v.1.2.1:ℝ)<v.1.2.2 := by exact_mod_cast v.2.2
  exact (le_div_iff₀ (sub_pos.mpr hv)).mpr (by linarith only [hx])

theorem rationalBump_zero {v : RationalWindow} {x : UnitAddCircle}
    (hx : (v.1.2.2:ℝ) ≤ phaseCost v.1.1 x) : rationalBump v x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) (sub_nonneg.mpr (by exact_mod_cast v.2.2.le)))

theorem rationalBump_smooth (v : RationalWindow) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => rationalBump v (x:UnitAddCircle)) := by
  let f (x : ℝ) := ((v.1.2.2:ℝ)-(1-Real.cos (2*Real.pi*(x-(v.1.1:ℝ)))))*
    ((v.1.2.2:ℝ)-v.1.2.1)⁻¹
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f := by unfold f; fun_prop
  simpa only [Function.comp_def,f,rationalBump,phaseCost_coe,phaseCostReal,div_eq_mul_inv] using
    Real.smoothTransition.contDiff.comp hf

theorem rationalBump_lipschitz (v : RationalWindow) : ∃ L : ℝ≥0, LipschitzWith L (rationalBump v) := by
  obtain ⟨L,hL⟩ := exists_lipschitz_phaseCost (v.1.1:ℝ)
  obtain ⟨K,hK⟩ := exists_lipschitz_smoothTransition
  let d := (v.1.2.2:ℝ)-v.1.2.1
  let D : ℝ≥0 := ⟨|d⁻¹|,abs_nonneg _⟩
  have hA : LipschitzWith (D*L) (fun x => ((v.1.2.2:ℝ)-phaseCost v.1.1 x)/d) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hb := hL.dist_le_mul x y
    rw [Real.dist_eq] at hb
    rw [Real.dist_eq,show ∀ a b c : ℝ, (c-a)/d-(c-b)/d=(b-a)*d⁻¹ by intros; ring,
      abs_mul,abs_sub_comm]
    exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans_eq (by dsimp [D]; ring)
  exact ⟨_,hK.comp hA⟩

/-- For any finite exclusion window one of the fixed countable rational bumps
has its unit plateau at the central phase and vanishes at the excluded phases. -/
theorem rationalBump_isolates (S : Set UnitAddCircle) (hS : S.Finite)
    (x : UnitAddCircle) (hx : x ∉ S) :
    ∃ v : RationalWindow, rationalBump v x=1 ∧ ∀ y∈S, rationalBump v y=0 := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective x
  have hE : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∀ y∈S, ε < phaseCost r y := by
    refine hS.eventually_all.mpr fun y hy => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ?_)
    exact phaseCost_pos (fun h => hx (h ▸ hy))
  have hZ : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,hεS⟩ := (hZ.and hE).exists
  obtain ⟨b,hb0,hbε⟩ := exists_rat_btwn hε
  obtain ⟨a,ha0,hab⟩ := exists_rat_btwn hb0
  have h1 : ∀ᶠ c in 𝓝 r, phaseCost c (r:UnitAddCircle)<(a:ℝ) :=
    (continuous_phaseCost_center _).continuousAt (Iio_mem_nhds (by rwa [phaseCost_self]))
  have h2 : ∀ᶠ c in 𝓝 r, ∀ y∈S, (b:ℝ)<phaseCost c y :=
    hS.eventually_all.mpr fun y hy =>
      (continuous_phaseCost_center y).continuousAt (Ioi_mem_nhds (hbε.trans (hεS y hy)))
  obtain ⟨_, ⟨c,rfl⟩, hc1,hc2⟩ := (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)).inter_nhds_nonempty
    (h1.and h2)
  let v : RationalWindow := ⟨(c,a,b),by exact_mod_cast ha0,by exact_mod_cast hab⟩
  exact ⟨v,rationalBump_one hc1.le,fun y hy => rationalBump_zero (hc2 y hy).le⟩

/-- The generic response argument can now use the chosen smooth window itself. -/
theorem rationalBump_window (S : Set UnitAddCircle) (hS : S.Finite)
    (x : UnitAddCircle) (hx : x∉S) :
    ∃ i B, LipschitzWith B (rationalBump i) ∧ (∀ y, 0≤rationalBump i y ∧ rationalBump i y≤1) ∧
      rationalBump i x=1 ∧ ∀ y∈S, rationalBump i y=0 := by
  obtain ⟨i,h1,h0⟩ := rationalBump_isolates S hS x hx
  obtain ⟨B,hB⟩ := rationalBump_lipschitz i
  exact ⟨i,B,hB,rationalBump_bounds i,h1,h0⟩

#print axioms periodic_lift_lipschitz
#print axioms rationalBump_smooth
#print axioms rationalBump_window

end
end AutonomousStrange
