import Mathlib

open Metric Set Finset MeasureTheory
open scoped ENNReal

namespace GromovEntropy

noncomputable section

variable {G X : Type*} [Group G] [PseudoMetricSpace X]
variable [MeasurableSpace X] [BorelSpace X] [MulAction G X]

/-- The two elementary inputs for hyperbolic ball packing: separation
of the orbit of one point and the exponential ball-volume formula. -/
structure OrbitPacking (G X : Type*) [Group G] [PseudoMetricSpace X]
    [MeasurableSpace X] [MulAction G X] where
  base : X
  volume : Measure X
  radius : ℝ
  radius_pos : 0 < radius
  ballMass : ℝ
  mass_pos : 0 < ballMass
  volumeC : ℝ
  slope : ℝ
  C_pos : 0 < volumeC
  slope_nonneg : 0 ≤ slope
  action_isometric : ∀ g : G, Isometry (fun x : X => g • x)
  separated : ∀ {g h : G}, g ≠ h → 2*radius ≤ dist (g • base) (h • base)
  small_volume : ∀ g : G, volume (ball (g • base) radius) = ENNReal.ofReal ballMass
  large_volume : ∀ R : ℝ, 0 < R → volume (ball base R) ≤ ENNReal.ofReal (volumeC * Real.exp (slope*R))

def OrbitPacking.near (D : OrbitPacking G X) (R : ℝ) : Set G :=
  {g | dist (g • D.base) D.base ≤ R}

theorem OrbitPacking.finset_bound (D : OrbitPacking G X) (R : ℝ) (hR : 0≤R)
    (S : Finset G) (hS : (S : Set G) ⊆ D.near R) :
    (S.card : ℝ) ≤ D.volumeC * Real.exp (D.slope*(R+D.radius)) / D.ballMass := by
  let f (g : G) := ball (g • D.base) D.radius
  have hpair : Set.PairwiseDisjoint (S : Set G) f := by
    intro g _ k _ hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h := dist_triangle_right (g • D.base) (k • D.base) x
    have hb := Metric.mem_ball.mp hx
    have hc := Metric.mem_ball.mp hy
    rw [dist_comm (g • D.base) x, dist_comm (k • D.base) x] at h
    linarith only [h,hb,hc,D.separated hne]
  have hsub : (⋃ g ∈ S, f g) ⊆ ball D.base (R+D.radius) := by
    intro x hx
    obtain ⟨g,hg,hxg⟩ := Set.mem_iUnion₂.mp hx
    have h := dist_triangle x (g • D.base) D.base
    have h1 := Metric.mem_ball.mp hxg
    have h2 : dist (g • D.base) D.base ≤ R := hS hg
    exact Metric.mem_ball.mpr (by linarith)
  have hmass : D.volume (⋃ g ∈ S, f g) = ENNReal.ofReal ((S.card : ℝ)*D.ballMass) := by
    rw [measure_biUnion_finset hpair (fun _ _ => measurableSet_ball)]
    simp only [f,D.small_volume,Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  have h := (measure_mono hsub).trans (D.large_volume _ (by linarith [D.radius_pos]))
  rw [hmass] at h
  have hp : 0 ≤ D.volumeC * Real.exp (D.slope*(R+D.radius)) :=
    mul_nonneg D.C_pos.le (Real.exp_pos _).le
  exact (le_div_iff₀ D.mass_pos).mpr ((ENNReal.ofReal_le_ofReal_iff hp).mp h)

theorem OrbitPacking.near_finite (D : OrbitPacking G X) (R : ℝ) (hR : 0≤R) :
    (D.near R).Finite := by
  classical
  by_contra h
  obtain ⟨m,hm⟩ := exists_nat_gt (D.volumeC * Real.exp (D.slope*(R+D.radius)) / D.ballMass)
  obtain ⟨S,hS,hcard⟩ := Set.Infinite.exists_subset_card_eq h m
  have hbound := D.finset_bound R hR S hS
  rw [hcard] at hbound
  exact (not_lt_of_ge hbound) hm

theorem OrbitPacking.near_bound (D : OrbitPacking G X) (R : ℝ) (hR : 0≤R) :
    ((D.near R).ncard : ℝ) ≤ D.volumeC * Real.exp (D.slope*(R+D.radius)) / D.ballMass := by
  classical
  let h := D.near_finite R hR
  have hb := D.finset_bound R hR h.toFinset (by simp)
  simpa only [Set.ncard_eq_toFinset_card _ h] using hb

/-- Exponential count of factor classes in the metric before any
product rescaling. Only bounded nontrivial classes are counted. -/
structure LengthCount (G : Type*) [Group G] where
  length : ConjClasses G → ℝ
  systole : ℝ
  systole_pos : 0 < systole
  length_lower : ∀ c ≠ 1, systole ≤ length c
  prefactor : ℝ
  prefactor_pos : 0 < prefactor
  rate : ℝ
  rate_nonneg : 0 ≤ rate
  bounded_finite : ∀ R, 0≤R → {c : ConjClasses G | c≠1 ∧ length c≤R}.Finite
  bounded_count : ∀ R, 0≤R → (({c : ConjClasses G | c≠1 ∧ length c≤R}).ncard : ℝ) ≤
    prefactor * Real.exp (rate*R)

def LengthCount.short (D : LengthCount G) (R : ℝ) : Set (ConjClasses G) :=
  {c | c ≠ 1 ∧ D.length c ≤ R}

omit [BorelSpace X] in
theorem orbit_displacement (D : OrbitPacking G X) (g : G) (y : X) :
    dist (g • D.base) D.base ≤ dist (g • y) y + 2*dist y D.base := by
  have h1 := dist_triangle (g • D.base) (g • y) D.base
  have h2 := dist_triangle (g • y) y D.base
  have h3 := (D.action_isometric g).dist_eq D.base y
  rw [dist_comm D.base y] at h3
  linarith

/-- A point of an axis can be conjugated into a fixed compact
fundamental set. Its radius bound is the offset D₀. The triangle
inequality and disjoint-ball count then give exponential growth of
classes, with no bound on classes taken as a premise. -/
def LengthCount.ofPacking (D : OrbitPacking G X)
    (len : ConjClasses G → ℝ) (σ D₀ : ℝ)
    (hσ : 0 < σ) (hD : 0 ≤ D₀) (hl : ∀ c ≠ 1, σ ≤ len c)
    (meet : ∀ c ≠ 1, ∃ (g : G) (y : X), ConjClasses.mk g = c ∧
      dist y D.base ≤ D₀ ∧ dist (g • y) y = len c) : LengthCount G where
  length := len
  systole := σ
  systole_pos := hσ
  length_lower := hl
  prefactor := D.volumeC * Real.exp (D.slope*(2*D₀+D.radius)) / D.ballMass
  prefactor_pos := div_pos (mul_pos D.C_pos (Real.exp_pos _)) D.mass_pos
  rate := D.slope
  rate_nonneg := D.slope_nonneg
  bounded_finite := by
    intro R hR
    apply ((D.near_finite (R+2*D₀) (by linarith)).image ConjClasses.mk).subset
    intro c hc
    obtain ⟨g,y,hg,hy,he⟩ := meet c hc.1
    refine ⟨g,?_,hg⟩
    change dist (g • D.base) D.base ≤ R + 2*D₀
    linarith only [orbit_displacement D g y,hy,he,hc.2]
  bounded_count := by
    intro R hR
    have hf := D.near_finite (R+2*D₀) (by linarith)
    have hsub : {c : ConjClasses G | c ≠ 1 ∧ len c ≤ R} ⊆
        ConjClasses.mk '' D.near (R+2*D₀) := by
      intro c hc
      obtain ⟨g,y,hg,hy,he⟩ := meet c hc.1
      refine ⟨g,?_,hg⟩
      change dist (g • D.base) D.base ≤ R + 2*D₀
      linarith only [orbit_displacement D g y,hy,he,hc.2]
    have hc := (Set.ncard_le_ncard hsub (hf.image _)).trans (Set.ncard_image_le hf)
    calc
      _ ≤ ((D.near (R+2*D₀)).ncard : ℝ) := by exact_mod_cast hc
      _ ≤ _ := D.near_bound _ (by linarith)
      _ = _ := by
        rw [show D.slope*(R+2*D₀+D.radius) =
          D.slope*(2*D₀+D.radius)+D.slope*R by ring, Real.exp_add]
        ring

#print axioms LengthCount.ofPacking

end
end GromovEntropy
