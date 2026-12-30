import NT.Analysis.CrackSupport.SmoothDatum
import NT.Analysis.CrackSupport.Notch
import NT.Analysis.CrackSupport.InsertCut

namespace MumfordShah

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

def unitSquare : Set Plane := {z | (WithLp.ofLp z 0) ∈ Ioo 0 1 ∧ (WithLp.ofLp z 1) ∈ Ioo 0 1}
def closedSquare : Set Plane := {z | (WithLp.ofLp z 0) ∈ Icc 0 1 ∧ (WithLp.ofLp z 1) ∈ Icc 0 1}

noncomputable def fixedImage (z : Plane) : ℝ := datum (WithLp.ofLp z 0) (WithLp.ofLp z 1)

noncomputable def dirichletDensity (f : Plane→ℝ) (z : Plane) : ℝ :=
  gradSq (fun x y => f (point x y)) (WithLp.ofLp z 0) (WithLp.ofLp z 1)

/-- The source's smooth arcs meeting only at endpoints, represented on
closed parameter intervals. Boundary endpoints are removed by
intersection with the open square. -/
structure Arc where
  map : ℝ → Plane
  imageWithin : MapsTo map (Icc 0 1) closedSquare
  continuous : ContinuousOn map (Icc 0 1)
  smoothInterior : ContDiffOn ℝ 1 map (Ioo 0 1)
  regularInterior : ∀ t∈Ioo (0:ℝ) 1, deriv map t≠0
  injective : InjOn map (Icc 0 1)

structure CrackSystem where
  count : ℕ
  arc : Fin count → Arc
  isolated : Finset Plane
  isolatedWithin : (↑isolated : Set Plane) ⊆ closedSquare
  isolatedMissInterior : ∀ i, Disjoint (↑isolated : Set Plane) ((arc i).map '' Ioo 0 1)
  meetOnlyAtEndpoints : ∀ ⦃i j⦄, i≠j →
    Disjoint ((arc i).map '' Ioo 0 1) ((arc j).map '' Icc 0 1)

def CrackSystem.cut (S : CrackSystem) : Set Plane :=
  unitSquare ∩ ((↑S.isolated : Set Plane) ∪ ⋃ i, (S.arc i).map '' Icc 0 1)

structure AdmissiblePair where
  cracks : CrackSystem
  fit : Plane → ℝ
  differentiable : DifferentiableOn ℝ fit (unitSquare \ cracks.cut)

/-- The original planar energy: squared fidelity parameter, Dirichlet
term off the cracks, and Euclidean Hausdorff length. Infinite-energy
pairs have extended value ⊤. -/
noncomputable def energy (μ ν : ℝ) (g : Plane→ℝ) (P : AdmissiblePair) : ℝ≥0∞ :=
  (∫⁻ z in unitSquare \ P.cracks.cut,
    ENNReal.ofReal (dirichletDensity P.fit z+μ^2*(P.fit z-g z)^2)) +
    ENNReal.ofReal ν * μH[1] P.cracks.cut

def Supported (g : Plane→ℝ) (threshold : ℝ) (P : AdmissiblePair) : Prop :=
  P.cracks.cut ⊆ {z | threshold < dirichletDensity g z}

def SupportedIncludingEquality (g : Plane→ℝ) (threshold : ℝ) (P : AdmissiblePair) : Prop :=
  P.cracks.cut ⊆ {z | threshold ≤ dirichletDensity g z}

/-- Finite-parameter support clause at the paper's threshold μν/2. -/
def SupportPredictionAt (μ ν : ℝ) (g : Plane→ℝ) : Prop :=
  ∃ P : AdmissiblePair, Supported g (μ*ν/2) P ∧
    ∀ Q : AdmissiblePair, energy μ ν g P ≤ energy μ ν g Q

/-- The precise strict-infimum conclusion at fixed μν/2=1.
The global proof is in Witness.SpliceConstruction. -/
def StrictPlanarGapAt (μ : ℝ) (g : Plane→ℝ) : Prop :=
  (⨅ P : AdmissiblePair, energy μ (2/μ) g P) <
    ⨅ P : {P : AdmissiblePair // SupportedIncludingEquality g 1 P}, energy μ (2/μ) g P

def ArchivedCounterexample : Prop :=
  Tendsto (fun j => fidelity (dyadicScale j)) atTop atTop ∧
    ∀ᶠ j in atTop, StrictPlanarGapAt (fidelity (dyadicScale j)) fixedImage

theorem correct_threshold {μ : ℝ} (hμ : 0<μ) : μ*(2/μ)/2=1 := by
  field_simp [hμ.ne']

theorem strict_gap_excludes_supported_minimum {μ : ℝ} (hμ : 0<μ) {g : Plane→ℝ}
    (h : StrictPlanarGapAt μ g) : ¬ SupportPredictionAt μ (2/μ) g := by
  rintro ⟨P,hP,hmin⟩
  have hP' : SupportedIncludingEquality g 1 P := by
    intro z hz
    have hy := hP hz
    change μ*(2/μ)/2 < dirichletDensity g z at hy
    rw [correct_threshold hμ] at hy
    exact hy.le
  have hlo := le_iInf hmin
  have hhi := iInf_le (fun Q : {P : AdmissiblePair // SupportedIncludingEquality g 1 P} =>
    energy μ (2/μ) g Q) ⟨P,hP'⟩
  exact (not_lt_of_ge (hhi.trans hlo)) h

theorem point_coordinates (x y : ℝ) :
    WithLp.ofLp (point x y) 0=x ∧ WithLp.ofLp (point x y) 1=y := by
  constructor <;> rfl

theorem fixedImage_smooth : ContDiff ℝ ∞ fixedImage := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  have h0 : ContDiff ℝ ∞ (fun z : Plane => (L z) 0) :=
    ((ContinuousLinearMap.proj (0:Fin 2)).comp L.toContinuousLinearMap).contDiff
  have h1 : ContDiff ℝ ∞ (fun z : Plane => (L z) 1) :=
    ((ContinuousLinearMap.proj (1:Fin 2)).comp L.toContinuousLinearMap).contDiff
  exact smooth_fixed_datum.comp (h0.prodMk h1)

theorem fixedImage_density (x y : ℝ) :
    dirichletDensity fixedImage (point x y)=gradSq datum x y := by
  rfl

/-- Both types of open region are avoided by any pair meeting even the
weaker support condition that permits equality at the threshold. -/
theorem supported_pair_avoids_notch_and_buffers {P : AdmissiblePair}
    (hP : SupportedIncludingEquality fixedImage 1 P) (j : ℕ) {x y : ℝ}
    (hxy : (|x-center j|<2*radius j ∧ |y-1/2|<siteH j) ∨
      (4*radius j < |x-center j| ∧ |x-center j|<12*radius j)) :
    point x y ∉ P.cracks.cut := by
  intro hz
  have hge : 1≤dirichletDensity fixedImage (point x y) := hP hz
  rw [fixedImage_density] at hge
  rcases hxy with ⟨hx,hy⟩|⟨h₁,h₂⟩
  · exact (not_lt_of_ge hge) (gradient_notch hx hy)
  · exact (not_lt_of_ge hge) (gradient_buffer (y:=y) h₁ h₂).2

/-- The fixed smooth planar datum, the subcritical exclusions, and the
conditional transport obstruction at its matching dyadic notch scales. -/
theorem fixed_smooth_notch_certificate {C M : ℝ} (hC : 0<C) :
    ContDiff ℝ ∞ fixedImage ∧
    (∀ P : AdmissiblePair, SupportedIncludingEquality fixedImage 1 P →
      ∀ (j : ℕ) (x y : ℝ),
        ((|x-center j|<2*radius j ∧ |y-1/2|<siteH j) ∨
          (4*radius j < |x-center j| ∧ |x-center j|<12*radius j)) →
        point x y ∉ P.cracks.cut) ∧
    (∀ᶠ j : ℕ in atTop,
      ¬Nonempty (NotchSlices (fidelity (dyadicScale (j+1))) (siteH j)
        (C*fidelity (dyadicScale (j+1))*Real.sqrt (gap (dyadicScale (j+1)))) M)) := by
  refine ⟨fixedImage_smooth, ?_,?_⟩
  · intro P hP j x y hxy
    exact supported_pair_avoids_notch_and_buffers hP j hxy
  · exact (tendsto_add_atTop_nat 1).eventually (large_notch_obstruction hC)

#print axioms fixed_smooth_notch_certificate
#print axioms fixedImage_smooth
#print axioms supported_pair_avoids_notch_and_buffers
#print axioms strict_gap_excludes_supported_minimum

end MumfordShah
