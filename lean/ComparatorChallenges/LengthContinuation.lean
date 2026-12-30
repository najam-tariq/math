/- Frozen reference for family 016. Keep separate from the candidate import graph. -/
import NT.GeometryAndTopology.LengthContinuation.FramedModuli

namespace FGLength

open Matrix Complex Set
open scoped MatrixGroups UpperHalfPlane

noncomputable section

def aWord : FreeGroup Bool := FreeGroup.of false
def bWord : FreeGroup Bool := FreeGroup.of true
def cuspWord : FreeGroup Bool := aWord*bWord*aWord⁻¹*bWord⁻¹

def aWinding : FreeGroup Bool →* Multiplicative ℤ :=
  FreeGroup.lift (fun b : Bool => Multiplicative.ofAdd (if b then 0 else 1))

theorem aWinding_cusp : aWinding cuspWord = 1 := by
  simp [cuspWord,aWord,bWord,aWinding]

theorem aWord_nonperipheral (g : FreeGroup Bool) (n : ℤ) :
    aWord ≠ g*cuspWord^n*g⁻¹ := by
  intro h
  have ht := congrArg aWinding h
  simp only [map_mul,map_zpow,map_inv,aWinding_cusp,_root_.one_zpow,mul_one,mul_inv_cancel] at ht
  change aWinding aWord = 1 at ht
  have hh : aWinding aWord = Multiplicative.ofAdd (1:ℤ) := by
    simp [aWinding,aWord]
  rw [hh] at ht
  exact (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ 1) ht

def LengthSpec (A : SLR) (L : ℝ) : Prop :=
  (∀ z : ℍ, L ≤ dist z (A • z)) ∧ ∃ z : ℍ, dist z (A • z) = L

theorem LengthSpec.unique {A : SLR} {L M : ℝ}
    (hL : LengthSpec A L) (hM : LengthSpec A M) : L=M := by
  obtain ⟨x,hx⟩ := hL.2
  obtain ⟨y,hy⟩ := hM.2
  exact le_antisymm ((hL.1 y).trans_eq hy) ((hM.1 x).trans_eq hx)

theorem realLengthSpec {a : ℝ} (ha : 1 < a) :
    LengthSpec (diagReal a (by linarith : 0<a).ne') (2 * Real.log a) :=
  ⟨(hyperbolic_length ha).1,UpperHalfPlane.I,(hyperbolic_length ha).2⟩

theorem complexify_diag_general {a : ℝ} (h : a ≠ 0) :
    complexify (diagReal a h) = diag (a:ℂ) (by exact_mod_cast h) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [complexify,diagReal,diag]

theorem complexify_trace (A : SLR) :
    trace (complexify A).val = ((trace A.val : ℝ) : ℂ) := by
  simp [complexify,Matrix.trace_fin_two]

theorem continuedLength_real (r : RawFrame) {a : ℝ} (ha : 1<a)
    (hre : r.a = complexify (diagReal a (by linarith : 0<a).ne'))
    {L : ℝ} (hL : LengthSpec (diagReal a (by linarith : 0<a).ne') L) :
    frameClass r ∈ framedDomain ∧ continuedLength (frameClass r) = (L:ℂ) := by
  have hw : framedTrace (frameClass r) = (((a+a⁻¹)^2 : ℝ):ℂ) := by
    rw [framedTrace_class,hre,complexify_diag_general]
    have hc : (a:ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by linarith)
    simp [traceSq,diag,Matrix.trace_fin_two_of,hc]
  refine ⟨?_,?_⟩
  · change 4 < (framedTrace (frameClass r)).re
    rw [hw,Complex.ofReal_re]
    exact (expanding_eigenvalue ha).1
  · unfold continuedLength
    rw [hw,positive_real_length ha,LengthSpec.unique (realLengthSpec ha) hL]

/-- The positive Markoff locus of the real one-holed torus Fricke
character criterion, restricted to a cusp. -/
def PositiveFrickeCusp (A B : SLR) : Prop :=
  let x := trace A.val
  let y := trace B.val
  let z := trace (A*B).val
  2<x ∧ 2<y ∧ 2<z ∧ x^2+y^2+z^2 = x*y*z

/-- The independently published geometric inputs. The first two fields
about positive structures are Goldman's marked Fricke criterion and
the usual identification of a closed geodesic length with the minimum
displacement of its real holonomy lift. The chosen lamination is the
weight-one simple generator a; the source pairing is its positive
length. No holomorphic continuation is supplied as an input. -/
structure SourceGeometry where
  positive : Set Framed
  quasiFuchsian : Set Framed
  pairing : Framed → ℝ
  frickeStart : ∀ (r : RawFrame) (A B : SLR)
    (_ : r.a = complexify A) (_ : r.b = complexify B),
    PositiveFrickeCusp A B → trace (comm r.a r.b).val = -2 →
    (comm r.a r.b).val 0 1 ≠ 0 → frameClass r ∈ positive
  realPairing : ∀ f ∈ positive, ∃ (r : RawFrame) (a : ℝ) (ha : 1<a),
    frameClass r = f ∧ r.a = complexify (diagReal a (by linarith : 0<a).ne') ∧
    LengthSpec (diagReal a (by linarith : 0<a).ne') (pairing f)
  positiveQuasi : positive ⊆ quasiFuchsian
  quasiFaithful : ∀ r ∈ quasiFuchsian, framedFaithful r

theorem exact_start_fricke :
    PositiveFrickeCusp (diagReal ev (by linarith [ev_gt_one])) specialBReal := by
  let A := diagReal ev (by linarith [ev_gt_one])
  have hA : trace A.val = 3 := by
    apply Complex.ofReal_injective
    rw [← complexify_trace,show A = diagReal ev (by linarith [ev_gt_one]) from rfl,
      complexify_diag,explicit_traceA]
    norm_num
  have hB : trace specialBReal.val = 3 := by
    apply Complex.ofReal_injective
    rw [← complexify_trace,complexify_specialB,explicit_traceB]
    norm_num
  have hAB : trace (A*specialBReal).val = 3 := by
    apply Complex.ofReal_injective
    rw [← complexify_trace,map_mul,show A = diagReal ev (by linarith [ev_gt_one]) from rfl,
      complexify_diag,complexify_specialB,explicit_traceAB]
    norm_num
  unfold PositiveFrickeCusp
  change (2<trace A.val) ∧ (2<trace specialBReal.val) ∧ (2<trace (A*specialBReal).val) ∧
    (trace A.val)^2+(trace specialBReal.val)^2+(trace (A*specialBReal).val)^2 =
      trace A.val * trace specialBReal.val * trace (A*specialBReal).val
  rw [hA,hB,hAB]
  norm_num

theorem SourceGeometry.start_positive (S : SourceGeometry) :
    framedPath startTime ∈ S.positive := by
  apply S.frickeStart (rawFramePath startTime)
    (diagReal ev (by linarith [ev_gt_one])) specialBReal
  · exact complexify_diag.symm
  · change Bpath startTime = complexify specialBReal
    rw [Bpath_start,complexify_specialB]
  · exact exact_start_fricke
  · change trace (comm explicitA (Bpath startTime)).val = -2
    rw [Bpath_comm, explicit_comm_trace]
  · change (comm explicitA (Bpath startTime)).val 0 1 ≠ 0
    rw [Bpath_comm]
    exact explicit_comm_noncentral_entry

theorem SourceGeometry.agrees_with_pairing (S : SourceGeometry) {f : Framed}
    (hf : f ∈ S.positive) :
    f ∈ framedDomain ∧ continuedLength f = (S.pairing f : ℂ) := by
  obtain ⟨r,a,ha,rfl,hr,hL⟩ := S.realPairing f hf
  exact continuedLength_real r ha hr hL

/-- Continuation from the germ of the real length along a continuous
path in a single open holomorphic domain. -/
def ReachedByContinuation (S : SourceGeometry) (z : Framed) : Prop :=
  ∃ U : Set Framed, ∃ F : Framed → ℂ, ∃ path : UnitInterval → Framed,
    IsOpen U ∧ AnalyticOnFramed F U ∧ Continuous path ∧ (∀ t, path t ∈ U) ∧
    path startTime ∈ S.positive ∧ path endTime = z ∧
    ∀ f ∈ S.positive ∩ U, F f = (S.pairing f : ℂ)

/-- The exclusion direction of the printed word “exactly” for this
single nonperipheral real A-lamination. -/
def ExclusiveContinuation (S : SourceGeometry) : Prop :=
  ∀ z, ReachedByContinuation S z → z ∈ S.quasiFuchsian

theorem published_length_counterexample (S : SourceGeometry) :
    ∃ z, ReachedByContinuation S z ∧ z ∉ S.quasiFuchsian := by
  refine ⟨framedPath endTime,?_,fun h => framed_endpoint_not_faithful (S.quasiFaithful _ h)⟩
  exact ⟨framedDomain,continuedLength,framedPath,open_framedDomain,continuation_descends,
    continuous_framedPath,framedPath_mem,S.start_positive,rfl,
    fun _ h => (S.agrees_with_pairing h.1).2⟩

theorem not_published_exclusion (S : SourceGeometry) : ¬ ExclusiveContinuation S := by
  intro h
  obtain ⟨z,hz,hn⟩ := published_length_counterexample S
  exact hn (h z hz)

#print axioms aWord_nonperipheral
#print axioms continuedLength_real
#print axioms not_published_exclusion

end
end FGLength
