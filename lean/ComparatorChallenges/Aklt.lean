/- Frozen reference for family 031. Keep separate from the candidate import graph. -/
import NT.MathematicalPhysics.Aklt.SquaredMagnetization

open Complex Finset Matrix Filter
open scoped BigOperators Matrix ComplexOrder ComplexConjugate Topology

namespace AKLT.CoarseRegion

open Site FiniteTensor LocalAlgebra

attribute [local instance] siteDecEq

/-- The cell-coordinate bijection counts every averaging site exactly
once, even when its chain crosses the boundary of the box. -/
theorem allCellCubeSites_eq_map (d N : ℕ) :
    allCellCubeSites d N =
      ((cube d N).product (univ : Finset (SpinCells d))).map
        (cellCoordinates (d:=d) (r:=8*(d+1))).symm.toEmbedding := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    exact mem_map.mpr ⟨(x,c),mem_product.mpr ⟨hx,mem_univ _⟩,rfl⟩
  · intro hv
    obtain ⟨⟨x,c⟩,hx,rfl⟩ := mem_map.mp hv
    exact mem_biUnion.mpr ⟨c,mem_univ _,mem_image.mpr ⟨x,(mem_product.mp hx).1,rfl⟩⟩

theorem allCellCubeSites_card (d N : ℕ) :
    (allCellCubeSites d N).card = (cube d N).card*Fintype.card (SpinCells d) := by
  rw [allCellCubeSites_eq_map,card_map]
  change ((cube d N) ×ˢ (univ : Finset (SpinCells d))).card=_
  rw [card_product,card_univ]

/-- The double cube/cell average is literally the physical site sum
divided by the physical volume. -/
theorem cubeMagnetization_eq_volume_average (d N : ℕ) (a : Fin 3) :
    cubeMagnetization d N a =
      (((allCellCubeSites d N).card:ℂ)⁻¹) • ∑ v : ↥(allCellCubeSites d N),
        spinMatrixOn d (allCellCubeSites d N) v a := by
  classical
  let T := allCellCubeSites d N
  let C := cube d N
  let f (u : Site d (8*(d+1))) : PhysicalLocal d T :=
    if h : u∈T then spinMatrixOn d T ⟨u,h⟩ a else 0
  have hF (v : T) : f v.val=spinMatrixOn d T v a := dif_pos v.property
  have hsum : (∑ v : T, spinMatrixOn d T v a) =
      ∑ c : SpinCells d, ∑ w∈C, cellSpinOn d T c a w := by
    calc
      _ = ∑ v : T, f v.val := sum_congr rfl (fun v _ => (hF v).symm)
      _ = ∑ v∈T, f v := Finset.sum_attach _ _
      _ = _ := by
        have hMap : (∑ v∈T, f v) =
            ∑ v∈(C.product (univ : Finset (SpinCells d))).map
              (cellCoordinates (d:=d) (r:=8*(d+1))).symm.toEmbedding, f v :=
          congrArg (fun R : Finset (Site d (8*(d+1))) => ∑ v∈R, f v) (allCellCubeSites_eq_map d N)
        rw [hMap,Finset.sum_map]
        change (∑ v∈C ×ˢ (univ : Finset (SpinCells d)), f (cellSite v.2 v.1))=_
        rw [Finset.sum_product]
        exact Finset.sum_comm
  unfold cubeMagnetization matrixMeanOn
  rw [hsum,←smul_sum,smul_smul,allCellCubeSites_card,Nat.cast_mul,_root_.mul_inv_rev]

/-- The exact complex expectation of the square tends to zero; the
local spin average is self-adjoint, so no imaginary part is lost. -/
theorem ground_cube_squared_magnetization_zero_complex (d : ℕ) (ω : AKLTAlgebraicState d)
    (hG : IsAlgebraicGroundState d ω) (a : Fin 3) :
    Tendsto (fun n : ℕ => ω.evalLocal (allCellCubeSites d (n+1))
      (cubeMagnetization d (n+1) a * cubeMagnetization d (n+1) a)) atTop (𝓝 0) := by
  let Z (n : ℕ) := ω.evalLocal (allCellCubeSites d (n+1))
      (cubeMagnetization d (n+1) a * cubeMagnetization d (n+1) a)
  have him (n : ℕ) : (Z n).im=0 := by
    let S := allCellCubeSites d (n+1)
    let A := cubeMagnetization d (n+1) a
    haveI : Nonempty (Config (Fin (2*(d+1)+1)) S) := ⟨fun _ => 0⟩
    apply Complex.conj_eq_iff_im.mp
    have he := (ω.localState S).expect_adjoint (A*A)
    have hA : Aᴴ=A := cubeMagnetization_adjoint d (n+1) a
    rw [conjTranspose_mul,hA] at he
    exact he
  have he (n : ℕ) : ((Z n).re:ℂ)=Z n := Complex.ext (by simp) (by simpa using (him n).symm)
  have hr := ground_cube_squared_magnetization_zero d ω hG a
  change Tendsto (fun n => (Z n).re) atTop (𝓝 0) at hr
  have hc : Tendsto (fun n => ((Z n).re:ℂ)) atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).comp hr
  exact hc.congr he

end AKLT.CoarseRegion

namespace AKLT

open Site CoarseRegion Filter

attribute [local instance] CoarseRegion.siteDecEq

/-- Positive squared staggered order would require some algebraic
ground state for which the physical-volume average fails to have
vanishing squared expectation in at least one Cartesian component. -/
def HasSquaredNeelOrder (d : ℕ) : Prop :=
  ∃ ω : AKLTAlgebraicState d, IsAlgebraicGroundState d ω ∧ ∃ a : Fin 3,
    ¬ Tendsto (fun n : ℕ => ω.evalLocal (allCellCubeSites d (n+1))
      (cubeMagnetization d (n+1) a * cubeMagnetization d (n+1) a)) atTop (𝓝 0)

theorem not_hasSquaredNeelOrder (d : ℕ) : ¬HasSquaredNeelOrder d := by
  rintro ⟨ω,hω,a,ha⟩
  exact ha (ground_cube_squared_magnetization_zero_complex d ω hω a)

/-- Counterexamples to any universal high-dimension/high-coordination
threshold in the arbitrary-periodic-lattice clause: coarse dimension
d+1 and the common degree 2(d+1) can exceed both given thresholds.
The explicit periodic lattice uses the same physical maximal-spin
projector on every edge. -/
theorem aklt_high_degree_no_neel_counterexamples (dimension degree : ℕ) :
    ∃ d : ℕ, dimension ≤ d+1 ∧ degree ≤ 2*(d+1) ∧
      (lattice d (8*(d+1))).Connected ∧ (lattice d (8*(d+1))).IsBipartite ∧
      (∀ v, Nat.card ((lattice d (8*(d+1))).neighborSet v)=2*(d+1)) ∧
      ¬ HasSquaredNeelOrder d := by
  let d := dimension+degree+1
  obtain ⟨hc,hb,hz,_⟩ := Site.decorated_lattice d (8*(d+1))
  exact ⟨d,by unfold d; omega,by unfold d; omega,hc,hb,hz,not_hasSquaredNeelOrder d⟩

#print axioms CoarseRegion.cubeMagnetization_eq_volume_average
#print axioms CoarseRegion.ground_cube_squared_magnetization_zero_complex
#print axioms aklt_high_degree_no_neel_counterexamples

end AKLT
