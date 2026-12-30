import NT.MathematicalPhysics.Aklt.SpinBlockTransport

open Complex Finset Matrix Filter
open scoped BigOperators Matrix ComplexOrder Topology ComplexConjugate

namespace AKLT.CoarseRegion

open Site FiniteTensor LocalAlgebra

attribute [local instance] siteDecEq

abbrev SpinCells (d : ℕ) := Cell d (8*(d+1))

noncomputable def cellCubeSupport (d N : ℕ) (c : SpinCells d) : Finset (Site d (8*(d+1))) :=
  (cube d N).image (cellSite c)

/-- The spin of a prescribed cell type at a coarse coordinate,
as a matrix on a finite support. Values off that support are not
used in the cube sums and are set to zero. -/
noncomputable def cellSpinOn (d : ℕ) (T : Finset (Site d (8*(d+1)))) (c : SpinCells d)
    (a : Fin 3) (w : Base d) : PhysicalLocal d T :=
  if h : cellSite c w∈T then spinMatrixOn d T ⟨_,h⟩ a else 0

theorem cellSpinOn_adjoint (d : ℕ) (T : Finset (Site d (8*(d+1)))) (c : SpinCells d)
    (a : Fin 3) (w : Base d) : (cellSpinOn d T c a w)ᴴ=cellSpinOn d T c a w := by
  unfold cellSpinOn
  split_ifs
  · exact spinMatrixOn_adjoint d _ _ _
  · exact conjTranspose_zero

theorem cellSpinOn_squareValue_bound (d : ℕ) (T : Finset (Site d (8*(d+1)))) (c : SpinCells d)
    (a : Fin 3) (w : Base d) (ω : AKLTAlgebraicState d) :
    squareValue (ω.localState T) (cellSpinOn d T c a w) ≤ spinSquareBound (2*(d+1)) := by
  unfold cellSpinOn
  split_ifs
  · exact spinMatrixOn_squareValue_le d T _ a _
  · simpa [squareValue] using spinSquareBound_nonneg (2*(d+1))

theorem lift_cellSpinOn (d : ℕ) {S T : Finset (Site d (8*(d+1)))} (hs : S⊆T)
    (c : SpinCells d) (a : Fin 3) (w : Base d) (hw : cellSite c w∈S) :
    lift hs (cellSpinOn d S c a w)=cellSpinOn d T c a w := by
  simp only [cellSpinOn,dif_pos hw,dif_pos (hs hw)]
  exact lift_spinMatrixOn d hs _ _

/-- Spatial average of one cell type, represented on its canonical support. -/
noncomputable def cellCubeMagnetization (d N : ℕ) (c : SpinCells d) (a : Fin 3) :
    PhysicalLocal d (cellCubeSupport d N c) :=
  matrixMeanOn (cube d N) (cellSpinOn d _ c a)

theorem cellCubeMagnetization_lift (d N : ℕ) (c : SpinCells d) (a : Fin 3)
    {T : Finset (Site d (8*(d+1)))} (h : cellCubeSupport d N c⊆T) :
    lift h (cellCubeMagnetization d N c a)=matrixMeanOn (cube d N) (cellSpinOn d T c a) := by
  unfold cellCubeMagnetization matrixMeanOn
  rw [lift_smul,lift_sum]
  congr 1
  apply sum_congr rfl
  intro w hw
  exact lift_cellSpinOn d h c a w (mem_image.mpr ⟨w,hw,rfl⟩)

private theorem matrixMeanOn_adjoint {I X : Type*} [Fintype I] [DecidableEq I]
    (S : Finset X) (A : X → Matrix I I ℂ) (hA : ∀ w∈S, (A w)ᴴ=A w) :
    (matrixMeanOn S A)ᴴ=matrixMeanOn S A := by
  have hs : star ((S.card:ℂ)⁻¹)=(S.card:ℂ)⁻¹ := by simp [star_inv₀]
  unfold matrixMeanOn
  rw [conjTranspose_smul,hs,conjTranspose_sum]
  exact congrArg (((S.card:ℂ)⁻¹) • ·) (sum_congr rfl hA)

theorem cellCubeMagnetization_adjoint (d N : ℕ) (c : SpinCells d) (a : Fin 3) :
    (cellCubeMagnetization d N c a)ᴴ=cellCubeMagnetization d N c a :=
  matrixMeanOn_adjoint _ _ (fun w _ => cellSpinOn_adjoint d _ c a w)

private theorem squareValue_lift_local (d : ℕ) (ω : AKLTAlgebraicState d)
    {S T : Finset (Site d (8*(d+1)))} (h : S⊆T) (A : PhysicalLocal d S) :
    squareValue (ω.localState T) (lift h A)=squareValue (ω.localState S) A := by
  unfold squareValue
  rw [←lift_conjTranspose,←lift_mul]
  exact congrArg Complex.re (ω.compatible h (Aᴴ*A))

/-- The quantity from a one-cell-type cube mean is independent of
the enclosing finite matrix algebra used to calculate it. -/
theorem cellCubeMagnetization_squareValue_on (d N : ℕ) (ω : AKLTAlgebraicState d)
    (c : SpinCells d) (a : Fin 3) {T : Finset (Site d (8*(d+1)))}
    (h : cellCubeSupport d N c⊆T) :
    squareValue (ω.localState T) (matrixMeanOn (cube d N) (cellSpinOn d T c a)) =
      squareValue (ω.localState (cellCubeSupport d N c)) (cellCubeMagnetization d N c a) := by
  rw [←cellCubeMagnetization_lift d N c a h,squareValue_lift_local]

/-- A common algebra containing the unshifted averaging sites and
every translate of the fixed block's host cube used in the average. -/
noncomputable def smoothingSupport (d N M : ℕ) (c : SpinCells d) :
    Finset (Site d (8*(d+1))) :=
  cellCubeSupport d N c ∪
    (cube d N).biUnion (fun w => (CubeSites d M).map
      ((translation (r:=8*(d+1)) w).toEquiv.toEmbedding))

private theorem translated_host_subset (d N M : ℕ) (c : SpinCells d) {w : Base d}
    (hw : w∈cube d N) :
    (CubeSites d M).map ((translation (r:=8*(d+1)) w).toEquiv.toEmbedding) ⊆
      smoothingSupport d N M c := by
  intro x hx
  exact mem_union_right _ (mem_biUnion.mpr ⟨w,hw,hx⟩)

/-- One block of actual staggered spins equals the corrected translate
of the host matrix, lifted into the common support. -/
private theorem translated_cell_block_matrix (d N M B : ℕ) (c : SpinCells d) (a : Fin 3)
    (off : Fin B → Base d) (p : Fin B → PhysicalProbe (cube d M) (8*(d+1)))
    (hp : ∀ i, (regionIndex (cube d M) (8*(d+1)) (p i)).val=cellSite c (off i))
    (w : Base d) (hw : w∈cube d N) :
    let T := smoothingSupport d N M c
    let e := (translation (r:=8*(d+1)) w).toEquiv
    ((B:ℂ)⁻¹) • ∑ i, cellSpinOn d T c a (w+off i) =
      (translationSign w:ℂ) • lift (translated_host_subset d N M c hw)
        (relabelMatrix e (mem_mapped_support e (CubeSites d M)) (cubeSpinBlock d M B p a)) := by
  dsimp only
  let T := smoothingSupport d N M c
  let e := (translation (r:=8*(d+1)) w).toEquiv
  let h := mem_mapped_support e (CubeSites d M)
  let g := translated_host_subset d N M c hw
  change ((B:ℂ)⁻¹) • ∑ i, cellSpinOn d T c a (w+off i) =
      (translationSign w:ℂ) • lift g (relabelMatrix e h (cubeSpinBlock d M B p a))
  rw [cubeSpinBlock,relabelMatrix_smul,lift_smul,relabelMatrix_sum,lift_sum]
  rw [smul_comm (translationSign w:ℂ) ((B:ℂ)⁻¹)]
  apply congrArg (((B:ℂ)⁻¹) • ·)
  rw [smul_sum]
  apply sum_congr rfl
  intro i _
  let v := regionIndex (cube d M) (8*(d+1)) (p i)
  have ht : translate w v.val∈T := g ((h v.val).mp v.property)
  have hv : translate w v.val=cellSite c (w+off i) := by
    rw [hp i,translate_cellSite]
  have hmem : cellSite c (w+off i)∈T := hv ▸ ht
  rw [cellSpinOn,dif_pos hmem]
  rw [show cubeSignedSpin d M (p i) a = spinMatrixOn d (CubeSites d M) v a from rfl,
    signedSpin_translate_lift d w h g v a]
  exact congrArg (fun x : T => spinMatrixOn d T x a) (Subtype.ext hv.symm)

/-- The mean of the squared translated blocks is exactly the block
square evaluated in the finite average state, not an approximation. -/
theorem translated_cell_block_square_mean_eq (d N M B : ℕ) (hN : 0<N)
    (ω : AKLTAlgebraicState d) (c : SpinCells d) (a : Fin 3)
    (off : Fin B → Base d) (p : Fin B → PhysicalProbe (cube d M) (8*(d+1)))
    (hp : ∀ i, (regionIndex (cube d M) (8*(d+1)) (p i)).val=cellSite c (off i)) :
    let T := smoothingSupport d N M c
    (∑ w∈cube d N, squareValue (ω.localState T)
        (((B:ℂ)⁻¹) • ∑ i, cellSpinOn d T c a (w+off i)))/((cube d N).card:ℝ) =
      ((cubeTranslationAverage d N hN ω).evalLocal (CubeSites d M)
        (cubeSpinBlock d M B p a * cubeSpinBlock d M B p a)).re := by
  dsimp only
  let C := cube d N
  let T := smoothingSupport d N M c
  let M₀ := cubeSpinBlock d M B p a
  let F (w : Base d) := ((ω.pullback (translation (r:=8*(d+1)) w).toEquiv).evalLocal
    (CubeSites d M) (M₀*M₀)).re
  have he (w : Base d) (hw : w∈C) :
      squareValue (ω.localState T) (((B:ℂ)⁻¹) • ∑ i, cellSpinOn d T c a (w+off i))=F w := by
    rw [translated_cell_block_matrix d N M B c a off p hp w hw]
    exact translated_cubeSpinBlock_squareValue d M B w p a ω
      (mem_mapped_support (translation w).toEquiv (CubeSites d M)) (translated_host_subset d N M c hw)
  rw [cubeTranslationAverage_evalLocal,Complex.re_sum]
  have hreal : ((cube d N).card:ℂ)⁻¹=Complex.ofReal (((cube d N).card:ℝ)⁻¹) := by
    simp only [Complex.ofReal_inv,Complex.ofReal_natCast]
  simp only [hreal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change (∑ w∈C, squareValue (ω.localState T)
        (((B:ℂ)⁻¹) • ∑ i, cellSpinOn d T c a (w+off i)))/(C.card:ℝ) =
      ∑ w : ↥C, (C.card:ℝ)⁻¹*F w.val
  rw [sum_congr rfl he,←Finset.mul_sum,div_eq_mul_inv,mul_comm]
  have hAttach : (∑ w : ↥C, F w.val)=∑ w∈C, F w := Finset.sum_attach C F
  rw [hAttach]

/-- No squared macroscopic magnetization for one cell type in any
infinite algebraic ground state. -/
theorem ground_cellCubeMagnetization_square_zero (d : ℕ) (ω : AKLTAlgebraicState d)
    (hG : IsAlgebraicGroundState d ω) (c : SpinCells d) (a : Fin 3) :
    Tendsto (fun n : ℕ => squareValue (ω.localState (cellCubeSupport d (n+1) c))
      (cellCubeMagnetization d (n+1) c a)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro ε hε
    exact Eventually.of_forall (fun n => hε.trans_le (squareValue_nonneg _ _))
  · intro ε hε
    obtain ⟨M,B,margin,gap,p,hB,hp,hsmall⟩ :=
      averaged_separated_cubeSpinBlock_square_small d ω hG c a (ε/6) (by linarith)
    let off (i : Fin B) := separatedOffset d margin gap i.val
    let T (n : ℕ) := smoothingSupport d (n+1) M c
    let A (n : ℕ) := cellSpinOn d (T n) c a
    have hoff (i j) : 0 ≤ off i j := by
      change 0 ≤ separatedOffset d margin gap i.val j
      rw [separatedOffset_apply]
      split_ifs <;> positivity
    have hmean : ∀ᶠ n : ℕ in atTop,
        (∑ w∈cube d (n+1), squareValue (ω.localState (T n))
          (((B:ℂ)⁻¹) • ∑ i, A n (w+off i)))/((cube d (n+1)).card:ℝ) ≤ ε/6 := by
      exact hsmall.mono (fun n hn => by
        rw [translated_cell_block_square_mean_eq d (n+1) M B (Nat.succ_pos n) ω c a off p hp]
        exact hn)
    have hb := eventually_cube_mean_square_le_of_block_bound d B hB off hoff
      (fun n => ω.localState (T n)) A (spinSquareBound (2*(d+1))) (ε/6) (ε/3) (by linarith)
      (fun n w => cellSpinOn_squareValue_bound d (T n) c a w ω) hmean
    refine hb.mono (fun n hn => ?_)
    have he := cellCubeMagnetization_squareValue_on d (n+1) ω c a
      (T:=T n) (subset_union_left)
    change squareValue (ω.localState (T n)) (matrixMeanOn (cube d (n+1)) (A n)) ≤ _ at hn
    rw [he] at hn
    exact hn.trans_lt (by linarith)

/-- All physical sites with anchor in the coarse cube, including the
decorated sites of every cell type at its boundary. -/
noncomputable def allCellCubeSites (d N : ℕ) : Finset (Site d (8*(d+1))) :=
  (univ : Finset (SpinCells d)).biUnion (cellCubeSupport d N)

private theorem cellCubeSupport_subset_all (d N : ℕ) (c : SpinCells d) :
    cellCubeSupport d N c⊆allCellCubeSites d N := by
  intro x hx
  exact mem_biUnion.mpr ⟨c,mem_univ _,hx⟩

/-- Literal staggered average over the cells in the coarse cube.
The cell-coordinate bijection lists every site once, and all cells
have the same finite number of physical spins. -/
noncomputable def cubeMagnetization (d N : ℕ) (a : Fin 3) : PhysicalLocal d (allCellCubeSites d N) :=
  ((Fintype.card (SpinCells d):ℂ)⁻¹) • ∑ c : SpinCells d,
    matrixMeanOn (cube d N) (cellSpinOn d (allCellCubeSites d N) c a)

theorem cubeMagnetization_adjoint (d N : ℕ) (a : Fin 3) :
    (cubeMagnetization d N a)ᴴ=cubeMagnetization d N a := by
  have he : star ((Fintype.card (SpinCells d):ℂ)⁻¹)=(Fintype.card (SpinCells d):ℂ)⁻¹ := by simp [star_inv₀]
  unfold cubeMagnetization
  rw [conjTranspose_smul,he,conjTranspose_sum]
  congr 1
  exact sum_congr rfl (fun c _ => matrixMeanOn_adjoint _ _ (fun w _ => cellSpinOn_adjoint d _ c a w))

/-- Vanishing squared macroscopic staggered magnetization in every
infinite algebraic AKLT ground state, without assuming translation
invariance or frustration freeness. -/
theorem ground_cube_squared_magnetization_zero (d : ℕ) (ω : AKLTAlgebraicState d)
    (hG : IsAlgebraicGroundState d ω) (a : Fin 3) :
    Tendsto (fun n : ℕ => (ω.evalLocal (allCellCubeSites d (n+1))
      (cubeMagnetization d (n+1) a * cubeMagnetization d (n+1) a)).re) atTop (𝓝 0) := by
  let J := SpinCells d
  let T (n : ℕ) := allCellCubeSites d (n+1)
  let A (n : ℕ) (c : J) := matrixMeanOn (cube d (n+1)) (cellSpinOn d (T n) c a)
  have hJ : 0<Fintype.card J := Fintype.card_pos_iff.mpr ⟨none⟩
  have hT (c : J) : Tendsto (fun n : ℕ => squareValue (ω.localState (T n)) (A n c)) atTop (𝓝 0) := by
    apply Tendsto.congr _ (ground_cellCubeMagnetization_square_zero d ω hG c a)
    intro n
    exact (cellCubeMagnetization_squareValue_on d (n+1) ω c a
      (cellCubeSupport_subset_all d (n+1) c)).symm
  have hlim : Tendsto (fun n : ℕ => (∑ c : J, squareValue (ω.localState (T n)) (A n c)) /
      (Fintype.card J:ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_finset_sum (univ : Finset J) (fun c _ => hT c)).div_const (Fintype.card J:ℝ)
    simpa using h
  have hzero (n : ℕ) :
      (ω.evalLocal (T n) (cubeMagnetization d (n+1) a*cubeMagnetization d (n+1) a)).re =
        squareValue (ω.localState (T n)) (cubeMagnetization d (n+1) a) := by
    rw [squareValue,cubeMagnetization_adjoint]
    rfl
  apply Tendsto.congr (fun n => (hzero n).symm)
  apply squeeze_zero (fun n => squareValue_nonneg (ω.localState (T n)) _) _ hlim
  intro n
  exact (ω.localState (T n)).square_mean_le_mean_square (A n) hJ

#print axioms translated_cell_block_square_mean_eq
#print axioms ground_cellCubeMagnetization_square_zero
#print axioms ground_cube_squared_magnetization_zero

end AKLT.CoarseRegion
