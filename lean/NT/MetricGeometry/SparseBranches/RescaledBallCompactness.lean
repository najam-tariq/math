import NT.MetricGeometry.SparseBranches.LocalCover
import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.Topology.Sequences

open Set Filter Cardinal GromovHausdorff
open scoped Topology
namespace SparseBranching
noncomputable section

def RescaledBall (p : TowerLimit) (n R : ℕ) :=
  {q : TowerLimit // q∈Metric.closedBall p ((R:ℝ)*radius n)}

def oldBallPoint {p : TowerLimit} {n R : ℕ} (q : RescaledBall p n R) : TowerLimit :=
  (show {q : TowerLimit // q∈Metric.closedBall p ((R:ℝ)*radius n)} from q).val

lemma oldBallPoint_mem {p : TowerLimit} {n R : ℕ} (q : RescaledBall p n R) :
    oldBallPoint q∈Metric.closedBall p ((R:ℝ)*radius n) :=
  (show {q : TowerLimit // q∈Metric.closedBall p ((R:ℝ)*radius n)} from q).property

instance rescaledBall_metric (p : TowerLimit) (n R : ℕ) : MetricSpace (RescaledBall p n R) where
  dist x y := dist (oldBallPoint x) (oldBallPoint y)/radius n
  dist_self _ := by rw [dist_self,zero_div]
  dist_comm _ _ := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle _ (oldBallPoint y) _) (radius_pos n).le
  eq_of_dist_eq_zero h := Subtype.ext (dist_eq_zero.mp
    ((div_eq_zero_iff.mp h).resolve_right (radius_pos n).ne'))

lemma rescaledBall_dist {p : TowerLimit} {n R : ℕ} (q w : RescaledBall p n R) :
    dist q w=dist (oldBallPoint q) (oldBallPoint w)/radius n := rfl

instance rescaledBall_nonempty (p : TowerLimit) (n R : ℕ) : Nonempty (RescaledBall p n R) :=
  ⟨⟨p,Metric.mem_closedBall_self (mul_nonneg (Nat.cast_nonneg _) (radius_pos n).le)⟩⟩

instance rescaledBall_compact (p : TowerLimit) (n R : ℕ) : CompactSpace (RescaledBall p n R) := by
  let B := Metric.closedBall p ((R:ℝ)*radius n)
  have hb : IsClosed B := Metric.isClosed_closedBall
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hb.isCompact
  let f : B → RescaledBall p n R := fun q => q
  have hl : LipschitzWith ⟨(radius n)⁻¹, inv_nonneg.mpr (radius_pos n).le⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist x.val y.val/radius n≤(radius n)⁻¹*dist x.val y.val
    rw [div_eq_mul_inv,mul_comm]
  have hI : Set.univ = f '' (Set.univ : Set B) := by
    ext q
    exact ⟨fun _ => ⟨q,mem_univ _,rfl⟩,fun _ => mem_univ _⟩
  apply isCompact_univ_iff.mp
  rw [hI]
  exact isCompact_univ.image hl.continuous

theorem rescaledBall_diam (p : TowerLimit) (n R : ℕ) :
    Metric.diam (Set.univ : Set (RescaledBall p n R))≤2*(R:ℝ) := by
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro x _ y _
  rw [rescaledBall_dist]
  apply (div_le_iff₀ (radius_pos n)).mpr
  have hx : dist (oldBallPoint x) p≤(R:ℝ)*radius n := oldBallPoint_mem x
  have hy : dist (oldBallPoint y) p≤(R:ℝ)*radius n := oldBallPoint_mem y
  have h := dist_triangle (oldBallPoint x) p (oldBallPoint y)
  rw [dist_comm p (oldBallPoint y)] at h
  linarith only [hx,hy,h]

lemma centeredCover_of_cells {X ι : Type} [MetricSpace X] [Nonempty X] [Fintype ι]
    {ε : ℝ} (_hε : 0<ε) (U : ι → Set X) {N : ℕ} (hN : Fintype.card ι≤N)
    (hu : Set.univ ⊆ ⋃ i, U i) (hd : ∀ i, ∀ x∈U i, ∀ y∈U i, dist x y<ε) :
    ∃ S : Set X, (#S)≤N ∧ Set.univ ⊆ ⋃ x∈S, Metric.ball x ε := by
  classical
  let a (i : ι) : X := if h : (U i).Nonempty then Classical.choose h else Classical.choice inferInstance
  have ha i (h : (U i).Nonempty) : a i∈U i := by
    rw [show a i=Classical.choose h by simp only [a,dif_pos h]]
    exact Classical.choose_spec h
  refine ⟨range a,mk_range_le.trans ?_,?_⟩
  · rw [mk_fintype]
    exact_mod_cast hN
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hu hx)
    have hxi : dist x (a i)<ε := hd i x hi (a i) (ha i ⟨x,hi⟩)
    exact mem_iUnion.mpr ⟨a i,mem_iUnion.mpr ⟨⟨i,rfl⟩,hxi⟩⟩

lemma squareRescaled_covers_eventually (p : TowerLimit) (R K : ℕ) (hK : 0<K) :
    ∀ᶠ k : ℕ in atTop, ∃ S : Set (RescaledBall p (k^2) R),
      (#S)≤(2^(2*(R+1)+1)*(2*(R+1)*K+1):ℕ) ∧
      Set.univ ⊆ ⋃ x∈S, Metric.ball x (3/(K:ℝ)) := by
  have hε : 0<(1:ℝ)/(K:ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hK)
  filter_upwards [distortionRatio_square_tends_zero.eventually (gt_mem_nhds hε)] with k hk
  let n := k^2
  obtain ⟨T,hcard,hcov,hdiam⟩ := limit_local_cover p n (R+1) K hK
  let U (i : LocalCoverIndex n (project n p) (R+1) K) : Set (RescaledBall p n R) :=
    oldBallPoint ⁻¹' T i
  apply centeredCover_of_cells (by positivity) U hcard
  · intro x _
    have hx : dist (oldBallPoint x) p ≤ (R:ℝ)*radius n := oldBallPoint_mem x
    have hx' : oldBallPoint x∈Metric.ball p (((R+1:ℕ):ℝ)*radius n) := by
      change dist (oldBallPoint x) p < _
      push_cast
      nlinarith only [hx,radius_pos n]
    have hi : ∃ i, oldBallPoint x∈T i := mem_iUnion.mp (hcov hx')
    obtain ⟨i,hi⟩ := hi
    exact mem_iUnion.mpr ⟨i,hi⟩
  · intro i x hx y hy
    have hd := div_le_div_of_nonneg_right
      (hdiam i (oldBallPoint x) hx (oldBallPoint y) hy) (radius_pos n).le
    rw [add_div,div_right_comm (radius n) (K:ℝ),div_self (radius_pos n).ne'] at hd
    have hk' : distortionBudget n/radius n<1/(K:ℝ) := hk
    change dist (oldBallPoint x) (oldBallPoint y)/radius n<3/(K:ℝ)
    rw [show (3:ℝ)/(K:ℝ)=3*(1/(K:ℝ)) by ring]
    linarith only [hd,hk',hε]

lemma squareRescaled_covers_uniform (p : TowerLimit) (R K : ℕ) (hK : 0<K) :
    ∃ N : ℕ, ∀ k : ℕ, ∃ S : Set (RescaledBall p (k^2) R), (#S)≤N ∧
      Set.univ ⊆ ⋃ x∈S, Metric.ball x (3/(K:ℝ)) := by
  classical
  obtain ⟨M,hM⟩ := eventually_atTop.mp (squareRescaled_covers_eventually p R K hK)
  have hfinite (k : ℕ) : ∃ S : Set (RescaledBall p (k^2) R), S.Finite ∧
      Set.univ ⊆ ⋃ x∈S, Metric.ball x (3/(K:ℝ)) :=
    Metric.totallyBounded_iff.mp isCompact_univ.totallyBounded _ (by positivity)
  choose S hS hcov using hfinite
  let f (k : ℕ) := @Fintype.card (S k) (hS k).fintype
  let C := 2^(2*(R+1)+1)*(2*(R+1)*K+1)
  refine ⟨max C ((Finset.range M).sup f),?_⟩
  intro k
  by_cases hk : M≤k
  · obtain ⟨A,ha,hAc⟩ := hM k hk
    exact ⟨A,ha.trans (by exact_mod_cast le_max_left C ((Finset.range M).sup f)),hAc⟩
  · refine ⟨S k,?_,hcov k⟩
    letI := (hS k).fintype
    rw [mk_fintype]
    change (f k:Cardinal)≤_
    exact_mod_cast (Finset.le_sup (f:=f)
      (Finset.mem_range.mpr (lt_of_not_ge hk))).trans (le_max_right C _)

def squareBallGH (p : TowerLimit) (R k : ℕ) : GHSpace := toGHSpace (RescaledBall p (k^2) R)

theorem squareBallGH_range_totallyBounded (p : TowerLimit) (R : ℕ) :
    TotallyBounded (range (squareBallGH p R)) := by
  classical
  choose K hK using fun n => squareRescaled_covers_uniform p R (n+1) (Nat.succ_pos n)
  have ht : Tendsto (fun n : ℕ => (3:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (show (0:ℝ)≤1 by norm_num))
        tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_const_nhds (x:=(3:ℝ))).mul hnat.inv_tendsto_atTop
  have he (g : GHSpace) (hg : g∈range (squareBallGH p R)) :
      ∃ k, Nonempty (RescaledBall p (k^2) R ≃ᵢ g.Rep) := by
    obtain ⟨k,hk⟩ := hg
    refine ⟨k,toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp ?_⟩
    rw [g.toGHSpace_rep]
    exact hk
  apply GromovHausdorff.totallyBounded (C:=2*(R:ℝ)) (K:=K) ht
  · intro g hg
    obtain ⟨k,⟨e⟩⟩ := he g hg
    have hU : e '' (Set.univ : Set (RescaledBall p (k^2) R))=(Set.univ : Set g.Rep) :=
      image_univ.trans e.range_eq_univ
    rw [← hU,e.diam_image]
    exact rescaledBall_diam p (k^2) R
  · intro g hg n
    obtain ⟨k,⟨e⟩⟩ := he g hg
    obtain ⟨S,hcount,hcov⟩ := hK n k
    refine ⟨e '' S,mk_image_le.trans hcount,?_⟩
    intro x _
    obtain ⟨y,rfl⟩ := e.surjective x
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hcov (mem_univ y))
    obtain ⟨hzS,hzd⟩ := mem_iUnion.mp hz
    refine mem_iUnion.mpr ⟨e z,mem_iUnion.mpr ⟨⟨z,hzS,rfl⟩,?_⟩⟩
    change dist (e y) (e z)<_
    rw [e.isometry.dist_eq]
    simpa only [Nat.cast_succ] using hzd

theorem squareBallGH_range_compactClosure (p : TowerLimit) (R : ℕ) :
    IsCompact (closure (range (squareBallGH p R))) :=
  isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(squareBallGH_range_totallyBounded p R).closure,isClosed_closure.isComplete⟩

/-- One square subsequence on which every integer-radius closed ball
converges in the unpointed compact Gromov–Hausdorff space. -/
theorem squareBallGH_simultaneous_subseq (p : TowerLimit) :
    ∃ (m : ℕ→ℕ) (Y : ℕ→GHSpace), StrictMono m ∧
      ∀ R : ℕ, Tendsto (fun k => squareBallGH p R (m k)) atTop (𝓝 (Y R)) := by
  let C (R : ℕ) := closure (range (squareBallGH p R))
  letI (R : ℕ) : CompactSpace (C R) :=
    isCompact_iff_compactSpace.mp (squareBallGH_range_compactClosure p R)
  let f (k : ℕ) (R : ℕ) : C R :=
    ⟨squareBallGH p R k,subset_closure ⟨k,rfl⟩⟩
  obtain ⟨a,_,m,hm,hlim⟩ := (isCompact_univ : IsCompact (Set.univ : Set ((R : ℕ)→C R))).tendsto_subseq
    (x:=f) (fun _ => mem_univ _)
  exact ⟨m,fun R => (a R).val,hm,fun R =>
    continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hlim R)⟩

#print axioms squareBallGH_range_totallyBounded
#print axioms squareBallGH_simultaneous_subseq

end
end SparseBranching
