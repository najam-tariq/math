import NT.MetricGeometry.SparseBranches.RescaledBallCompactness
import Mathlib.Topology.MetricSpace.Completion

open Set Filter Cardinal
open scoped Topology
namespace SparseBranching
noncomputable section

abbrev scaledDist (k : ℕ) (x y : TowerLimit) : ℝ := dist x y/radius (k^2)

lemma scaledDist_nonneg (k : ℕ) (x y : TowerLimit) : 0≤scaledDist k x y :=
  div_nonneg dist_nonneg (radius_pos _).le

lemma scaledDist_comm (k : ℕ) (x y : TowerLimit) : scaledDist k x y=scaledDist k y x :=
  congrArg (fun d => d/radius (k^2)) (dist_comm x y)

lemma scaledDist_triangle (k : ℕ) (x y z : TowerLimit) :
    scaledDist k x z≤scaledDist k x y+scaledDist k y z := by
  unfold scaledDist
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle x y z) (radius_pos _).le

/-- A uniformly finite labelled net for each integer ball and
each positive reciprocal mesh size in every square rescaling. -/
structure SquareNets (p : TowerLimit) where
  size : ℕ → ℕ → ℕ
  point : (k R K : ℕ) → Fin (size R K+1) → TowerLimit
  point_bound : ∀ (k R K : ℕ) (i : Fin (size R K+1)), scaledDist k (point k R K i) p≤(R:ℝ)
  cover : ∀ (k R K : ℕ) (x : TowerLimit), scaledDist k x p≤(R:ℝ) →
    ∃ i : Fin (size R K+1), scaledDist k x (point k R K i)<3/((K:ℝ)+1)

theorem squareNets_exist (p : TowerLimit) : Nonempty (SquareNets p) := by
  classical
  choose N hN using fun R K => squareRescaled_covers_uniform p R (K+1) (Nat.succ_pos K)
  choose S hS hcov using fun k R K => hN R K k
  have hEmb (k R K : ℕ) : Nonempty (S k R K ↪ Fin (N R K+1)) := by
    apply (Cardinal.le_def _ _).mp
    rw [Cardinal.mk_fintype (Fin (N R K+1)),Fintype.card_fin]
    exact (hS k R K).trans (by exact_mod_cast (Nat.le_succ (N R K)))
  let e (k R K : ℕ) := Classical.choice (hEmb k R K)
  let pick (k R K : ℕ) (i : Fin (N R K+1)) : RescaledBall p (k^2) R :=
    if hi : ∃ t : S k R K, e k R K t=i then (Classical.choose hi).val
      else Classical.choice (rescaledBall_nonempty p (k^2) R)
  have hpick (k R K : ℕ) (s : S k R K) : pick k R K (e k R K s)=s.val := by
    have he : ∃ t : S k R K, e k R K t=e k R K s := ⟨s,rfl⟩
    rw [show pick k R K (e k R K s)=(Classical.choose he).val by simp only [pick,dif_pos he]]
    exact congrArg Subtype.val ((e k R K).injective (Classical.choose_spec he))
  refine ⟨⟨N,fun k R K i => oldBallPoint (pick k R K i),?_,?_⟩⟩
  · intro k R K i
    exact (div_le_iff₀ (radius_pos _)).mpr (oldBallPoint_mem (pick k R K i))
  · intro k R K x hx
    let z : RescaledBall p (k^2) R := ⟨x,(div_le_iff₀ (radius_pos _)).mp hx⟩
    obtain ⟨t,ht⟩ := mem_iUnion.mp (hcov k R K (mem_univ z))
    obtain ⟨htS,htd⟩ := mem_iUnion.mp ht
    refine ⟨e k R K ⟨t,htS⟩,?_⟩
    change scaledDist k x (oldBallPoint (pick k R K (e k R K ⟨t,htS⟩)))<_
    rw [hpick]
    change scaledDist k x (oldBallPoint t)<_
    change scaledDist k x (oldBallPoint t)<_ at htd
    simpa only [Nat.cast_succ] using htd

abbrev NetLabel {p : TowerLimit} (N : SquareNets p) :=
  Option (Σ R : ℕ, Σ K : ℕ, Fin (N.size R K+1))

def labelPoint {p : TowerLimit} (N : SquareNets p) (k : ℕ) : NetLabel N → TowerLimit
  | none => p
  | some ⟨R,K,i⟩ => N.point k R K i

def labelRadius {p : TowerLimit} {N : SquareNets p} : NetLabel N → ℕ
  | none => 0
  | some ⟨R,_,_⟩ => R

lemma labelPoint_bound {p : TowerLimit} (N : SquareNets p) (k : ℕ) (i : NetLabel N) :
    scaledDist k (labelPoint N k i) p≤(labelRadius i:ℝ) := by
  cases i with
  | none => simp [labelPoint,labelRadius,scaledDist]
  | some i =>
    obtain ⟨R,K,j⟩ := i
    exact N.point_bound k R K j

def labelDistance {p : TowerLimit} (N : SquareNets p) (k : ℕ) (i j : NetLabel N) : ℝ :=
  scaledDist k (labelPoint N k i) (labelPoint N k j)

lemma labelDistance_bound {p : TowerLimit} (N : SquareNets p) (k : ℕ) (i j : NetLabel N) :
    labelDistance N k i j∈Icc (0:ℝ) ((labelRadius i:ℝ)+(labelRadius j:ℝ)) := by
  refine ⟨scaledDist_nonneg _ _ _,?_⟩
  have h := scaledDist_triangle k (labelPoint N k i) p (labelPoint N k j)
  rw [scaledDist_comm k p (labelPoint N k j)] at h
  exact h.trans (add_le_add (labelPoint_bound N k i) (labelPoint_bound N k j))

/-- All labelled pair distances converge along one square subsequence. -/
structure SquareDistanceLimit {p : TowerLimit} (N : SquareNets p) where
  subseq : ℕ → ℕ
  mono : StrictMono subseq
  distance : NetLabel N → NetLabel N → ℝ
  converges : ∀ i j, Tendsto (fun k => labelDistance N (subseq k) i j) atTop (𝓝 (distance i j))

theorem squareDistanceLimit_exists {p : TowerLimit} (N : SquareNets p) :
    Nonempty (SquareDistanceLimit N) := by
  let B (z : NetLabel N × NetLabel N) := Icc (0:ℝ) ((labelRadius z.1:ℝ)+(labelRadius z.2:ℝ))
  letI (z : NetLabel N × NetLabel N) : CompactSpace (B z) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let a (k : ℕ) (z : NetLabel N × NetLabel N) : B z :=
    ⟨labelDistance N k z.1 z.2,labelDistance_bound N k z.1 z.2⟩
  obtain ⟨v,_,m,hm,hv⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set ((z : NetLabel N × NetLabel N)→B z))).tendsto_subseq
      (x:=a) fun _ => mem_univ _
  exact ⟨⟨m,hm,fun i j => (v (i,j)).val,fun i j =>
    continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hv (i,j))⟩⟩

def LimitLabels {p : TowerLimit} {N : SquareNets p} (_ : SquareDistanceLimit N) :=
  NetLabel N

instance limitLabels_pseudoMetric {p : TowerLimit} {N : SquareNets p} (L : SquareDistanceLimit N) :
    PseudoMetricSpace (LimitLabels L) where
  dist i j := L.distance i j
  dist_self i := tendsto_nhds_unique (L.converges i i) (by
    simpa only [labelDistance,scaledDist,dist_self,zero_div] using tendsto_const_nhds (x:=(0:ℝ)))
  dist_comm i j := tendsto_nhds_unique (L.converges i j)
    ((L.converges j i).congr fun _ => scaledDist_comm _ _ _)
  dist_triangle i j h :=
    le_of_tendsto_of_tendsto' (L.converges i h) ((L.converges i j).add (L.converges j h)) fun _ =>
      scaledDist_triangle _ _ _ _

abbrev SquareMetricLimit {p : TowerLimit} {N : SquareNets p} (L : SquareDistanceLimit N) :=
  UniformSpace.Completion (LimitLabels L)

def limitLabel {p : TowerLimit} {N : SquareNets p} (L : SquareDistanceLimit N) (i : NetLabel N) :
    SquareMetricLimit L :=
  ↑(show LimitLabels L from i)

def limitOrigin {p : TowerLimit} {N : SquareNets p} (L : SquareDistanceLimit N) :
    SquareMetricLimit L :=
  limitLabel L none

theorem limitLabel_dense {p : TowerLimit} {N : SquareNets p} (L : SquareDistanceLimit N) :
    DenseRange (limitLabel L) := by
  change DenseRange ((↑) : LimitLabels L → SquareMetricLimit L)
  exact UniformSpace.Completion.denseRange_coe

theorem labelDistance_tendsto {p : TowerLimit} {N : SquareNets p} (L : SquareDistanceLimit N)
    (i j : NetLabel N) :
    Tendsto (fun k => labelDistance N (L.subseq k) i j) atTop (𝓝 (dist (limitLabel L i) (limitLabel L j))) := by
  rw [limitLabel,limitLabel,UniformSpace.Completion.dist_eq]
  exact L.converges i j

#print axioms squareNets_exist
#print axioms squareDistanceLimit_exists
#print axioms labelDistance_tendsto

end
end SparseBranching
