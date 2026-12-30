import NT.MetricGeometry.SparseBranches.LocalGradientSlab

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology
namespace SparseBranching
noncomputable section

def reachableIndices (n : ℕ) (x : RealPosition) (R : ℕ) : Finset ℕ :=
  Finset.univ.image (fun j : ReachableBit n x R => j.val.val)

theorem reachableIndices_card_le (n : ℕ) (x : RealPosition) (R : ℕ) :
    (reachableIndices n x R).card≤2*R+1 :=
  Finset.card_image_le.trans (by simpa using reachableBit_card_le n x R)

lemma reachableIndices_mem_iff (n : ℕ) (x : RealPosition) (R j : ℕ) :
    j∈reachableIndices n x R ↔
      ∃ h : j<n.sqrt, ∃ y∈wormholeSet n ⟨j,h⟩, |x.val-y.val| < (R:ℝ)*radius n := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨i.val.isLt,i.property⟩
  · rintro ⟨h,hw⟩
    exact Finset.mem_image.mpr ⟨⟨⟨j,h⟩,hw⟩,Finset.mem_univ _,rfl⟩

lemma LocalStream.bit_eq_of_not_reachable {n R : ℕ} {x : RealPosition} {b c : BitStream}
    (h : LocalStream n x R b c) {j : ℕ} (hj : j<n.sqrt) (hn : j∉reachableIndices n x R) :
    c j=b j :=
  h ⟨j,hj⟩ (fun hw => hn ((reachableIndices_mem_iff n x R j).mpr ⟨hj,hw⟩))

lemma reachableIndices_near_birth (n : ℕ) (x : RealPosition) (R j : ℕ)
    (h : j∈reachableIndices n x R) :
    ∃ w∈bitWormholes j, |x.val-w.val| < (R:ℝ)*radius n := by
  obtain ⟨hj,w,hw,hd⟩ := (reachableIndices_mem_iff n x R j).mp h
  have hL : birthLevel j≤n := Nat.le_sqrt'.mp hj
  exact ⟨w,by rwa [← bitWormholes_stable j hL],hd⟩

lemma finer_birth_ge (n j : ℕ) (hj : n.sqrt≤j) : n+1≤birthLevel j := by
  have h := Nat.succ_le_succ_sqrt' n
  unfold birthLevel
  exact h.trans (Nat.pow_le_pow_left (by omega) 2)

lemma radius_antitone : Antitone radius := by
  intro a b hab
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hab

lemma finer_birth_radius_le (n j : ℕ) (hj : n.sqrt≤j) : birthRadius j≤radius n :=
  radius_antitone ((Nat.le_succ n).trans (finer_birth_ge n j hj))

lemma birth_tail_radii_le (n : ℕ) : ∑' j : ℕ, birthRadius (n.sqrt+j) ≤ radius n := by
  have hle (j : ℕ) : n+1+j≤birthLevel (n.sqrt+j) := by
    have h := Nat.succ_le_succ_sqrt' n
    have he : (n.sqrt+j+1)^2=(n.sqrt+1)^2+2*(n.sqrt+1)*j+j^2 := by ring
    unfold birthLevel
    rw [he]
    have hu : j≤2*(n.sqrt+1)*j := by
      exact (one_mul j).symm.trans_le (Nat.mul_le_mul_right j (by omega))
    omega
  have hsum : Summable (fun j : ℕ => birthRadius (n.sqrt+j)) := by
    simpa [birthRadius,Nat.add_comm] using (summable_nat_add_iff (k:=n.sqrt)).2 sum_birth_radii
  have hsv : Summable (fun j : ℕ => radius (n+1+j)) := by
    simp_rw [radius_add]
    exact radius_summable.mul_left _
  refine (hsum.tsum_le_tsum (fun j => radius_antitone (hle j)) hsv).trans_eq ?_
  simp_rw [radius_add (n+1)]
  rw [tsum_mul_left]
  have h2 : (∑' j, radius j)=2 := by
    unfold radius
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [h2,radius_add]
  norm_num [radius]
  ring

/-- Use the centre's nearby wormhole for old accessible bits and
the birth-scale window for new bits. Unreachable old bits have no cost. -/
def localizedRadius (n : ℕ) (x : RealPosition) (u : ℝ) (j : ℕ) : ℝ :=
  if n.sqrt≤j then birthRadius j
  else if j∈reachableIndices n x 2 then 5*u else 0

lemma localizedRadius_nonneg (n : ℕ) (x : RealPosition) {u : ℝ} (hu : 0≤u) (j : ℕ) :
    0≤localizedRadius n x u j := by
  unfold localizedRadius
  split_ifs
  · exact (radius_pos _).le
  · linarith only [hu]
  · rfl

lemma localizedRadius_le (n : ℕ) (x : RealPosition) {u : ℝ} (hu : 0≤u)
    (hn : radius n≤2*u) (j : ℕ) : localizedRadius n x u j≤5*u := by
  unfold localizedRadius
  split_ifs with hj hk
  · exact (finer_birth_radius_le n j hj).trans (by linarith only [hn,hu])
  · rfl
  · linarith only [hu]

lemma localizedRadius_old_support (n : ℕ) (x : RealPosition) (u : ℝ) {j : ℕ}
    (hj : j∈reachableIndices n x 2) : localizedRadius n x u j=5*u := by
  obtain ⟨h,_⟩ := (reachableIndices_mem_iff n x 2 j).mp hj
  simp [localizedRadius,not_le.mpr h,hj]

theorem localizedRadius_sum_le (n : ℕ) (x : RealPosition) {u : ℝ} (hu : 0≤u)
    (hn : radius n≤2*u) : ∑' j, ENNReal.ofReal (localizedRadius n x u j)≤ENNReal.ofReal (27*u) := by
  let T := reachableIndices n x 2
  let w : ℕ → ℝ := fun j => if j∈T then 5*u else 0
  let v : ℕ → ℝ := fun j => if n.sqrt≤j then birthRadius j else 0
  have he (j : ℕ) : localizedRadius n x u j=w j+v j := by
    by_cases h : j∈T
    · have hr : j∈reachableIndices n x 2 := h
      obtain ⟨hj,_⟩ := (reachableIndices_mem_iff n x 2 j).mp hr
      simp [localizedRadius,w,v,h,hr,not_le.mpr hj]
    · have hr : j∉reachableIndices n x 2 := h
      by_cases hj : n.sqrt≤j <;> simp [localizedRadius,w,v,h,hr,hj]
  have hw : Summable w := summable_of_ne_finset_zero (s:=T) fun j hj => by simp [w,hj]
  have hv : Summable v := by
    apply (summable_nat_add_iff (k:=n.sqrt)).1
    have hs : Summable (fun j => birthRadius (j+n.sqrt)) :=
      (summable_nat_add_iff (k:=n.sqrt)).2 sum_birth_radii
    simpa only [v,show ∀ j : ℕ, n.sqrt≤j+n.sqrt from fun j => by omega,if_true] using hs
  have hw' : ∑' j, w j≤25*u := by
    rw [tsum_eq_sum (s:=T) (fun j hj => by simp [w,hj])]
    simp only [w,Finset.sum_ite_mem,Finset.inter_self,Finset.sum_const,nsmul_eq_mul]
    have hT : (T.card:ℝ)≤5 := by exact_mod_cast reachableIndices_card_le n x 2
    nlinarith only [hT,hu]
  have hv' : ∑' j, v j≤radius n := by
    have hshift := hv.sum_add_tsum_nat_add n.sqrt
    have hz : (∑ j∈Finset.range n.sqrt, v j)=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [v,not_le.mpr (Finset.mem_range.mp hj)]
    rw [hz,zero_add] at hshift
    rw [← hshift]
    have hg (j : ℕ) : v (j+n.sqrt)=birthRadius (n.sqrt+j) := by
      rw [Nat.add_comm j n.sqrt]
      exact if_pos (Nat.le_add_right _ _)
    simp_rw [hg]
    exact birth_tail_radii_le n
  have hsum : Summable (fun j => localizedRadius n x u j) := by simpa only [he] using hw.add hv
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => localizedRadius_nonneg n x hu j) hsum]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [he]
  rw [hw.tsum_add hv]
  linarith only [hw',hv',hn]

/-- The chosen bit paths can use any verified wormholes. -/
theorem splice_horizontalControl_at_wormholes {f : TowerLimit→ℝ} {g : TowerLimit→ℝ≥0∞}
    (hf : Continuous f) (hg : IsHorizontalUpperControl f g) (x : RealPosition) (b c : BitStream)
    (w : ℕ→RealPosition) (hw : ∀ j, w j∈bitWormholes j) :
    edist (f (horizontalSheet b x)) (f (horizontalSheet c x))≤
      ∑' j, if b j=c j then 0 else
        (∫⁻ t in uIcc x.val (w j).val, g (horizontalCurve (spliceBits b c j) t))+
        (∫⁻ t in uIcc x.val (w j).val, g (horizontalCurve (spliceBits b c (j+1)) t)) := by
  let C (j : ℕ) := if b j=c j then 0 else
    (∫⁻ t in uIcc x.val (w j).val, g (horizontalCurve (spliceBits b c j) t))+
    (∫⁻ t in uIcc x.val (w j).val, g (horizontalCurve (spliceBits b c (j+1)) t))
  have hs (j : ℕ) : edist (f (horizontalSheet (spliceBits b c j) x))
      (f (horizontalSheet (spliceBits b c (j+1)) x))≤C j := by
    by_cases he : b j=c j
    · simp [C,he,spliceBits_eq_next_of_same b c he]
    · simp only [C,if_neg he]
      rw [spliceBits_update]
      exact switch_horizontalControl hg _ j (c j) x (w j) (hw j)
  have h (k : ℕ) : edist (f (horizontalSheet b x)) (f (horizontalSheet (spliceBits b c k) x))≤
      ∑ j∈Finset.range k, C j := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [Finset.sum_range_succ]
      exact (edist_triangle _ (f (horizontalSheet (spliceBits b c k) x)) _).trans
        (add_le_add hk (hs k))
  have ht := hf.continuousAt.tendsto.comp (spliceBits_horizontal_tendsto b c x)
  apply le_of_tendsto' (tendsto_const_nhds.edist ht)
  intro k
  exact (h k).trans (ENNReal.sum_le_tsum (Finset.range k))

/-- The chosen bit paths can use any verified wormholes. -/
theorem splice_upperGradient_at_wormholes {f : TowerLimit→ℝ} {g : TowerLimit→ℝ≥0∞}
    (hf : Continuous f) (hg : IsArcUpperGradient f g) (x : RealPosition) (b c : BitStream)
    (w : ℕ→RealPosition) (hw : ∀ j, w j∈bitWormholes j) :
    edist (f (horizontalSheet b x)) (f (horizontalSheet c x))≤
      ∑' j, if b j=c j then 0 else
        (∫⁻ t in uIcc x.val (w j).val, g (horizontalCurve (spliceBits b c j) t))+
        (∫⁻ t in uIcc x.val (w j).val, g (horizontalCurve (spliceBits b c (j+1)) t)) :=
  splice_horizontalControl_at_wormholes hf hg.horizontalControl x b c w hw

#print axioms localizedRadius_sum_le
#print axioms splice_upperGradient_at_wormholes

end
end SparseBranching
