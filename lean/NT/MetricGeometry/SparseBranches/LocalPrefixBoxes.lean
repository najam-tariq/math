import NT.MetricGeometry.SparseBranches.PrefixLaws
import NT.MetricGeometry.SparseBranches.LocalCover
import NT.MetricGeometry.SparseBranches.TowerDoubling

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace SparseBranching
noncomputable section

/-- Exactly the streams whose projected sheet can be obtained from
the central sheet by changing only bits with a nearby gluing point. -/
def LocalStream (n : ℕ) (x : RealPosition) (R : ℕ) (b c : BitStream) : Prop :=
  ∀ j : BranchBit n,
    (¬∃ y∈wormholeSet n j, |x.val-y.val| < (R:ℝ)*radius n) → c j.val=b j.val

lemma LocalStream.symm_center {n : ℕ} {x : RealPosition} {R : ℕ} {b c : BitStream}
    (h : LocalStream n x R b c) : LocalStream n x R c b :=
  fun j hj => (h j hj).symm

lemma LocalStream.splice {n : ℕ} {x : RealPosition} {R : ℕ} {b c d : BitStream}
    (hc : LocalStream n x R b c) (hd : LocalStream n x R b d) (k : ℕ) :
    LocalStream n x R b (spliceBits c d k) := by
  intro j hj
  by_cases hk : j.val<k
  · simpa [spliceBits,hk] using hd j hj
  · simpa [spliceBits,hk] using hc j hj

def localizedSheet {n : ℕ} {x : RealPosition} {R : ℕ} {b c : BitStream}
    (h : LocalStream n x R b c) :
    AccessibleSheet n x R (finiteBits n b) :=
  ⟨finiteBits n c,h⟩

theorem LocalStream.of_ball {n R : ℕ} {x t : RealPosition} {b c : BitStream}
    (h : dist (horizontalSheet c t) (horizontalSheet b x)<(R:ℝ)*radius n) :
    LocalStream n x R b c := by
  intro j hj
  by_contra! hd
  have hπ := (project_dist_le n (horizontalSheet c t) (horizontalSheet b x)).trans_lt h
  change dist (pointAt t (finiteBits n c)) (pointAt x (finiteBits n b))<_ at hπ
  rw [dist_comm] at hπ
  have hraw : routeDistance (x,finiteBits n b) (t,finiteBits n c)<(R:ℝ)*radius n := by
    rw [routeDistance_replace (normalized_route _ _) (normalized_route _ _)]
    exact hπ
  obtain ⟨a,ha,ha'⟩ := exists_route_lt hraw
  obtain ⟨y,hy,hy'⟩ := ha.changedBit_witness j (Ne.symm hd)
  exact hj ⟨y,hy,hy'.trans_lt ha'⟩

lemma horizontalSheet_switch_dist_le_at (b : BitStream) (j : ℕ) (c : Bool)
    (x w : RealPosition) (hw : w∈bitWormholes j) :
    dist (horizontalSheet b x) (horizontalSheet (Function.update b j c) x) ≤
      2*|x.val-w.val| := by
  have ht := dist_triangle (horizontalSheet b x) (horizontalSheet b w)
    (horizontalSheet (Function.update b j c) x)
  rw [(horizontalSheet_isometry b).dist_eq,← horizontalSheet_switch b j c w hw,
    (horizontalSheet_isometry _).dist_eq,dist_comm w x] at ht
  change _ ≤ |x.val-w.val|+|x.val-w.val| at ht
  simpa only [two_mul] using ht

def overwriteBits (T : Finset ℕ) (b c : BitStream) : BitStream :=
  fun j => if j∈T then c j else b j

lemma overwriteBits_insert (T : Finset ℕ) (b c : BitStream) (j : ℕ) :
    overwriteBits (insert j T) b c=Function.update (overwriteBits T b c) j (c j) := by
  funext i
  by_cases hi : i=j
  · subst i
    simp [overwriteBits,Function.update_self]
  · simp [overwriteBits,hi,Function.update_of_ne,Finset.mem_insert]

/-- Visit the prescribed gluing location of each bit in a finite set,
returning to the same basepoint between switches. -/
theorem horizontal_overwrite_dist (x : RealPosition) (b c : BitStream) (T : Finset ℕ)
    {ρ : ℝ} (hT : ∀ j∈T, ∃ w∈bitWormholes j, |x.val-w.val|≤ρ) :
    dist (horizontalSheet b x) (horizontalSheet (overwriteBits T b c) x)≤
      (T.card:ℝ)*(2*ρ) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have he : overwriteBits ∅ b c=b := by funext i; simp [overwriteBits]
    rw [he,dist_self]
    simp
  | @insert j T hj ih =>
    have h₁ := ih (fun k hk => hT k (Finset.mem_insert_of_mem hk))
    obtain ⟨w,hw,hwr⟩ := hT j (Finset.mem_insert_self j T)
    have h₂ := horizontalSheet_switch_dist_le_at (overwriteBits T b c) j (c j) x w hw
    rw [overwriteBits_insert,Finset.card_insert_of_notMem hj,Nat.cast_succ]
    have ht := dist_triangle (horizontalSheet b x) (horizontalSheet (overwriteBits T b c) x)
      (horizontalSheet (Function.update (overwriteBits T b c) j (c j)) x)
    linarith only [h₁,h₂,ht,hwr]

/-- A whole box of streams with one of the possible prefixes stays
close to the ball center, not just its original section. The count
is independent of the number of old bits. -/
theorem LocalStream.dist_le {n R : ℕ} {x t : RealPosition} {b c : BitStream}
    (h : LocalStream n x R b c) :
    dist (horizontalSheet c t) (horizontalSheet b x)≤
      ((2*R+1:ℕ):ℝ)*(2*(R:ℝ)*radius n)+distortionBudget n+dist t x := by
  classical
  let T : Finset ℕ :=
    Finset.univ.image (fun j : ReachableBit n x R => j.val.val)
  have hT (k : ℕ) (hk : k∈T) : ∃ w∈bitWormholes k, |x.val-w.val|≤(R:ℝ)*radius n := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨w,hw,hr⟩ := j.property
    have hL : birthLevel j.val.val≤n := Nat.le_sqrt'.mp j.val.isLt
    have he : (⟨j.val.val,Nat.le_sqrt'.mpr hL⟩ : BranchBit n)=j.val := Fin.ext rfl
    exact ⟨w,by rwa [← bitWormholes_stable j.val.val hL,he],hr.le⟩
  have hcard : T.card≤2*R+1 :=
    Finset.card_image_le.trans ((by simpa using reachableBit_card_le n x R) :
      (Finset.univ : Finset (ReachableBit n x R)).card≤2*R+1)
  let c' := overwriteBits T b c
  have he : finiteBits n c'=finiteBits n c := by
    funext j
    change overwriteBits T b c j.val=c j.val
    by_cases hj : j.val∈T
    · simp [overwriteBits,hj]
    · have hab := h j (fun hr => hj (Finset.mem_image.mpr ⟨⟨j,hr⟩,Finset.mem_univ _,rfl⟩))
      simp [overwriteBits,hj,hab]
  have hproj : project n (horizontalSheet c' x)=project n (horizontalSheet c x) := by
    change pointAt x (finiteBits n c')=pointAt x (finiteBits n c)
    rw [he]
  have hclose := project_dist_error n (horizontalSheet c' x) (horizontalSheet c x)
  rw [hproj,dist_self,zero_add] at hclose
  have hmove := horizontal_overwrite_dist x b c T hT
  have hTc : ((T.card:ℕ):ℝ)≤((2*R+1:ℕ):ℝ) := by exact_mod_cast hcard
  have hρ : 0≤2*((R:ℝ)*radius n) :=
    mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (radius_pos _).le)
  have hm := hmove.trans (mul_le_mul_of_nonneg_right hTc hρ)
  have ht := dist_triangle4 (horizontalSheet b x) (horizontalSheet c' x) (horizontalSheet c x)
    (horizontalSheet c t)
  rw [(horizontalSheet_isometry c).dist_eq,dist_comm x t,dist_comm (horizontalSheet b x)] at ht
  linarith only [hm,hclose,ht]

/-- A local ball projects into a real interval and at most 32
finite-prefix boxes. The entire expanded boxes sit in one larger
metric ball, including the mixed prefixes used during transport. -/
theorem local_prefix_box_geometry (x : RealPosition) (b : BitStream) {r : ℝ} (hr : 0<r) :
    ∃ n,
      (min r 1≤radius n ∧ radius n≤2*min r 1) ∧
      Fintype.card (AccessibleSheet n x 2 (finiteBits n b))≤32 ∧
      (∀ t : RealPosition, ∀ c : BitStream,
        horizontalSheet c t∈Metric.ball (horizontalSheet b x) r →
        dist t x<r ∧ LocalStream n x 2 b c) ∧
      (∀ t : RealPosition, ∀ c : BitStream, dist t x≤6*r →
        LocalStream n x 2 b c →
        horizontalSheet c t∈Metric.ball (horizontalSheet b x) (64*r)) := by
  obtain ⟨n,hn,hn'⟩ : ∃ n, min r 1≤radius n ∧ radius n≤2*min r 1 := by
    by_cases hs : r≤1
    · obtain ⟨n,hn,hn'⟩ := coarse_dyadic_level (r:=r/4) (by positivity) (by linarith)
      exact ⟨n,by rw [min_eq_left hs]; linarith only [hn],by rw [min_eq_left hs]; linarith only [hn']⟩
    · refine ⟨0,?_,?_⟩
      · simp [radius,min_eq_right (le_of_not_ge hs)]
      · simp [radius,min_eq_right (le_of_not_ge hs)]
  refine ⟨n,⟨hn,hn'⟩,?_,?_,?_⟩
  · exact accessibleSheet_card_le n x 2 (finiteBits n b)
  · intro t c hp
    constructor
    · have h := (baseCoordinate_dist_le (project 0 (horizontalSheet c t))
        (project 0 (horizontalSheet b x))).trans
          (project_dist_le 0 (horizontalSheet c t) (horizontalSheet b x))
      exact h.trans_lt hp
    · by_cases hr1 : r≤1
      · have h₁ : r≤radius n := by simpa only [min_eq_left hr1] using hn
        have h₂ : dist (horizontalSheet c t) (horizontalSheet b x)<(2:ℝ)*radius n :=
          (show dist (horizontalSheet c t) (horizontalSheet b x)<r from hp).trans_le (by
            linarith only [h₁,radius_pos n])
        exact LocalStream.of_ball (n:=n) (R:=2) (by simpa using h₂)
      · have hrn : radius n≥1 := by simpa only [min_eq_right (le_of_not_ge hr1),ge_iff_le] using hn
        have hz : n=0 := by
          by_contra! h
          have hn1 : 1≤n := by omega
          have hm : radius n≤radius 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn1
          have he : radius 1=(1/2:ℝ) := by norm_num [radius]
          rw [he] at hm
          linarith only [hm,hrn]
        subst n
        intro j
        exact Fin.elim0 j
  · intro t c ht hc
    have h := hc.dist_le (t:=t)
    have hδ := distortionBudget_le n
    change dist (horizontalSheet c t) (horizontalSheet b x)<_
    norm_num at h
    have hn'' : radius n≤2*r := hn'.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    linarith only [h,hδ,ht,hn'',hr]

#print axioms LocalStream.dist_le
#print axioms local_prefix_box_geometry

end
end SparseBranching
