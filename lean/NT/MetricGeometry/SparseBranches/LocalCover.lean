import NT.MetricGeometry.SparseBranches.SquareStar

open Set Filter
open scoped Topology
namespace SparseBranching
noncomputable section

/-- The bit can change in the radius-R-edge ball only if one of its
gluing points is in the corresponding base interval. -/
def ReachableBit (n : ℕ) (x : RealPosition) (R : ℕ) :=
  {j : BranchBit n // ∃ y∈wormholeSet n j, |x.val-y.val| < (R:ℝ)*radius n}

instance reachableBit_finite (n : ℕ) (x : RealPosition) (R : ℕ) :
    Finite (ReachableBit n x R) := inferInstanceAs (Finite (Subtype _))

instance reachableBit_fintype (n : ℕ) (x : RealPosition) (R : ℕ) :
    Fintype (ReachableBit n x R) := Fintype.ofFinite _

lemma nearby_grid_index (n : ℕ) (x : RealPosition) (R : ℕ) (t : Position n)
    (ht : |x.val-(dyadicPoint t).val| < (R:ℝ)*radius n) :
    let L := ⌊(2:ℝ)^n*x.val⌋₊
    L≤t.val+R ∧ t.val+R-L<2*R+1 := by
  let d := (2:ℝ)^n
  let X := d*x.val
  let L := ⌊X⌋₊
  have hd : 0<d := by unfold d; positivity
  have hX : 0≤X := mul_nonneg hd.le x.property.1
  have hc : (L:ℝ)≤X := Nat.floor_le hX
  have hd' : X<(L:ℝ)+1 := Nat.lt_floor_add_one X
  have ht' : |X-(t.val:ℝ)|<(R:ℝ) := by
    rw [radius_eq_inv_two_pow] at ht
    change |x.val-(t.val:ℝ)/d| < (R:ℝ)*d⁻¹ at ht
    change |d*x.val-(t.val:ℝ)| < _
    have hm := mul_lt_mul_of_pos_left ht hd
    rw [← abs_of_pos hd,← abs_mul,abs_of_pos hd,mul_sub,mul_div_cancel₀ _ hd.ne'] at hm
    rw [show d*((R:ℝ)*d⁻¹)=(R:ℝ) by field_simp] at hm
    exact hm
  rw [abs_lt] at ht'
  have h₀ : (L:ℝ)≤(t.val:ℝ)+(R:ℝ) := by linarith only [hc,ht'.2]
  have h₁ : (t.val:ℝ)+(R:ℝ)<(L:ℝ)+2*(R:ℝ)+1 := by linarith only [hd',ht'.1]
  have h₀' : L≤t.val+R := by exact_mod_cast h₀
  have h₁' : t.val+R<L+2*R+1 := by exact_mod_cast h₁
  change L≤t.val+R ∧ t.val+R-L<2*R+1
  exact ⟨h₀',by omega⟩

theorem reachableBit_card_le (n : ℕ) (x : RealPosition) (R : ℕ) :
    Fintype.card (ReachableBit n x R)≤2*R+1 := by
  classical
  have he (j : ReachableBit n x R) :
      ∃ t : Position n, midpointAt t j.val ∧ |x.val-(dyadicPoint t).val| < (R:ℝ)*radius n := by
    obtain ⟨_,⟨t,ht,rfl⟩,hd⟩ := j.property
    exact ⟨t,ht,hd⟩
  choose t ht hd using he
  let L := ⌊(2:ℝ)^n*x.val⌋₊
  let k (j : ReachableBit n x R) : Fin (2*R+1) :=
    ⟨(t j).val+R-L,(nearby_grid_index n x R (t j) (hd j)).2⟩
  have hi : Function.Injective k := by
    intro a b hab
    have h₀ : L≤(t a).val+R := (nearby_grid_index n x R (t a) (hd a)).1
    have h₁ : L≤(t b).val+R := (nearby_grid_index n x R (t b) (hd b)).1
    have hh : (t a).val+R-L=(t b).val+R-L := congrArg Fin.val hab
    have htab : t a=t b := Fin.ext (by omega)
    exact Subtype.ext (midpointAt_unique (t a) (ht a) (htab.symm ▸ ht b))
  simpa using Fintype.card_le_of_injective k hi

def AccessibleSheet (n : ℕ) (x : RealPosition) (R : ℕ) (s : Sheet n) :=
  {t : Sheet n //
    ∀ j : BranchBit n, (¬∃ y∈wormholeSet n j, |x.val-y.val| < (R:ℝ)*radius n) → t j=s j}

instance accessibleSheet_fintype (n : ℕ) (x : RealPosition) (R : ℕ) (s : Sheet n) :
    Fintype (AccessibleSheet n x R s) := by
  letI : Finite (AccessibleSheet n x R s) := inferInstanceAs (Finite (Subtype _))
  exact Fintype.ofFinite _

theorem accessibleSheet_card_le (n : ℕ) (x : RealPosition) (R : ℕ) (s : Sheet n) :
    Fintype.card (AccessibleSheet n x R s)≤2^(2*R+1) := by
  classical
  let restrict (t : AccessibleSheet n x R s) : ReachableBit n x R → Bool := fun j => t.val j.val
  have hi : Function.Injective restrict := by
    intro a b hab
    apply Subtype.ext
    funext j
    by_cases hj : ∃ y∈wormholeSet n j, |x.val-y.val| < (R:ℝ)*radius n
    · exact congrFun hab ⟨j,hj⟩
    · exact (a.property j hj).trans (b.property j hj).symm
  have h := Fintype.card_le_of_injective restrict hi
  rw [Fintype.card_fun,Fintype.card_bool] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (reachableBit_card_le n x R))

theorem metricBall_sheet_accessible (n : ℕ) (p q : Point n) (R : ℕ)
    (hq : q∈Metric.ball p ((R:ℝ)*radius n)) :
    ∃ t : AccessibleSheet n (pointRaw p).1 R (pointRaw p).2,
      q=pointAt (pointRaw q).1 t.val := by
  have hdist : routeDistance (pointRaw p) (pointRaw q)<(R:ℝ)*radius n := by
    change dist p q < _
    rw [dist_comm]
    exact hq
  obtain ⟨len,hroute,hlen⟩ := exists_route_lt hdist
  refine ⟨⟨(pointRaw q).2,?_⟩,(pointAt_pointRaw q).symm⟩
  intro j hj
  by_contra! hne
  obtain ⟨y,hy,hd⟩ := hroute.changedBit_witness j (Ne.symm hne)
  exact hj ⟨y,hy,hd.trans_lt hlen⟩

/-- To make a mesh cover of a small graph ball, it is enough to
subdivide a uniformly bounded number of interval sheets. -/
theorem metricBall_cover_by_sheets (n : ℕ) (p : Point n) (R : ℕ) :
    Metric.ball p ((R:ℝ)*radius n) ⊆
      ⋃ t : AccessibleSheet n (pointRaw p).1 R (pointRaw p).2,
        (fun x : RealPosition => pointAt x t.val) '' Metric.ball (baseCoordinate p) ((R:ℝ)*radius n) := by
  intro q hq
  obtain ⟨s,hs⟩ := metricBall_sheet_accessible n p q R hq
  exact mem_iUnion.mpr ⟨s,⟨(pointRaw q).1,(baseCoordinate_dist_le q p).trans_lt hq,hs.symm⟩⟩

def localGrid (n : ℕ) (x : RealPosition) (R K : ℕ) (i : Fin (2*R*K+1)) : Set RealPosition :=
  {y | let z := (K:ℝ)*((y.val-x.val)/radius n+(R:ℝ))
       (i.val:ℝ)≤z ∧ z≤(i.val:ℝ)+1}

lemma localGrid_cover (n : ℕ) (x y : RealPosition) (R K : ℕ)
    (hy : y∈Metric.ball x ((R:ℝ)*radius n)) : ∃ i, y∈localGrid n x R K i := by
  have hr := radius_pos n
  change |y.val-x.val| < (R:ℝ)*radius n at hy
  rw [abs_lt] at hy
  have hl : -(R:ℝ)≤(y.val-x.val)/radius n :=
    (le_div_iff₀ hr).mpr (by linarith only [hy.1])
  have hu : (y.val-x.val)/radius n≤(R:ℝ) := (div_le_iff₀ hr).mpr hy.2.le
  let z := (K:ℝ)*((y.val-x.val)/radius n+(R:ℝ))
  have h₀ : 0≤z := mul_nonneg (Nat.cast_nonneg _) (by linarith only [hl])
  have h₁ : z≤((2*R*K:ℕ):ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (show (y.val-x.val)/radius n+(R:ℝ)≤2*(R:ℝ) by
      linarith only [hu]) (Nat.cast_nonneg K)
    push_cast
    linarith only [hh,show (K:ℝ)*(2*(R:ℝ))=2*(R:ℝ)*(K:ℝ) by ring]
  have hq : ⌊z⌋₊≤2*R*K := by exact_mod_cast (Nat.floor_le h₀).trans h₁
  refine ⟨⟨⌊z⌋₊,by omega⟩,?_⟩
  exact ⟨Nat.floor_le h₀,(Nat.lt_floor_add_one z).le⟩

lemma localGrid_diam (n : ℕ) (x : RealPosition) (R K : ℕ) (hK : 0<K)
    (i : Fin (2*R*K+1)) {y z : RealPosition}
    (hy : y∈localGrid n x R K i) (hz : z∈localGrid n x R K i) :
    dist y z≤radius n/(K:ℝ) := by
  have hr := radius_pos n
  have hkr : (0:ℝ)<(K:ℝ) := Nat.cast_pos.mpr hK
  let f (w : RealPosition) := (K:ℝ)*((w.val-x.val)/radius n+(R:ℝ))
  change (i.val:ℝ)≤f y ∧ f y≤(i.val:ℝ)+1 at hy
  change (i.val:ℝ)≤f z ∧ f z≤(i.val:ℝ)+1 at hz
  have hh : |f y-f z|≤1 := abs_le.mpr ⟨by linarith [hy.1,hz.2],by linarith [hy.2,hz.1]⟩
  have he : f y-f z=(K:ℝ)*(y.val-z.val)/radius n := by
    unfold f
    ring
  rw [he,abs_div,abs_mul,abs_of_pos hkr,abs_of_pos hr] at hh
  change |y.val-z.val|≤_
  apply (le_div_iff₀ hkr).mpr
  have h₁ := (div_le_iff₀ hr).mp hh
  linarith only [h₁,show (K:ℝ)*|y.val-z.val|=|y.val-z.val| * (K:ℝ) by ring]

abbrev LocalCoverIndex (n : ℕ) (p : Point n) (R K : ℕ) :=
  AccessibleSheet n (pointRaw p).1 R (pointRaw p).2 × Fin (2*R*K+1)

def localCoverCell (n : ℕ) (p : Point n) (R K : ℕ) (i : LocalCoverIndex n p R K) :
    Set (Point n) :=
  (fun x => pointAt x i.1.val) '' localGrid n (pointRaw p).1 R K i.2

theorem localCoverIndex_card_le (n : ℕ) (p : Point n) (R K : ℕ) :
    Fintype.card (LocalCoverIndex n p R K)≤2^(2*R+1)*(2*R*K+1) := by
  rw [Fintype.card_prod,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (accessibleSheet_card_le n (pointRaw p).1 R (pointRaw p).2)

theorem localCoverCell_covers (n : ℕ) (p : Point n) (R K : ℕ) :
    Metric.ball p ((R:ℝ)*radius n) ⊆ ⋃ i, localCoverCell n p R K i := by
  intro q hq
  obtain ⟨s,y,hy,hyq⟩ := mem_iUnion.mp (metricBall_cover_by_sheets n p R hq)
  obtain ⟨i,hi⟩ := localGrid_cover n (pointRaw p).1 y R K hy
  exact mem_iUnion.mpr ⟨(s,i),y,hi,hyq⟩

theorem localCoverCell_diameter (n : ℕ) (p : Point n) (R K : ℕ) (hK : 0<K)
    (i : LocalCoverIndex n p R K) {q w : Point n}
    (hq : q∈localCoverCell n p R K i) (hw : w∈localCoverCell n p R K i) :
    dist q w≤radius n/(K:ℝ) := by
  obtain ⟨y,hy,rfl⟩ := hq
  obtain ⟨z,hz,rfl⟩ := hw
  rw [(pointAt_isometry i.1.val).dist_eq]
  exact localGrid_diam n (pointRaw p).1 R K hK i.2 hy hz

/-- Use the actual finite projection to cover a local ball in the
limit, with the same count and the uniform tail added to the mesh. -/
theorem limit_local_cover (p : TowerLimit) (n R K : ℕ) (hK : 0<K) :
    ∃ T : LocalCoverIndex n (project n p) R K → Set TowerLimit,
      (Fintype.card (LocalCoverIndex n (project n p) R K) ≤2^(2*R+1)*(2*R*K+1)) ∧
      (Metric.ball p ((R:ℝ)*radius n) ⊆ ⋃ i, T i) ∧
      ∀ i, ∀ q∈T i, ∀ w∈T i, dist q w≤radius n/(K:ℝ)+distortionBudget n := by
  refine ⟨fun i => project n ⁻¹' localCoverCell n (project n p) R K i,
    localCoverIndex_card_le n (project n p) R K,?_,?_⟩
  · intro q hq
    have hqp : project n q∈Metric.ball (project n p) ((R:ℝ)*radius n) :=
      (project_dist_le n q p).trans_lt hq
    obtain ⟨i,hi⟩ := mem_iUnion.mp (localCoverCell_covers n (project n p) R K hqp)
    exact mem_iUnion.mpr ⟨i,hi⟩
  · intro i q hq w hw
    exact (project_dist_error n q w).trans
      (add_le_add_left (localCoverCell_diameter n (project n p) R K hK i hq hw) _)

#print axioms reachableBit_card_le
#print axioms localCoverIndex_card_le
#print axioms limit_local_cover

end
end SparseBranching
