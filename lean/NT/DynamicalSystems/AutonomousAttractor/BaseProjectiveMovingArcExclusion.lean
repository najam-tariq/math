import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveInitialRecurrence
import Mathlib.MeasureTheory.Measure.OpenPos

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

/-- The exclusion argument needs only the four actual moving interval
components, their widths, and bounds for their left-endpoint velocities. -/
structure MovingArcs (U : Set ℝ) (W η speed : ℝ) where
  piece : ℝ → InitialArcLabel → Set UnitAddCircle
  left : InitialArcLabel → ℝ → ℝ
  right : InitialArcLabel → ℝ → ℝ
  endpoints : ∀ τ∈U, ∀ i, left i τ < right i τ ∧
    piece τ i = ((↑) : ℝ→UnitAddCircle) '' Ioo (left i τ) (right i τ)
  fundamental : ∀ τ∈U, ∀ i, left i τ∈Icc (-1/4:ℝ) (3/4)
  width : ∀ τ∈U, ∀ i, ∀ x∈piece τ i, ∀ y∈piece τ i, dist x y ≤ W
  derivative : ∀ τ∈U, ∀ i, ∃ d, HasDerivAt (left i) d τ ∧ |d| ≤ speed
  ordered : ∀ τ∈U, ∀ i j, initialVelocityRank i < initialVelocityRank j →
    η ≤ deriv (left j) τ-deriv (left i) τ

namespace MovingArcs

variable {U : Set ℝ} {W η speed : ℝ}

def region (D : MovingArcs U W η speed) (τ : ℝ) : Set UnitAddCircle :=
  ⋃ i, D.piece τ i

def anchor (D : MovingArcs U W η speed) (i : InitialArcLabel) (τ : ℝ) : UnitAddCircle :=
  (D.left i τ:UnitAddCircle)

theorem anchor_dist_le (D : MovingArcs U W η speed) {τ : ℝ} (hτ : τ∈U)
    (i : InitialArcLabel) {x : UnitAddCircle} (hx : x∈D.piece τ i) :
    dist (D.anchor i τ) x ≤ W := by
  obtain ⟨hAB,he⟩ := D.endpoints τ hτ i
  let F (t : ℝ) := dist (t:UnitAddCircle) x
  have hF : Continuous F := (AddCircle.continuous_mk' (1:ℝ)).dist continuous_const
  have hsub : Ioo (D.left i τ) (D.right i τ)⊆{t | F t ≤ W} := by
    intro t ht
    exact D.width τ hτ i _ (he.symm ▸ ⟨t,ht,rfl⟩) _ hx
  have hclose := closure_minimal hsub (isClosed_le hF continuous_const)
  rw [closure_Ioo hAB.ne] at hclose
  exact hclose (left_mem_Icc.mpr hAB.le)

private theorem left_difference_expands (D : MovingArcs U W η speed) {K : Set ℝ}
    (hKU : K⊆U) (hk : Convex ℝ K)
    {i j : InitialArcLabel} (hij : initialVelocityRank i < initialVelocityRank j) :
    ∀ s∈K, ∀ t∈K, s ≤ t → η*(t-s) ≤ (D.left j t-D.left i t)-(D.left j s-D.left i s) := by
  let f (t : ℝ) := D.left j t-D.left i t
  have hd (t : ℝ) (ht : t∈K) : HasDerivAt f (deriv (D.left j) t-deriv (D.left i) t) t := by
    obtain ⟨_,hi,_⟩ := D.derivative t (hKU ht) i
    obtain ⟨_,hj,_⟩ := D.derivative t (hKU ht) j
    exact hj.differentiableAt.hasDerivAt.sub hi.differentiableAt.hasDerivAt
  exact hk.mul_sub_le_image_sub_of_le_deriv (f := f) (C := η)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact D.ordered t (hKU (interior_subset ht)) i j hij)

theorem anchor_moves_le (D : MovingArcs U W η speed) {K : Set ℝ}
    (hKU : K⊆U) (hk : Convex ℝ K) (i : InitialArcLabel) {s t : ℝ}
    (hs : s∈K) (ht : t∈K) :
    dist (D.anchor i s) (D.anchor i t) ≤ speed*|s-t| := by
  have hD (r : ℝ) (hr : r∈K) : HasDerivWithinAt (D.left i) (deriv (D.left i) r) K r := by
    obtain ⟨_,hd,_⟩ := D.derivative r (hKU hr) i
    exact hd.differentiableAt.hasDerivAt.hasDerivWithinAt
  have hB (r : ℝ) (hr : r∈K) : ‖deriv (D.left i) r‖ ≤ speed := by
    obtain ⟨_,hd,hv⟩ := D.derivative r (hKU hr) i
    simpa only [hd.deriv,Real.norm_eq_abs] using hv
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hB hk ht hs
  exact (circle_dist_le_lift_dist _ _).trans (by simpa only [Real.norm_eq_abs] using hh)

def anchorCut (D : MovingArcs U W η speed) (K : Set ℝ) (v : UnitAddCircle) (R : ℝ)
    (i j : InitialArcLabel) : Set ℝ :=
  K ∩ {τ | dist (D.anchor j τ) (D.anchor i τ+v) ≤ R}

private theorem anchorCut_closed (D : MovingArcs U W η speed) {K : Set ℝ}
    (hK : IsClosed K) (hKU : K⊆U) (v : UnitAddCircle) (R : ℝ) (i j : InitialArcLabel) :
    IsClosed (D.anchorCut K v R i j) := by
  have hC (i : InitialArcLabel) : ContinuousOn (D.anchor i) K := by
    intro τ hτ
    obtain ⟨_,hd,_⟩ := D.derivative τ (hKU hτ) i
    exact ((AddCircle.continuous_mk' (1:ℝ)).continuousAt.comp hd.continuousAt).continuousWithinAt
  have hG : ContinuousOn (fun τ => D.anchor i τ+v) K := (hC i).add continuousOn_const
  have hsub : ContinuousOn (fun τ => dist (D.anchor j τ) (D.anchor i τ+v)) K := by
    intro τ hτ
    exact Filter.Tendsto.dist (f := D.anchor j) (g := fun r => D.anchor i r+v) (hC j τ hτ) (hG τ hτ)
  exact hsub.preimage_isClosed_of_isClosed hK isClosed_Iic

/-- A single cross-component shift excludes at most four real strips,
each of length at most 2R/η. -/
theorem anchorCut_volume_le (D : MovingArcs U W η speed) (hη : 0 < η)
    {K : Set ℝ} (hKU : K⊆U) (hK : Convex ℝ K)
    (v : UnitAddCircle) (R : ℝ) {i j : InitialArcLabel} (hij : i≠j) :
    volume (D.anchorCut K v R i j) ≤ ENNReal.ofReal (8*R/η) := by
  have hond (v : UnitAddCircle) (i j : InitialArcLabel)
      (hij' : initialVelocityRank i < initialVelocityRank j) :
      volume (D.anchorCut K v R i j) ≤ ENNReal.ofReal (8*R/η) := by
    have hv' : v∈((↑) : ℝ→UnitAddCircle) '' Icc 0 ((0:ℝ)+1) := by
      rw [AddCircle.coe_image_Icc_eq]
      exact mem_univ _
    obtain ⟨t,ht,hv⟩ := hv'
    let f (τ : ℝ) := D.left j τ-D.left i τ
    let S (k : Fin 4) := realRecurrenceStrip K f (t+((k:ℝ)-2)) R
    have hcover : D.anchorCut K v R i j ⊆ ⋃ k,S k := by
      rintro τ ⟨hτ,hclose⟩
      let z := f τ-t
      have hi := D.fundamental τ (hKU hτ) i
      have hj := D.fundamental τ (hKU hτ) j
      have hz₀ : -2 ≤ z := by dsimp [z,f]; linarith only [hi.2,hj.1,ht.2]
      have hz₁ : z ≤ 1 := by dsimp [z,f]; linarith only [hi.1,hj.2,ht.1]
      have he : dist (D.anchor j τ) (D.anchor i τ+v)=|z-(round z:ℝ)| := by
        rw [dist_eq_norm]
        have hq : D.anchor j τ-(D.anchor i τ+v)=(z:UnitAddCircle) := by
          simp only [anchor,z,f,← hv,AddCircle.coe_sub]
          abel
        rw [hq,AddCircle.norm_eq]
        simp
      obtain ⟨k,hk⟩ := rounded_bounded_lift hz₀ hz₁
      change dist (D.anchor j τ) (D.anchor i τ+v) ≤ R at hclose
      rw [he,hk] at hclose
      exact mem_iUnion.mpr ⟨k,hτ,by simpa only [z,sub_sub] using hclose⟩
    have hsum : (∑ k : Fin 4, ENNReal.ofReal (2*R/η))=ENNReal.ofReal (8*R/η) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      change (4:ℝ≥0∞)*ENNReal.ofReal (2*R/η)=_
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
      congr 1
      ring
    refine (measure_mono hcover).trans ((measure_iUnion_fintype_le volume S).trans ?_)
    rw [← hsum]
    apply Finset.sum_le_sum
    intro k _
    exact realRecurrenceStrip_volume_le hη _ (left_difference_expands D hKU hK hij')
  have hinj : ∀ x y : InitialArcLabel, initialVelocityRank x=initialVelocityRank y → x=y := by
    decide +kernel
  rcases lt_or_gt_of_ne (fun h => hij (hinj i j h)) with h | h
  · exact hond v i j h
  · have he : D.anchorCut K v R i j=D.anchorCut K (-v) R j i := by
      ext τ
      change (_ ∧ dist (D.anchor j τ) (D.anchor i τ+v) ≤ R) ↔
        (_ ∧ dist (D.anchor i τ) (D.anchor j τ+ -v) ≤ R)
      rw [← dist_add_right (D.anchor j τ) (D.anchor i τ+v) (-v),add_neg_cancel_right,dist_comm]
    rw [he]
    exact hond (-v) j i h

abbrev ReturnIndex (N : ℕ) := Fin N × InitialArcLabel × InitialArcLabel

def bad (D : MovingArcs U W η speed) (K : Set ℝ) (ω : UnitAddCircle) (N : ℕ) (R : ℝ) : Set ℝ :=
  ⋃ k : ReturnIndex N, if k.2.1=k.2.2 then ∅
    else D.anchorCut K (((k.1.1:ℤ)+1) • ω) R k.2.1 k.2.2

theorem bad_closed (D : MovingArcs U W η speed) {K : Set ℝ} (hK : IsClosed K) (hKU : K⊆U)
    (ω : UnitAddCircle) (N : ℕ) (R : ℝ) : IsClosed (D.bad K ω N R) := by
  unfold bad
  apply isClosed_iUnion_of_finite
  intro k
  split
  · exact isClosed_empty
  · exact anchorCut_closed D hK hKU _ _ _ _

theorem bad_volume_le (D : MovingArcs U W η speed) (hη : 0 < η)
    {K : Set ℝ} (hKU : K⊆U) (hK : Convex ℝ K)
    (ω : UnitAddCircle) (N : ℕ) (R : ℝ) :
    volume (D.bad K ω N R) ≤ ENNReal.ofReal (128*(N:ℝ)*R/η) := by
  let f (k : ReturnIndex N) : Set ℝ := if k.2.1=k.2.2 then ∅
    else D.anchorCut K (((k.1.1:ℤ)+1) • ω) R k.2.1 k.2.2
  have hf (k : ReturnIndex N) : volume (f k) ≤ ENNReal.ofReal (8*R/η) := by
    unfold f
    split
    · simp
    · exact anchorCut_volume_le D hη hKU hK _ R (by assumption)
  calc
    _ ≤ ∑ k, volume (f k) := measure_iUnion_fintype_le volume _
    _ ≤ ∑ _ : ReturnIndex N, ENNReal.ofReal (8*R/η) := Finset.sum_le_sum (fun k _ => hf k)
    _ = _ := by
      have hn : Fintype.card (ReturnIndex N)=N*16 := by
        simp [ReturnIndex,InitialArcLabel,Fintype.card_prod,Fintype.card_bool]
      rw [Finset.sum_const,Finset.card_univ,hn,nsmul_eq_mul]
      have hc : ((N*16:ℕ):ℝ≥0∞)=ENNReal.ofReal ((N:ℝ)*16) := by
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using (ENNReal.ofReal_natCast (N*16)).symm
      rw [hc,← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

theorem self_separation_of_not_bad (D : MovingArcs U W η speed) {K : Set ℝ} (hKU : K⊆U)
    {ω : UnitAddCircle} {σ ε τ : ℝ} (hσ : 0 < σ) (hω : ω∈BaseDiophantine.good σ)
    {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) (hgap : ε+W ≤ σ/(N:ℝ)^2)
    (hτ : τ∈K) (hnBad : τ∉D.bad K ω N (ε+2*W))
    {x y : UnitAddCircle} (hx : x∈D.region τ) (hy : y∈D.region τ) :
    ε < dist y (x+(n:ℤ) • ω) := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  by_contra! hnear
  by_cases he : i=j
  · subst j
    have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
    have hcmp : (n:ℝ)^2 ≤ (N:ℝ)^2 := by gcongr
    have hσn : ε+W ≤ σ/((n:ℤ):ℝ)^2 := by
      simpa only [Int.cast_natCast] using
        hgap.trans (div_le_div_of_nonneg_left hσ.le (sq_pos_of_pos hn₀) hcmp)
    have hdist : ‖(n:ℤ) • ω‖ ≤ ε+W := calc
      _ = dist (x+(n:ℤ) • ω) x := by rw [dist_eq_norm,add_sub_cancel_left]
      _ ≤ dist (x+(n:ℤ) • ω) y+dist y x := dist_triangle _ _ _
      _ ≤ _ := add_le_add (by rwa [dist_comm]) (D.width τ (hKU hτ) i _ hj _ hi)
    exact (hω (n:ℤ) (by exact_mod_cast hn.ne')).not_ge (hdist.trans hσn)
  · let v := (n:ℤ) • ω
    have hX := anchor_dist_le D (hKU hτ) i hi
    have hY := anchor_dist_le D (hKU hτ) j hj
    have hx' : dist (x+v) (D.anchor i τ+v) ≤ W := by rwa [dist_add_right,dist_comm]
    have h := (dist_triangle (D.anchor j τ) y (D.anchor i τ+v)).trans
      (add_le_add hY ((dist_triangle y (x+v) (D.anchor i τ+v)).trans (add_le_add hnear hx')))
    let k : Fin N := ⟨n-1,by omega⟩
    have hk : ((k.1:ℤ)+1)=(n:ℤ) := by dsimp [k]; omega
    apply hnBad
    refine mem_iUnion.mpr ⟨(k,i,j),?_⟩
    rw [if_neg he,hk]
    exact ⟨hτ,by change dist (D.anchor j τ) (D.anchor i τ+v) ≤ ε+2*W; linarith only [h]⟩

/-- Padding the forbidden strips produces an actual surviving cell,
not just a set of positive measure with an unspecified interval size. -/
theorem surviving_cell (D : MovingArcs U W η speed) (hη : 0 < η) (hspd : 0 ≤ speed)
    {l r ρ σ ε : ℝ} (hKU : Icc l r⊆U) (hρ : 0 < ρ)
    {ω : UnitAddCircle} (hσ : 0 < σ) (hω : ω∈BaseDiophantine.good σ)
    (N : ℕ) (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hgap : ε+W ≤ σ/(N:ℝ)^2)
    (hbudget : 128*(N:ℝ)*(ε+2*W+4*speed*ρ)/η < r-l-4*ρ) :
    ∃ t, Ioo (t-2*ρ) (t+2*ρ)⊆Ioo l r ∧
      ∀ τ∈Ioo (t-2*ρ) (t+2*ρ), ∀ n : ℕ, 0 < n → n ≤ N →
        ∀ x∈D.region τ, ∀ y∈D.region τ, ε < dist y (x+(n:ℤ) • ω) := by
  let K := Icc l r
  let J := Ioo (l+2*ρ) (r-2*ρ)
  let R := ε+2*W
  let Large := D.bad K ω N (R+4*speed*ρ)
  have hpos : 0 < r-l-4*ρ :=
    (show 0 ≤ 128*(N:ℝ)*(ε+2*W+4*speed*ρ)/η by positivity).trans_lt hbudget
  have hBad : volume Large < ENNReal.ofReal (r-l-4*ρ) :=
    (bad_volume_le D hη hKU (convex_Icc l r) ω N _).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr hbudget)
  have hJ : volume J=ENNReal.ofReal (r-l-4*ρ) := by
    change volume (Ioo (l+2*ρ) (r-2*ρ))= _
    rw [Real.volume_Ioo]
    congr 1
    ring
  have hex : (J\Large).Nonempty := by
    by_contra h
    have hsub : J⊆Large := fun t ht => by_contra fun hn => h ⟨t,ht,hn⟩
    exact hBad.not_ge (hJ ▸ measure_mono hsub)
  obtain ⟨t,ht,ht'⟩ := hex
  have htK : t∈K := ⟨by linarith only [ht.1,hρ],by linarith only [ht.2,hρ]⟩
  have hI : Ioo (t-2*ρ) (t+2*ρ)⊆Ioo l r := fun _ h =>
    ⟨by linarith only [ht.1,h.1],by linarith only [ht.2,h.2]⟩
  refine ⟨t,hI,?_⟩
  intro u hu n hn hnN x hx y hy
  have huK : u∈K := Ioo_subset_Icc_self (hI hu)
  apply self_separation_of_not_bad D hKU hσ hω hn hnN hgap huK _ hx hy
  intro hbad
  apply ht'
  obtain ⟨k,hk⟩ := mem_iUnion.mp hbad
  have hk' : k.2.1≠k.2.2 := by
    intro h
    simp [h] at hk
  rw [if_neg hk'] at hk
  refine mem_iUnion.mpr ⟨k,?_⟩
  rw [if_neg hk']
  let v := (((k.1.1:ℤ)+1) • ω)
  let X (s : ℝ) := D.anchor k.2.1 s+v
  let Y (s : ℝ) := D.anchor k.2.2 s
  have ha : |u-t| ≤ 2*ρ := abs_le.mpr ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  have hmv (i : InitialArcLabel) : dist (D.anchor i u) (D.anchor i t) ≤ speed*(2*ρ) :=
    (anchor_moves_le D hKU (convex_Icc l r) i huK htK).trans
      (mul_le_mul_of_nonneg_left ha hspd)
  have hX : dist (X u) (X t) ≤ speed*(2*ρ) := by
    change dist (D.anchor k.2.1 u+v) (D.anchor k.2.1 t+v) ≤ _
    rw [dist_add_right]
    exact hmv _
  have hY : dist (Y t) (Y u) ≤ speed*(2*ρ) := by
    rw [dist_comm]
    exact hmv _
  have hclose : dist (Y u) (X u) ≤ R := hk.2
  have htri := (dist_triangle (Y t) (Y u) (X t)).trans
    (add_le_add hY ((dist_triangle (Y u) (X u) (X t)).trans (add_le_add hclose hX)))
  exact ⟨htK,by change dist (Y t) (X t) ≤ R+4*speed*ρ; linarith only [htri]⟩

#print axioms anchorCut_volume_le
#print axioms bad_volume_le
#print axioms self_separation_of_not_bad
#print axioms surviving_cell

end MovingArcs

end
end AutonomousStrange.BaseProjective
