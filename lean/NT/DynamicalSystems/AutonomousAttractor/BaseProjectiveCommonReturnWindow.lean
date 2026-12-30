import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveMovingArcShiftCount

namespace AutonomousStrange.BaseProjective

open Set
open scoped BigOperators
noncomputable section

/-- Candidate centers within h shifts of a forbidden shift. -/
def badReturnCenters (bad : Finset ℤ) (h : ℕ) : Finset ℤ :=
  bad.biUnion (fun k => Finset.Icc (k-(h:ℤ)) (k+(h:ℤ)))

theorem badReturnCenters_card (bad : Finset ℤ) (h : ℕ) :
    (badReturnCenters bad h).card ≤ bad.card*(2*h+1) := by
  let f (k : ℤ) := Finset.Icc (k-(h:ℤ)) (k+(h:ℤ))
  have hf (k : ℤ) : (f k).card=2*h+1 := by
    unfold f
    rw [Int.card_Icc]
    omega
  calc
    _ ≤ ∑ k ∈ bad, (f k).card := Finset.card_biUnion_le
    _ = _ := by simp [hf,nsmul_eq_mul]

/-- For any finite family of earlier levels, one candidate center
avoids every forbidden shift window if the sum of their cardinal
budgets is smaller than the candidate block. -/
theorem exists_common_clean_return_window {ι : Type*} [Fintype ι]
    (J : ι→InitialArcLabel→Set UnitAddCircle) (ω : UnitAddCircle)
    (R W δ : ι→ℝ) (L h : ι→ℕ) (P : ℤ) (T : ℕ)
    (hW : ∀ a i, ∀ x∈J a i, ∀ y∈J a i, dist x y ≤ W a)
    (hgap : ∀ a, 2*R a+W a ≤ δ a)
    (hret : ∀ a, ∀ n : ℕ, 0 < n → n ≤ L a →
      ∀ x∈(⋃ i,J a i), ∀ y∈(⋃ i,J a i), δ a < dist y (x+(n:ℤ) • ω))
    (hcount : (∑ a, 4*((T+2*h a)/(L a+1)+1)*(2*h a+1)) < T+1) :
    ∃ m∈Icc P (P+(T:ℤ)), ∀ a, ∀ k∈Icc (m-(h a:ℤ)) (m+(h a:ℤ)),
      ∀ x∈(⋃ i,J a i), ∀ y∈(⋃ i,J a i), R a < dist y (x+k • ω) := by
  classical
  let cand := Finset.Icc P (P+(T:ℤ))
  let near (a : ι) := arcBadShiftBlock (J a) ω (R a) (P-(h a:ℤ)) (P+(T:ℤ)+(h a:ℤ))
  let forbid (a : ι) := badReturnCenters (near a) (h a)
  let cover := Finset.univ.biUnion forbid
  have hnear (a : ι) : (near a).card ≤ 4*((T+2*h a)/(L a+1)+1) := by
    have hn := arcBadShiftBlock_card (J a) ω (R a) (W a) (δ a) (L a)
      (hW a) (hgap a) (hret a) (P-(h a:ℤ)) (P+(T:ℤ)+(h a:ℤ))
    change (near a).card ≤ _ at hn
    rw [show ((P+(T:ℤ)+(h a:ℤ))-(P-(h a:ℤ))).toNat=T+2*h a by omega] at hn
    exact hn
  have hforbid (a : ι) : (forbid a).card ≤ 4*((T+2*h a)/(L a+1)+1)*(2*h a+1) :=
    (badReturnCenters_card (near a) (h a)).trans (Nat.mul_le_mul_right _ (hnear a))
  have hcover : cover.card < T+1 :=
    ((Finset.card_biUnion_le (s := Finset.univ) (t := forbid)).trans
      (Finset.sum_le_sum (fun a _ => hforbid a))).trans_lt hcount
  have hCand : cand.card=T+1 := by unfold cand; rw [Int.card_Icc]; omega
  have hex : ∃ m∈cand, m∉cover := by
    by_contra! hf
    have he := Finset.card_le_card (show cand⊆cover from fun m hm => hf m hm)
    omega
  obtain ⟨m,hm,hm'⟩ := hex
  have hmc := Finset.mem_Icc.mp hm
  refine ⟨m,hmc,?_⟩
  intro a k hk x hx y hy
  by_contra! hbad
  have hkn : k∈near a := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by linarith only [hmc.1,hk.1],by linarith only [hmc.2,hk.2]⟩,
      x,hx,y,hy,hbad⟩
  have hmf : m∈forbid a := Finset.mem_biUnion.mpr
    ⟨k,hkn,Finset.mem_Icc.mpr ⟨by linarith only [hk.2],by linarith only [hk.1]⟩⟩
  exact hm' (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hmf⟩)

/-- Moving a twist compares each current point to an interior point of
the old arc, losing only one full component width plus a freely chosen
distance from the old left endpoint. -/
theorem MovingArcs.exists_comparison_point {U : Set ℝ} {W η speed : ℝ}
    (D : MovingArcs U W η speed) {K : Set ℝ} (hKU : K⊆U) (hk : Convex ℝ K)
    {u t ε : ℝ} (hu : u∈K) (ht : t∈K) (hε : 0 < ε)
    {x : UnitAddCircle} (hx : x∈D.region u) :
    ∃ y∈D.region t, dist x y ≤ W+speed*|u-t|+ε := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨hlr,he⟩ := D.endpoints t (hKU ht) i
  let l := D.left i t
  let r := D.right i t
  let e := min ε ((r-l)/2)
  have he₀ : 0 < e := lt_min hε (by change 0 < (r-l)/2; linarith only [hlr])
  have he₁ : e ≤ ε := min_le_left _ _
  have he₂ : e ≤ (r-l)/2 := min_le_right _ _
  let s := l+e
  let y : UnitAddCircle := s
  have hs : s∈Ioo (D.left i t) (D.right i t) :=
    ⟨by change l < s; unfold s; linarith only [he₀],
      by change s < r; unfold s; linarith only [he₂,hlr]⟩
  have hy : y∈D.piece t i := he.symm ▸ ⟨s,hs,rfl⟩
  have hxA : dist x (D.anchor i u) ≤ W := by
    rw [dist_comm]
    exact D.anchor_dist_le (hKU hu) i hi
  have hA := D.anchor_moves_le hKU hk i hu ht
  have hAy : dist (D.anchor i t) y ≤ ε := by
    change dist (l:UnitAddCircle) (s:UnitAddCircle) ≤ ε
    have hh := circle_dist_le_lift_dist l s
    rw [show l-s= -e by unfold s; ring,abs_neg,abs_of_pos he₀] at hh
    exact hh.trans he₁
  have h := (dist_triangle x (D.anchor i u) y).trans
    (add_le_add hxA ((dist_triangle (D.anchor i u) (D.anchor i t) y).trans
      (add_le_add hA hAy)))
  refine ⟨y,mem_iUnion.mpr ⟨i,hy⟩,h.trans_eq ?_⟩
  ring

/-- Either mixed seed shift can be compared with one shift from a
clean integer window of radius h around the new time. -/
def mixedSeedGap (A B : Set UnitAddCircle) (ω : UnitAddCircle) (h : ℕ) (m : ℤ) (ε : ℝ) : Prop :=
  ∀ k∈Icc (1-(h:ℤ)) ((h:ℤ)+1), ∀ x∈A, ∀ y∈B,
    ε < dist (y+k • ω) (x+(m+1) • ω) ∧
    ε < dist (y+k • ω) (x+(1-m) • ω)

theorem mixedSeedGap_of_clean_window {A B : Set UnitAddCircle} (hAB : A⊆B)
    (ω : UnitAddCircle) (h : ℕ) (m : ℤ) (ε : ℝ)
    (hclean : ∀ k∈Icc (m-(h:ℤ)) (m+(h:ℤ)), ∀ x∈B, ∀ y∈B,
      ε < dist y (x+k • ω)) :
    mixedSeedGap A B ω h m ε := by
  intro k hk x hx y hy
  have hkPlus : m+1-k∈Icc (m-(h:ℤ)) (m+(h:ℤ)) :=
    ⟨by linarith only [hk.2],by linarith only [hk.1]⟩
  have hkMinus : m+k-1∈Icc (m-(h:ℤ)) (m+(h:ℤ)) :=
    ⟨by linarith only [hk.1],by linarith only [hk.2]⟩
  have hPlus := hclean (m+1-k) hkPlus x (hAB hx) y hy
  have hMinus := hclean (m+k-1) hkMinus y hy x (hAB hx)
  have hePlus : (x+(m+1-k) • ω)+k • ω=x+(m+1) • ω := by
    rw [add_assoc,← add_zsmul,sub_add_cancel]
  have heMinus : (y+(m+k-1) • ω)+(1-m) • ω=y+k • ω := by
    rw [add_assoc,← add_zsmul,show m+k-1+(1-m)=k by abel]
  exact ⟨by rwa [← hePlus,dist_add_right],by rwa [← heMinus,dist_add_right,dist_comm]⟩

#print axioms badReturnCenters_card
#print axioms exists_common_clean_return_window
#print axioms MovingArcs.exists_comparison_point
#print axioms mixedSeedGap_of_clean_window

end
end AutonomousStrange.BaseProjective
