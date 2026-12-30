import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveConcreteTwoScale
import Mathlib.Data.Int.Interval

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

def initialBadShiftBlock (b τ : ℝ) (ω : UnitAddCircle) (p q : ℤ) : Finset ℤ := by
  classical
  exact (Finset.Icc p q).filter (fun k =>
    ∃ x∈firstCritical b τ, ∃ y∈firstCritical b τ, dist y (x+k • ω) ≤ 13/b)

/-- For a block of shifts whose differences are covered by the initial
separation, at most four shifts can bring the initial critical set
within 13/b of itself. Assign each bad shift its target arc: two in
the same target arc would give a prohibited short return. -/
theorem initialBadShift_card (b τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    (ω : UnitAddCircle) {L : ℕ}
    (hret : ∀ n : ℕ, 0 < n → n ≤ L →
      ∀ x∈firstCritical b τ, ∀ y∈firstCritical b τ, 30/b < dist y (x+(n:ℤ) • ω))
    (p q : ℤ) (hlen : q-p ≤ (L:ℤ)) :
    (initialBadShiftBlock b τ ω p q).card ≤ 4 := by
  classical
  let I := firstCritical b τ
  let A (i : InitialArcLabel) := initialArc (initialBandRadius b) τ i
  let bad (k : ℤ) := ∃ x∈I, ∃ y∈I, dist y (x+k • ω) ≤ 13/b
  let Bad := (Finset.Icc p q).filter bad
  have bpos : 0 < b := by linarith
  have hw (k : ℤ) (hk : k∈Bad) : ∃ i : InitialArcLabel,
      ∃ x∈I, ∃ y∈A i, dist y (x+k • ω) ≤ 13/b := by
    obtain ⟨x,hx,y,hy,hd⟩ := (Finset.mem_filter.mp hk).2
    rw [show I=firstCritical b τ from rfl,firstCritical_four_arcs b τ hb hτ] at hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact ⟨i,x,hx,y,hi,hd⟩
  let tag (k : ℤ) : InitialArcLabel := if hk : k∈Bad then (hw k hk).choose else (false,false)
  have htag (k : ℤ) (hk : k∈Bad) :
      ∃ x∈I, ∃ y∈A (tag k), dist y (x+k • ω) ≤ 13/b := by
    simpa only [tag,dif_pos hk] using (hw k hk).choose_spec
  have hSep (u v : ℤ) (hu : u∈Bad) (hv : v∈Bad) (huv : u < v) (he : tag u=tag v) : False := by
    obtain ⟨x,hx,y,hy,hxy⟩ := htag u hu
    obtain ⟨x',hx',y',hy',hxy'⟩ := htag v hv
    have hys : dist y y' ≤ 3/b := initialArc_dist_le b τ hb hτ (tag u) hy (by rwa [he])
    have huB := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
    have hvB := Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1
    let d := (v-u).toNat
    have hd : (d:ℤ)=v-u := Int.toNat_of_nonneg (by omega)
    have hd₀ : 0 < d := by omega
    have hdL : d ≤ L := by omega
    have hshift : (x'+(d:ℤ) • ω)+u • ω=x'+v • ω := by
      rw [add_assoc,← add_zsmul,hd,sub_add_cancel]
    have hdist : dist x (x'+(d:ℤ) • ω) = dist (x+u • ω) (x'+v • ω) := by
      rw [← hshift,dist_add_right]
    have hxy₀ : dist (x+u • ω) y ≤ 13/b := by rwa [dist_comm]
    have htri := dist_triangle (x+u • ω) y (x'+v • ω)
    have htri' := dist_triangle y y' (x'+v • ω)
    have hcontra := hret d hd₀ hdL x' hx' x hx
    rw [hdist] at hcontra
    have hsum : 13/b+3/b+13/b < 30/b := by
      rw [← add_div,← add_div]
      exact div_lt_div_of_pos_right (by norm_num) bpos
    linarith only [hcontra,htri,htri',hxy₀,hxy',hys,hsum]
  have hInj : (Bad : Set ℤ).InjOn tag := by
    intro u hu v hv he
    rcases lt_trichotomy u v with h | h | h
    · exact (hSep u v hu hv h he).elim
    · exact h
    · exact (hSep v u hv hu h he.symm).elim
  have hc := Finset.card_le_card_of_injOn tag
    (t := (Finset.univ : Finset InitialArcLabel)) (fun _ _ => Finset.mem_univ _) hInj
  change Bad.card ≤ 4
  simpa only [Finset.card_univ,InitialArcLabel,Fintype.card_prod,Fintype.card_bool] using hc

/-- Every block of 8M+5 candidate centers contains a time all of
whose 2M+1 neighboring shifts avoid the initial critical region.
The hypothesis only asks for the first 10M+4 separations at level zero. -/
theorem initialScale_exists_clean_return_window (b τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) (ω : UnitAddCircle) (M : ℕ)
    (hret : ∀ n : ℕ, 0 < n → n ≤ 10*M+4 →
      ∀ x∈firstCritical b τ, ∀ y∈firstCritical b τ, 30/b < dist y (x+(n:ℤ) • ω))
    (P : ℤ) :
    ∃ m∈Icc P (P+(8*(M:ℤ)+4)), ∀ k∈Icc (m-(M:ℤ)) (m+(M:ℤ)),
      ∀ x∈firstCritical b τ, ∀ y∈firstCritical b τ,
        13/b < dist y (x+k • ω) := by
  classical
  let I := firstCritical b τ
  let H : ℤ := 8*(M:ℤ)+4
  let D := Finset.Icc P (P+H)
  let bad (k : ℤ) := ∃ x∈I, ∃ y∈I, dist y (x+k • ω) ≤ 13/b
  let Bad := (Finset.Icc (P-(M:ℤ)) (P+H+(M:ℤ))).filter bad
  let Near (k : ℤ) := Finset.Icc (k-(M:ℤ)) (k+(M:ℤ))
  let Cover := Bad.biUnion Near
  have hlen : (P+H+(M:ℤ))-(P-(M:ℤ)) ≤ ((10*M+4:ℕ):ℤ) := by dsimp [H]; omega
  have hc : Bad.card ≤ 4 := initialBadShift_card b τ hb hτ ω hret _ _ hlen
  have hNear (k : ℤ) : (Near k).card=2*M+1 := by
    unfold Near
    rw [Int.card_Icc]
    omega
  have hcov : Cover.card ≤ 4*(2*M+1) := by
    calc
      _ ≤ ∑ k ∈ Bad, (Near k).card := Finset.card_biUnion_le
      _ = Bad.card*(2*M+1) := by
        simp [hNear,nsmul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  have hd : D.card=8*M+5 := by
    unfold D H
    rw [Int.card_Icc]
    omega
  have hnot : ¬ D⊆Cover := by
    intro h
    have hh := (Finset.card_le_card h).trans hcov
    omega
  have hex : ∃ m∈D, m∉Cover := by
    by_contra! h
    exact hnot (fun m hm => h m hm)
  obtain ⟨m,hm,hm'⟩ := hex
  have hmb := Finset.mem_Icc.mp hm
  refine ⟨m,hmb,?_⟩
  intro k hk x hx y hy
  by_contra! hclose
  have hk' : k∈Bad :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith only [hmb.1,hk.1],
      by linarith only [hmb.2,hk.2]⟩,x,hx,y,hy,hclose⟩
  apply hm'
  exact Finset.mem_biUnion.mpr ⟨k,hk',Finset.mem_Icc.mpr
    ⟨by linarith only [hk.2],by linarith only [hk.1]⟩⟩

/-- Shift either end of the new strip to a common base phase and
reduce the mixed distance to the clean window at the initial level. -/
theorem firstHigher_seedDistances_of_clean_window (b α τ : ℝ) (hb : 24 ≤ b)
    (M : ℕ) (m : ℤ) (ε : ℝ)
    (hs : ∀ k∈Icc (m-(M:ℤ)) (m+(M:ℤ)),
      ∀ x∈firstCritical b τ, ∀ y∈firstCritical b τ,
        ε < dist y (x+k • (α:UnitAddCircle))) :
    ∀ k∈Icc (1-(M:ℤ)) ((M:ℤ)+1),
      let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
      let ω := (α:UnitAddCircle)
      ∀ x∈firstHigherCritical b p M, ∀ y∈firstCritical b τ,
        ε < dist (y+k • ω) (x+(m+1) • ω) ∧
        ε < dist (y+k • ω) (x+(1-m) • ω) := by
  intro k hk p ω x hx y hy
  have hxi : x∈firstCritical b τ := firstHigherCritical_subset_initial b p M hx
  have hkPlus : m+1-k∈Icc (m-(M:ℤ)) (m+(M:ℤ)) :=
    ⟨by linarith only [hk.2],by linarith only [hk.1]⟩
  have hkMinus : m+k-1∈Icc (m-(M:ℤ)) (m+(M:ℤ)) :=
    ⟨by linarith only [hk.1],by linarith only [hk.2]⟩
  have hPlus := hs (m+1-k) hkPlus x hxi y hy
  have hMinus := hs (m+k-1) hkMinus y hy x hxi
  change ε < dist y (x+(m+1-k) • ω) at hPlus
  change ε < dist x (y+(m+k-1) • ω) at hMinus
  have hePlus : (x+(m+1-k) • ω)+k • ω=x+(m+1) • ω := by
    rw [add_assoc,← add_zsmul,sub_add_cancel]
  have heMinus : (y+(m+k-1) • ω)+(1-m) • ω=y+k • ω := by
    rw [add_assoc,← add_zsmul,show m+k-1+(1-m)=k by abel]
  constructor
  · rwa [← hePlus,dist_add_right]
  · rwa [← heMinus,dist_add_right,dist_comm]

/-- The clean window gives the two mixed shifts of the first higher
seeds, against every shift of the initial region entering the previous
forbidden-set union. The distance bound applies to actual points. -/
theorem firstHigher_seeds_avoid_old_translates (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) (M : ℕ)
    (hret : ∀ n : ℕ, 0 < n → n ≤ 10*M+4 →
      ∀ x∈firstCritical b τ, ∀ y∈firstCritical b τ,
        30/b < dist y (x+(n:ℤ) • (α:UnitAddCircle)))
    (P : ℤ) :
    ∃ m∈Icc P (P+(8*(M:ℤ)+4)),
      ∀ k∈Icc (1-(M:ℤ)) ((M:ℤ)+1),
        let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
        let ω := (α:UnitAddCircle)
        ∀ x∈firstHigherCritical b p M, ∀ y∈firstCritical b τ,
          13/b < dist (y+k • ω) (x+(m+1) • ω) ∧
          13/b < dist (y+k • ω) (x+(1-m) • ω) := by
  obtain ⟨m,hm,hs⟩ := initialScale_exists_clean_return_window b τ hb hτ
    (α:UnitAddCircle) M hret P
  refine ⟨m,hm,?_⟩
  exact firstHigher_seedDistances_of_clean_window b α τ hb M m (13/b) hs

#print axioms initialBadShift_card
#print axioms initialScale_exists_clean_return_window
#print axioms firstHigher_seedDistances_of_clean_window
#print axioms firstHigher_seeds_avoid_old_translates

end
end AutonomousStrange.BaseProjective
