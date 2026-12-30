import NT.NetworkScience.CascadeWindows.SampleRoots

open Set

namespace Watts

/-- The k-th connected component of the complement of an ordered finite
positive root array, restricted to the positive axis. -/
def cell {m : ℕ} (x : Fin m → ℝ) (k : Fin (m+1)) : Set ℝ :=
  {z | 0 < z ∧ (∀ i : Fin m, i.val < k.val → x i < z) ∧
    (∀ i : Fin m, k.val ≤ i.val → z < x i)}

theorem cell_connected {m : ℕ} (x : Fin m → ℝ) (k : Fin (m+1)) :
    (cell x k).OrdConnected := by
  constructor
  intro a ha b hb t ht
  exact ⟨ha.1.trans_le ht.1,fun i hi => (ha.2.1 i hi).trans_le ht.1,
    fun i hi => ht.2.trans_lt (hb.2.2 i hi)⟩

theorem cell_no_root {m : ℕ} {x : Fin m → ℝ} {k : Fin (m+1)} {z : ℝ}
    (h : z ∈ cell x k) (i : Fin m) : z ≠ x i := by
  rcases lt_or_ge i.val k.val with hi | hi
  · exact ne_of_gt (h.2.1 i hi)
  · exact ne_of_lt (h.2.2 i hi)

theorem cell_exists {m : ℕ} {x : Fin m → ℝ} (hx : StrictMono x) {z : ℝ}
    (hz : 0 < z) (hn : ∀ i, z ≠ x i) : ∃ k, z ∈ cell x k := by
  classical
  by_cases he : ∃ j : ℕ, ∃ hj : j < m, z < x ⟨j,hj⟩
  · obtain ⟨hp,hr⟩ := Nat.find_spec he
    let p : Fin m := ⟨Nat.find he,hp⟩
    refine ⟨p.castSucc,hz,?_,?_⟩
    · intro i hi
      apply lt_of_le_of_ne _ (Ne.symm (hn i))
      apply le_of_not_gt
      intro ht
      exact (not_le_of_gt hi) (Nat.find_min' he ⟨i.isLt,ht⟩)
    · intro i hi
      exact hr.trans_le (hx.monotone hi)
  · refine ⟨Fin.last m,hz,?_,?_⟩
    · intro i _
      exact lt_of_le_of_ne (le_of_not_gt (fun h => he ⟨i.val,i.isLt,h⟩)) (Ne.symm (hn i))
    · intro i hi
      exact (not_le_of_gt i.isLt hi).elim

theorem SampleRoots.anchor_cell {L : Law} {m : ℕ} {S : Samples L m}
    (X : SampleRoots S) (k : Fin (m+1)) : S.values k ∈ cell X.points k := by
  refine ⟨S.positive k,?_,?_⟩
  · intro i hi
    have h : i.succ ≤ k := Nat.succ_le_of_lt hi
    exact (X.between i).2.trans_le (S.increasing.monotone h)
  · intro i hi
    have h : k ≤ i.castSucc := hi
    exact (S.increasing.monotone h).trans_lt (X.between i).1

theorem SampleRoots.cell_sign {L : Law} {m : ℕ} {S : Samples L m}
    (X : SampleRoots S) (hall : ∀ t, 0 < t → (response L t=1 ↔ ∃ i, t=X.points i))
    {k : Fin (m+1)} {z : ℝ} (hz : z ∈ cell X.points k) :
    1 < response L z ↔ ¬ Even k.val := by
  have hno : ∀ y ∈ cell X.points k, response L y ≠ 1 := by
    intro y hy h
    obtain ⟨i,hi⟩ := (hall y hy.1).mp h
    exact cell_no_root hy i hi
  have h := above_one_iff (response_continuous L) (cell_connected _ _) hno hz (X.anchor_cell k)
  rw [h]
  have hs := S.sign k
  by_cases he : Even k.val
  · have hlt : response L (S.values k) < 1 := by simpa only [SignAt,if_pos he] using hs
    simp [he,not_lt_of_gt hlt]
  · have hgt : 1 < response L (S.values k) := by simpa only [SignAt,if_neg he] using hs
    simp [he,hgt]

def leftEnd {r : ℕ} (j : Fin r) : Fin (2*r) := ⟨2*j.val, by have := j.isLt; omega⟩
def rightEnd {r : ℕ} (j : Fin r) : Fin (2*r) := ⟨2*j.val+1, by have := j.isLt; omega⟩

theorem ordered_window_endpoints {r : ℕ} {x : Fin (2*r) → ℝ} (h : StrictMono x) :
    (∀ i : Fin r, x (leftEnd i) < x (rightEnd i)) ∧
    ∀ i j : Fin r, i < j → x (rightEnd i) < x (leftEnd j) := by
  constructor
  · intro i
    apply h
    change 2*i.val < 2*i.val+1
    omega
  · intro i j hij
    apply h
    change 2*i.val+1 < 2*j.val
    change i.val < j.val at hij
    omega

theorem SampleRoots.exact_windows {L : Law} {r : ℕ} {S : Samples L (2*r)}
    (X : SampleRoots S) (hall : ∀ t, 0 < t → (response L t=1 ↔ ∃ i, t=X.points i)) :
    ∀ z, 0 < z → (1 < response L z ↔ ∃ j : Fin r,
      z ∈ Set.Ioo (X.points (leftEnd j)) (X.points (rightEnd j))) := by
  intro z hz
  constructor
  · intro h
    have hn (i : Fin (2*r)) : z ≠ X.points i := fun hi =>
      h.ne' ((hall z hz).mpr ⟨i,hi⟩)
    obtain ⟨k,hk⟩ := cell_exists X.increasing hz hn
    have ho : Odd k.val := Nat.not_even_iff_odd.mp ((X.cell_sign hall hk).mp h)
    obtain ⟨j,hj⟩ := ho
    have hk' := k.isLt
    have hjr : j < r := by omega
    refine ⟨⟨j,hjr⟩,?_,?_⟩
    · exact hk.2.1 _ (by change 2*j < k.val; omega)
    · exact hk.2.2 _ (by change k.val ≤ 2*j+1; omega)
  · rintro ⟨j,hj⟩
    let k : Fin (2*r+1) := ⟨2*j.val+1,by have := j.isLt; omega⟩
    have hk : z ∈ cell X.points k := by
      refine ⟨hz,?_,?_⟩
      · intro i hi
        have he : i ≤ leftEnd j := by change i.val ≤ 2*j.val; change i.val < 2*j.val+1 at hi; omega
        exact (X.increasing.monotone he).trans_lt hj.1
      · intro i hi
        have he : rightEnd j ≤ i := hi
        exact hj.2.trans_le (X.increasing.monotone he)
    have ho : Odd k.val := ⟨j.val,rfl⟩
    exact (X.cell_sign hall hk).mpr (Nat.not_even_iff_odd.mpr ho)

/-- All positive roots, their simplicity in Eq. (5), and the exact r open
supercritical intervals for the same fixed smooth law. -/
def HasExactlyWindows (L : Law) (r : ℕ) : Prop :=
  ∃ x : Fin (2*r) → ℝ, StrictMono x ∧ (∀ i, 0 < x i) ∧
    (∀ z, 0 < z → (eq5LHS L z=z ↔ ∃ i, z=x i)) ∧
    (∀ i, deriv (fun z => eq5LHS L z-z) (x i) ≠ 0) ∧
    ∀ z, 0 < z → (1 < response L z ↔ ∃ j : Fin r,
      z ∈ Set.Ioo (x (leftEnd j)) (x (rightEnd j)))

theorem arbitrary_windows (r : ℕ) (hr : 0 < r) :
    ∃ L : Law, (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < L.density t) ∧ HasExactlyWindows L r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨B,⟨S⟩⟩ := banded_samples k
  obtain ⟨β,hβ₀,hβ₁,hw,⟨T⟩,hp⟩ := add_small_background B S
  let L := withBackground B β hβ₀.le hβ₁.le
  obtain ⟨X⟩ := T.haveRoots
  have hcover := background_cover B β hβ₀.le hβ₁.le hw
  have hlen : 2*(B.weights.map Prod.fst).length ≤ 2*(k+1) := by simp [B.size]
  have hall := X.all_roots hcover hlen
  refine ⟨L,hp,X.points,X.increasing,X.positive,
    fun z hz => (eq5_transition_iff L hz).trans (hall z hz),?_,X.exact_windows hall⟩
  intro i
  exact eq5_residual_simple L (X.positive i)
    ((eq5_transition_iff L (X.positive i)).mpr (X.root i)) (X.simple (m := 2*k+1) hcover hlen i)

#print axioms arbitrary_windows

end Watts
