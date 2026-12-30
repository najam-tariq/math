import Witness.StrictTripleSlope
import Witness.StrictPairOrbit

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

def PairBounds (g : ℝ→ℝ) (c : ℝ) : Prop :=
  ∀ k : ℕ, 0<k → ∀ x∈Icc (0:ℝ) 1, minimalPeriod g x=k*2 →
    PairedSides g c x k → deriv (g^[k*2]) x<1 ∧
      ∀ z∈uIoo x ((g^[k]) x), minimalPeriod g z=k → 1 < |deriv (g^[k]) z|

theorem PairBounds.excludes {g : ℝ→ℝ} {c : ℝ} (h : PairBounds g c) : NoFullContact g c :=
  fun k hk x hx hper hs => (h k hk x hx hper hs).1

theorem StrictSlope.expand_middle {g : ℝ→ℝ} {r x z : ℝ} {k : ℕ}
    (H : StrictSlope g r) (hk : 0<k)
    (hper : minimalPeriod g x=k*2) (hs : PairedSides g 0 x k)
    (hreg : ∀ j : ℕ, |(g^[j]) x|≤r)
    (hz : z∈uIoo x ((g^[k]) x)) (hfix : IsPeriodicPt g k z)
    (hd : ∀ j : ℕ, DifferentiableAt ℝ g ((g^[j]) z)) :
    1 < |deriv (g^[k]) z| := by
  let y := (g^[k]) x
  have hf : (g^[k]) y=x := by
    have hh := isPeriodicPt_minimalPeriod g x
    rw [hper] at hh
    change (g^[k*2]) x=x at hh
    rw [iterate_mul,iterate_succ_apply',iterate_one] at hh
    exact hh
  let S := fun j => spacing ((g^[j]) x) ((g^[j]) z) ((g^[j]) y)
  let D := fun j => deriv (g^[j]) z
  have hD (j : ℕ) (hj : j≤k) :
      (g^[j]) z∈uIoo ((g^[j]) x) ((g^[j]) y) ∧ DifferentiableAt ℝ (g^[j]) z ∧
      S 0≤|D j| * S j ∧ (0<j → S 0 < |D j| * S j) := by
    induction j with
    | zero => exact ⟨hz,differentiableAt_id,by simp [D],by simp⟩
    | succ j ih =>
      obtain ⟨hI,hJ,hbound,_⟩ := ih (by omega)
      have hy : |(g^[j]) y|≤r := by simpa only [iterate_add_apply,y] using hreg (j+k)
      have hside := hs j hj
      rw [iterate_add_apply] at hside
      obtain ⟨hz',ht⟩ := H.triple (hreg j) hy hside hI
      have hpos : 0 < |D j| := by
        refine lt_of_le_of_ne (abs_nonneg _) fun e => ?_
        rw [←e,zero_mul] at hbound
        exact (spacing_pos hz).not_ge hbound
      have hgt : S 0 < |D (j+1)| * S (j+1) := by
        have h := hbound.trans_lt (mul_lt_mul_of_pos_left ht hpos)
        unfold S D at *
        rw [iterate_succ',deriv_comp z (hd j) hJ,abs_mul,mul_comm |deriv g _|,mul_assoc]
        exact h
      refine ⟨?_,?_,hgt.le,fun _ => hgt⟩
      · simpa only [iterate_succ_apply'] using hz'
      · rw [iterate_succ']; exact (hd j).comp z hJ
  have he := (hD k le_rfl).2.2.2 hk
  have hs0 : S k=S 0 := by
    unfold S
    rw [hfix.eq,hf,show (g^[k]) x=y from rfl]
    exact spacing_symm x z y
  rw [hs0] at he
  have hpos : 0<S 0 := spacing_pos hz
  exact lt_of_mul_lt_mul_right (by rwa [one_mul]) hpos.le

#print axioms StrictSlope.expand_middle
end
end FeigenbaumTangency.LanfordFlipBox
