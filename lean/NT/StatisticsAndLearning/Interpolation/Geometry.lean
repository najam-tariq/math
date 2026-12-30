import NT.StatisticsAndLearning.Interpolation.Cells
import Mathlib.Topology.Instances.Real.Lemmas

namespace EMC

open Set

noncomputable section

abbrev Mark := ↥(Ioo (0:ℝ) 1)

def start (b : Bool) : ℝ := if b then 1 else -2

def leftEndpoint {k : ℕ} (c : Cell k) : ℝ :=
  start c.1 + (c.2.val:ℝ)/(k:ℝ)

def position {k : ℕ} (c : Cell k) (t : Mark) : ℝ :=
  leftEndpoint c + (t:ℝ)/(k:ℝ)

def scaled {k : ℕ} (c : Cell k) (x : ℝ) : ℝ := (x-leftEndpoint c)*(k:ℝ)

theorem k_real_pos (k : ℕ) [NeZero k] : (0:ℝ)<(k:ℝ) := by exact_mod_cast NeZero.pos k

theorem scaled_position {k : ℕ} [NeZero k] (c d : Cell k) (t : Mark) :
    scaled c (position d t) = (start d.1-start c.1)*(k:ℝ)+(d.2.val:ℝ)-(c.2.val:ℝ)+(t:ℝ) := by
  unfold scaled position leftEndpoint
  field_simp [(k_real_pos k).ne']
  <;> ring

theorem scaled_own {k : ℕ} [NeZero k] (c : Cell k) (t : Mark) :
    scaled c (position c t) = (t:ℝ) := by rw [scaled_position]; ring

theorem scaled_other {k : ℕ} [NeZero k] {c d : Cell k} (h : c≠d) (t : Mark) :
    scaled c (position d t) ≤ 0 ∨ 1 ≤ scaled c (position d t) := by
  rw [scaled_position]
  have ht : 0<(t:ℝ) ∧ (t:ℝ)<1 := t.prop
  have hc : (c.2.val:ℝ)+1≤(k:ℝ) := by exact_mod_cast c.2.isLt
  have hd : (d.2.val:ℝ)+1≤(k:ℝ) := by exact_mod_cast d.2.isLt
  have hC : 0 ≤ (c.2.val:ℝ) := by positivity
  have hD : 0 ≤ (d.2.val:ℝ) := by positivity
  by_cases he : c.1=d.1
  · rw [he,sub_self,zero_mul,zero_add]
    have hne : c.2≠d.2 := fun hr=>h (Prod.ext he hr)
    rcases lt_or_gt_of_ne hne with hl|hl
    · right
      have hR : (c.2.val:ℝ)+1≤d.2.val := by exact_mod_cast hl
      linarith [ht.1]
    · left
      have hR : (d.2.val:ℝ)+1≤c.2.val := by exact_mod_cast hl
      linarith [ht.2]
  · obtain ⟨bc,i⟩ := c
    obtain ⟨bd,j⟩ := d
    cases bc <;> cases bd
    · exact (he rfl).elim
    · right; simp only [start,Bool.false_eq_true,if_true,if_false] at *; linarith [ht.1,k_real_pos k]
    · left; simp only [start,Bool.false_eq_true,if_true,if_false] at *; linarith [ht.2,k_real_pos k]
    · exact (he rfl).elim

theorem position_in_interval {k : ℕ} [NeZero k] (c : Cell k) (t : Mark) :
    position c t∈Ioo (start c.1) (start c.1+1) := by
  have hk := k_real_pos k
  have h0 : 0≤(c.2.val:ℝ) := by positivity
  have h1 : (c.2.val:ℝ)+1≤(k:ℝ) := by exact_mod_cast c.2.isLt
  have ht : 0<(t:ℝ) ∧ (t:ℝ)<1 := t.prop
  unfold position leftEndpoint
  rw [add_assoc,←add_div]
  refine ⟨lt_add_of_pos_right _ (div_pos (by linarith [ht.1]) hk),?_⟩
  have hh := (div_lt_one₀ hk).mpr (show (c.2.val:ℝ)+t<k by linarith [ht.2])
  linarith

def relu (x : ℝ) : ℝ := max x 0

def tent (u : ℝ) : ℝ := 2*(relu u-2*relu (u-1/2)+relu (u-1))

def rampShare (b : ℕ) : ℝ := 1/(2*(b:ℝ))

def trap (b : ℕ) (u : ℝ) : ℝ :=
  let r := rampShare b
  (relu u-relu (u-r)-relu (u-(1-r))+relu (u-1))/r

def bump (plateau : Bool) (b : ℕ) (u : ℝ) : ℝ :=
  if plateau then trap b u else tent u

def basisFeature {k : ℕ} (plateau : Bool) (c : Cell k) (x : ℝ) : ℝ :=
  bump plateau (width k) (scaled c x)

theorem tent_outside {u : ℝ} (h : u≤0 ∨ 1≤u) : tent u=0 := by
  unfold tent relu
  rcases h with h|h
  · rw [max_eq_right (by linarith),max_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  · rw [max_eq_left (by linarith),max_eq_left (by linarith),max_eq_left (by linarith)]
    ring

theorem tent_piece {u : ℝ} (hu : 0≤u) (hu' : u≤1) :
    tent u = if u≤1/2 then 2*u else 2*(1-u) := by
  unfold tent relu
  rw [max_eq_left hu,max_eq_right (by linarith : u-1≤0)]
  split
  · rw [max_eq_right (by linarith)]
    ring
  · rw [max_eq_left (by linarith)]
    ring

theorem rampShare_pos {b : ℕ} (hb : 0<b) : 0<rampShare b := by
  have h : 0<(b:ℝ) := by exact_mod_cast hb
  unfold rampShare; positivity

theorem rampShare_le_half {b : ℕ} (hb : 0<b) : rampShare b≤1/2 := by
  have h : 1≤(b:ℝ) := by exact_mod_cast hb
  unfold rampShare
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem trap_outside {b : ℕ} (hb : 0<b) {u : ℝ} (h : u≤0 ∨ 1≤u) : trap b u=0 := by
  unfold trap relu
  dsimp only
  have hr := rampShare_pos hb
  have h₁ := rampShare_le_half hb
  rcases h with h|h
  · rw [max_eq_right (by linarith),max_eq_right (by linarith),
      max_eq_right (by linarith),max_eq_right (by linarith)]
    simp
  · rw [max_eq_left (by linarith),max_eq_left (by linarith),
      max_eq_left (by linarith),max_eq_left (by linarith)]
    ring

theorem trap_piece {b : ℕ} (hb : 0<b) {u : ℝ} (hu : 0≤u) (hu' : u≤1) :
    trap b u= if u≤rampShare b then u/rampShare b
              else if 1-rampShare b≤u then (1-u)/rampShare b else 1 := by
  unfold trap relu
  dsimp only
  have hr := rampShare_pos hb
  have h₁ := rampShare_le_half hb
  rw [max_eq_left hu,max_eq_right (by linarith : u-1≤0)]
  split
  · rw [max_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  · rw [max_eq_left (by linarith)]
    split
    · rw [max_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith)]
      apply (div_eq_one_iff_eq hr.ne').2
      ring

theorem bump_pos (p : Bool) {b : ℕ} (hb : 0<b) (t : Mark) : 0<bump p b (t:ℝ) := by
  obtain ⟨ht,ht'⟩ := t.prop
  cases p
  · rw [bump,if_neg Bool.false_ne_true,tent_piece ht.le ht'.le]
    split <;> linarith
  · rw [bump,if_pos rfl,trap_piece hb ht.le ht'.le]
    have h := rampShare_pos hb
    split
    · exact div_pos ht h
    · split
      · exact div_pos (sub_pos.mpr ht') h
      · exact zero_lt_one

theorem basis_at {k : ℕ} [NeZero k] (p : Bool) (c d : Cell k) (t : Mark) :
    basisFeature p c (position d t)=if c=d then bump p (width k) (t:ℝ) else 0 := by
  by_cases he : c=d
  · subst d; rw [if_pos rfl,basisFeature,scaled_own]
  · rw [if_neg he,basisFeature,bump]
    have h := scaled_other he t
    cases p
    · exact tent_outside h
    · exact trap_outside (width_pos k) h

#print axioms basis_at
#print axioms bump_pos
end
end EMC
