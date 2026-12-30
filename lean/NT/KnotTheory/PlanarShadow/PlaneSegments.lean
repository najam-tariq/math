import Mathlib

namespace Kauffman.Plane

open Set
open scoped Convex

abbrev Grid := ℤ × ℤ
abbrev Point := ℝ × ℝ
abbrev GridEdge := Grid × Grid

def embed (a : Grid) : Point := (a.1,a.2)

theorem embed_injective : Function.Injective embed := by
  intro a b h
  have h₁ : (a.1:ℝ)=(b.1:ℝ) := congrArg Prod.fst h
  have h₂ : (a.2:ℝ)=(b.2:ℝ) := congrArg Prod.snd h
  exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)

@[simp] theorem embed_sub (a b : Grid) : embed (a-b)=embed a-embed b := by
  ext <;> simp [embed]

def det (a b : Point) : ℝ := a.1*b.2-a.2*b.1
def dot (a b : Point) : ℝ := a.1*b.1+a.2*b.2
def detZ (a b : Grid) : ℤ := a.1*b.2-a.2*b.1
def dotZ (a b : Grid) : ℤ := a.1*b.1+a.2*b.2

@[simp] theorem det_embed (a b : Grid) : det (embed a) (embed b)=detZ a b := by
  simp [det,embed,detZ]

@[simp] theorem dot_embed (a b : Grid) : dot (embed a) (embed b)=dotZ a b := by
  simp [dot,embed,dotZ]

@[simp] theorem det_self (a : Point) : det a a=0 := by
  unfold det
  ring

theorem dot_self_nonneg (a : Point) : 0≤dot a a :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

@[simp] theorem det_smul_left (c : ℝ) (a b : Point) : det (c • a) b=c*det a b := by
  simp [det]
  ring

@[simp] theorem dot_smul_left (c : ℝ) (a b : Point) : dot (c • a) b=c*dot a b := by
  simp [dot]
  ring

@[simp] theorem dot_smul_right (c : ℝ) (a b : Point) : dot a (c • b)=c*dot a b := by
  simp [dot]
  ring

@[simp] theorem dot_add_right (a b c : Point) : dot a (b+c)=dot a b+dot a c := by
  simp [dot]
  ring

def trace (e : GridEdge) : Set Point := [embed e.1 -[ℝ] embed e.2]

def Endpoint (e : GridEdge) (x : Point) : Prop := x=embed e.1 ∨ x=embed e.2

lemma dot_le_of_segment (u a b x : Point) (L : ℝ) (ha : dot u a≤L) (hb : dot u b≤L)
    (hx : x∈[a -[ℝ] b]) : dot u x≤L := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hx
  rw [dot_add_right,dot_smul_right,dot_smul_right,← show (s+t)*L=L by simp [hst],add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb ht)

lemma dot_ge_of_segment (u a b x : Point) (L : ℝ) (ha : L≤dot u a) (hb : L≤dot u b)
    (hx : x∈[a -[ℝ] b]) : L≤dot u x := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hx
  rw [dot_add_right,dot_smul_right,dot_smul_right,← show (s+t)*L=L by simp [hst],add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb ht)

def OrderedGap (v : Grid) (e f : GridEdge) : Prop :=
  max (dotZ v e.1) (dotZ v e.2) < min (dotZ v f.1) (dotZ v f.2)
  deriving Decidable

theorem OrderedGap.not_common {v : Grid} {e f : GridEdge} {x : Point}
    (h : OrderedGap v e f) (he : x∈trace e) (hf : x∈trace f) : False := by
  have hlo := dot_le_of_segment (embed v) _ _ x (max (dot (embed v) (embed e.1))
    (dot (embed v) (embed e.2))) (le_max_left _ _) (le_max_right _ _) he
  have hhi := dot_ge_of_segment (embed v) _ _ x (min (dot (embed v) (embed f.1))
    (dot (embed v) (embed f.2))) (min_le_left _ _) (min_le_right _ _) hf
  have hcast : (max (dotZ v e.1) (dotZ v e.2) : ℤ) < min (dotZ v f.1) (dotZ v f.2) := h
  simp only [dot_embed] at hlo hhi
  have hh := hlo.trans' hhi
  exact (not_lt_of_ge hh) (by exact_mod_cast hcast)

def DifferentRays (q a b : Grid) : Prop :=
  detZ (a-q) (b-q)≠0 ∨ dotZ (a-q) (b-q)<0
  deriving Decidable

lemma common_ray_endpoint {q a b x : Point}
    (h : det (a-q) (b-q)≠0 ∨ dot (a-q) (b-q)<0)
    (ha : x∈[q -[ℝ] a]) (hb : x∈[q -[ℝ] b]) : x=q := by
  rw [segment_eq_image'] at ha hb
  obtain ⟨s,hs,hes⟩ := ha
  obtain ⟨t,ht,het⟩ := hb
  have he : s • (a-q)=t • (b-q) := add_left_cancel (hes.trans het.symm)
  rcases h with hd | hd
  · have hz := congrArg (fun z => det z (b-q)) he
    simp only [det_smul_left,det_self,mul_zero] at hz
    have h0 := (mul_eq_zero.mp hz).resolve_right hd
    simpa [h0] using hes.symm
  · have hz := congrArg (fun z => dot (a-q) z) he
    simp only [dot_smul_right] at hz
    have hn := mul_nonneg hs.1 (dot_self_nonneg (a-q))
    have h0 : t=0 := by
      by_contra hne
      exact (not_lt_of_ge (hz ▸ hn)) (mul_neg_of_pos_of_neg (lt_of_le_of_ne ht.1 (Ne.symm hne)) hd)
    simpa [h0] using het.symm

theorem DifferentRays.only_common {q a b : Grid} {x : Point} (h : DifferentRays q a b)
    (ha : x∈trace (q,a)) (hb : x∈trace (q,b)) : x=embed q := by
  apply common_ray_endpoint _ ha hb
  rw [← embed_sub,← embed_sub,det_embed,dot_embed]
  rcases h with h|h
  · exact Or.inl (by exact_mod_cast h)
  · exact Or.inr (by exact_mod_cast h)

lemma trace_swap (e : GridEdge) : trace e.swap=trace e :=
  segment_symm _ _ _

def normal (e : GridEdge) : Grid := (e.2.2-e.1.2,e.1.1-e.2.1)
def axes (e f : GridEdge) : List Grid := [(1,0),(0,1),normal e,normal f]

/-- A certificate is either a strict separating line or two distinct
rays starting at a common endpoint. All branches are integer tests. -/
def MeetsExactly (e f : GridEdge) : Prop :=
  (∃ v∈axes e f, OrderedGap v e f ∨ OrderedGap v f e) ∨
    (e.1=f.1 ∧ DifferentRays e.1 e.2 f.2) ∨
    (e.1=f.2 ∧ DifferentRays e.1 e.2 f.1) ∨
    (e.2=f.1 ∧ DifferentRays e.2 e.1 f.2) ∨
    (e.2=f.2 ∧ DifferentRays e.2 e.1 f.1)
  deriving Decidable

theorem common_point_is_endpoint {e f : GridEdge} {x : Point} (h : MeetsExactly e f)
    (he : x∈trace e) (hf : x∈trace f) : Endpoint e x ∧ Endpoint f x := by
  obtain ⟨a,b⟩ := e
  obtain ⟨c,d⟩ := f
  rcases h with ⟨v,_,h|h⟩|⟨h,hr⟩|⟨h,hr⟩|⟨h,hr⟩|⟨h,hr⟩
  · exact (h.not_common he hf).elim
  · exact (h.not_common hf he).elim
  · change a=c at h
    subst c
    have hh := hr.only_common he hf
    exact ⟨Or.inl hh,Or.inl hh⟩
  · change a=d at h
    subst d
    rw [← trace_swap (c,a)] at hf
    have hh := hr.only_common he hf
    exact ⟨Or.inl hh,Or.inr hh⟩
  · change b=c at h
    subst c
    rw [← trace_swap (a,b)] at he
    have hh := hr.only_common he hf
    exact ⟨Or.inr hh,Or.inl hh⟩
  · change b=d at h
    subst d
    rw [← trace_swap (a,b)] at he
    rw [← trace_swap (c,b)] at hf
    have hh := hr.only_common he hf
    exact ⟨Or.inr hh,Or.inr hh⟩

#print axioms common_point_is_endpoint

end Kauffman.Plane
