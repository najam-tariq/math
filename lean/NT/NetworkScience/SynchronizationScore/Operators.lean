import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace DCB
open Finset
open scoped BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- The transpose of the incidence matrix, with +1 at an oriented tail
and -1 at its head. -/
def drop (tail head : E→V) (p : V→ℝ) (e : E) : ℝ := p (tail e)-p (head e)

def divFlow (tail head : E→V) (f : E→ℝ) (v : V) : ℝ :=
  ∑ e, ((if tail e=v then f e else 0)-(if head e=v then f e else 0))

def laplace (tail head : E→V) (p : V→ℝ) : V→ℝ :=
  divFlow tail head (drop tail head p)

theorem drop_sub (tail head : E→V) (p q : V→ℝ) :
    drop tail head (p-q)=drop tail head p-drop tail head q := by
  funext e
  simp only [Pi.sub_apply,drop]
  ring

theorem divFlow_sub (tail head : E→V) (f g : E→ℝ) :
    divFlow tail head (f-g)=divFlow tail head f-divFlow tail head g := by
  funext v
  simp only [divFlow,← Finset.sum_sub_distrib,Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : tail e=v <;> by_cases hh : head e=v <;> simp [ht,hh] <;> ring

/-- Adjoint identity for the two literal incidence operations. -/
theorem incidence_pairing (tail head : E→V) (p : V→ℝ) (f : E→ℝ) :
    (∑ v,p v*divFlow tail head f v)=∑ e,f e*drop tail head p e := by
  unfold divFlow drop
  simp only [Finset.mul_sum,mul_sub]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  ring

theorem zero_sum_divFlow (tail head : E→V) (f : E→ℝ) :
    (∑ v,divFlow tail head f v)=0 := by
  have h := incidence_pairing tail head (fun _=>1) f
  simpa [drop] using h

theorem divFlow_zero (tail head : E→V) (f : E→ℝ)
    (h : ∀ p : V→ℝ, (∑ e,f e*drop tail head p e)=0) :
    divFlow tail head f=0 := by
  have hs := (incidence_pairing tail head (divFlow tail head f) f).trans (h _)
  funext v
  change divFlow tail head f v=0
  have hle : divFlow tail head f v * divFlow tail head f v≤
      ∑ u, divFlow tail head f u * divFlow tail head f u :=
    Finset.single_le_sum (f:=fun u => divFlow tail head f u * divFlow tail head f u)
      (fun u _ => mul_self_nonneg _) (mem_univ v)
  nlinarith only [hle,hs,sq_nonneg (divFlow tail head f v)]

/-- Any two solutions of the unweighted Laplacian equation have the
same incidence gradient. This is why solving the Poisson equation
computes the score defined using the Moore–Penrose pseudoinverse. -/
theorem gradient_unique (tail head : E→V) {p q : V→ℝ}
    (h : laplace tail head p=laplace tail head q) :
    drop tail head p=drop tail head q := by
  let d := drop tail head (p-q)
  have hd : divFlow tail head d=0 := by
    unfold d
    rw [drop_sub,divFlow_sub]
    exact sub_eq_zero.mpr h
  have hs := incidence_pairing tail head (p-q) d
  rw [hd] at hs
  have hz : (∑ e,d e*d e)=0 := by
    change (∑ v,(p-q) v*(0:V→ℝ) v)=∑ e,d e*d e at hs
    simpa using hs.symm
  have he (e : E) : d e=0 := by
    have hu : d e*d e ≤ ∑ e',d e'*d e' :=
      Finset.single_le_sum (f:=fun e' => d e'*d e') (fun _ _ => mul_self_nonneg _) (mem_univ e)
    nlinarith only [hu,hz,sq_nonneg (d e)]
  apply sub_eq_zero.mp
  rw [←drop_sub]
  exact funext he

variable [Nonempty E]

def edgeMax (f : E→ℝ) : ℝ := univ.sup' univ_nonempty (fun e => |f e|)

theorem edgeMax_ge (f : E→ℝ) (e : E) : |f e|≤edgeMax f :=
  Finset.le_sup' (fun e => |f e|) (mem_univ e)

theorem edgeMax_le (f : E→ℝ) {D : ℝ} (h : ∀e, |f e|≤D) : edgeMax f≤D :=
  Finset.sup'_le _ _ (fun e _ => h e)

def HasScore (tail head : E→V) (ω : V→ℝ) (s : ℝ) : Prop :=
  ∃ p : V→ℝ, laplace tail head p=ω ∧ edgeMax (drop tail head p)=s

theorem score_unique (tail head : E→V) {ω : V→ℝ} {r s : ℝ}
    (hr : HasScore tail head ω r) (hs : HasScore tail head ω s) : r=s := by
  obtain ⟨p,hp,hp'⟩ := hr
  obtain ⟨q,hq,hq'⟩ := hs
  rw [←hp',←hq',gradient_unique tail head (hp.trans hq.symm)]

/-- Synchronization in any winding class requires the same constant
frequency at every vertex. Sine is taken after an actual phase drop. -/
def Synchronized (tail head : E→V) (ω : V→ℝ) : Prop :=
  ∃ p : V→ℝ, ∃ ν : ℝ, ∀ v,
    ω v-divFlow tail head (fun e=>Real.sin (drop tail head p e)) v=ν

theorem synchronized_zero_sum {tail head : E→V} [Nonempty V] {ω : V→ℝ}
    (h : Synchronized tail head ω) (hω : (∑ v,ω v)=0) :
    ∃ p : V→ℝ, ω=divFlow tail head (fun e=>Real.sin (drop tail head p e)) := by
  obtain ⟨p,ν,hn⟩ := h
  have hs : (∑ v, (ω v-divFlow tail head (fun e=>Real.sin (drop tail head p e)) v))=∑ _ : V,ν :=
    Finset.sum_congr rfl (fun v _ => hn v)
  rw [Finset.sum_sub_distrib,hω,zero_sum_divFlow,sub_zero] at hs
  have hz : (Fintype.card V:ℝ)*ν=0 := by simpa using hs.symm
  have hc : (0:ℝ)<Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hν := (mul_eq_zero.mp hz).resolve_left hc.ne'
  exact ⟨p,funext fun v => sub_eq_zero.mp (hν ▸ hn v)⟩

def incident (tail head : E→V) (w : V) : Finset E :=
  univ.filter fun e => tail e=w ∨ head e=w

def spike (w : V) (D : ℝ) : V→ℝ := fun v => if v=w then D else 0

theorem spike_at_vertex (tail head : E→V) (distinct : ∀e, tail e≠head e)
    (w : V) (D : ℝ) :
    laplace tail head (spike w D) w = (incident tail head w).card*D := by
  unfold laplace divFlow incident
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
  simp only [Nat.cast_one,one_mul]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : tail e=w
  · have hh : head e≠w := fun hx => distinct e (ht.trans hx.symm)
    simp [ht,hh,drop,spike]
  · by_cases hh : head e=w
    · simp [ht,hh,drop,spike]
    · simp [ht,hh,drop,spike]

theorem maximal_node_injection (tail head : E→V) (distinct : ∀e, tail e≠head e)
    (w : V) (f : E→ℝ) (hf : ∀e, |f e|≤1) :
    divFlow tail head f w ≤ (incident tail head w).card := by
  unfold divFlow incident
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro e _
  by_cases ht : tail e=w
  · have hh : head e≠w := fun hx => distinct e (ht.trans hx.symm)
    simpa [ht,hh] using (abs_le.mp (hf e)).2
  · by_cases hh : head e=w
    · have h := (abs_le.mp (hf e)).1
      simpa [ht,hh] using neg_le_of_neg_le h
    · simp [ht,hh]

theorem spike_not_synchronized [Nonempty V] (tail head : E→V)
    (distinct : ∀e, tail e≠head e) {w : V} (hw : (incident tail head w).Nonempty)
    {D : ℝ} (hD : 1<D) :
    ¬Synchronized tail head (laplace tail head (spike w D)) := by
  intro h
  obtain ⟨p,hp⟩ := synchronized_zero_sum h (zero_sum_divFlow _ _ _)
  have hbound := maximal_node_injection tail head distinct w
    (fun e=>Real.sin (drop tail head p e)) (fun _=>Real.abs_sin_le_one _)
  rw [←hp,spike_at_vertex _ _ distinct] at hbound
  have hc : (0:ℝ)<(incident tail head w).card := by exact_mod_cast Finset.card_pos.mpr hw
  linarith only [hbound,mul_lt_mul_of_pos_left hD hc]

theorem spike_score (tail head : E→V) (distinct : ∀e, tail e≠head e)
    {w : V} (hw : (incident tail head w).Nonempty) {D : ℝ} (hD : 0≤D) :
    HasScore tail head (laplace tail head (spike w D)) D := by
  refine ⟨_,rfl,le_antisymm ?_ ?_⟩
  · apply edgeMax_le
    intro e
    by_cases ht : tail e=w <;> by_cases hh : head e=w <;>
      simp [drop,spike,ht,hh,abs_of_nonneg hD,hD]
  · obtain ⟨e,he⟩ := hw
    have hmem := (Finset.mem_filter.mp he).2
    have hl := edgeMax_ge (drop tail head (spike w D)) e
    rcases hmem with ht|hh
    · have hh : head e≠w := fun hx => distinct e (ht.trans hx.symm)
      simpa [drop,spike,ht,hh,abs_of_nonneg hD] using hl
    · have ht : tail e≠w := fun hx => distinct e (hx.trans hh.symm)
      simpa [drop,spike,ht,hh,abs_of_nonneg hD] using hl

#print axioms gradient_unique
#print axioms spike_not_synchronized
#print axioms spike_score

end
end DCB
