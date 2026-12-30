import NT.Optimization.InfiniteReflections.RotationWords
import NT.Optimization.InfiniteReflections.ReflectionOrder

namespace GaoHan

open Set Filter
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

structure Chunk where
  label : Slot
  label_ne_zero : label ≠ 0
  count : ℕ
  count_pos : 0 < count

def chunkLen (c : Chunk) : ℕ := 2*c.count

def offset (cs : ℕ→Chunk) : ℕ→ℕ
  | 0 => 0
  | n+1 => offset cs n + chunkLen (cs n)

theorem offset_strict (cs : ℕ→Chunk) : StrictMono (offset cs) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change offset cs n < offset cs n + 2*(cs n).count
  have ht := (cs n).count_pos
  omega

theorem offset_least (cs : ℕ→Chunk) (n : ℕ) : n≤offset cs n := by
  have h := (offset_strict cs).add_le_nat n 0
  simpa [offset] using h

private theorem after_offset (cs : ℕ→Chunk) (t : ℕ) : ∃ n, t < offset cs (n+1) :=
  ⟨t,(Nat.lt_succ_self _).trans_le (offset_least cs _)⟩

def chunkIndex (cs : ℕ→Chunk) (t : ℕ) := Nat.find (after_offset cs t)

theorem chunkIndex_bounds (cs : ℕ→Chunk) (t : ℕ) :
    offset cs (chunkIndex cs t) ≤ t ∧ t < offset cs (chunkIndex cs t+1) := by
  refine ⟨?_,Nat.find_spec (after_offset cs t)⟩
  by_contra! h
  cases hm : chunkIndex cs t with
  | zero => simp [hm,offset] at h
  | succ m =>
    rw [hm] at h
    have hh := Nat.find_min' (after_offset cs t) h
    change chunkIndex cs t ≤ m at hh
    omega

theorem chunkIndex_exact {cs : ℕ→Chunk} {t n : ℕ}
    (h₀ : offset cs n ≤ t) (h₁ : t < offset cs (n+1)) : chunkIndex cs t=n := by
  refine le_antisymm (Nat.find_min' (after_offset cs t) h₁) ?_
  by_contra! h
  have hh := (offset_strict cs).monotone (show chunkIndex cs t+1≤n by omega)
  exact (not_lt_of_ge (hh.trans h₀)) (chunkIndex_bounds cs t).2

def assembledWord (cs : ℕ→Chunk) : Word := fun t =>
  alternate (cs (chunkIndex cs t)).label (t-offset cs (chunkIndex cs t))

theorem assembled_at (cs : ℕ→Chunk) (n i : ℕ) (h : i < chunkLen (cs n)) :
    assembledWord cs (offset cs n+i)=alternate (cs n).label i := by
  have ht : offset cs n+i < offset cs (n+1) := by change _ < offset cs n+chunkLen (cs n); omega
  have hi := chunkIndex_exact (Nat.le_add_right _ _) ht
  simp [assembledWord,hi]

theorem assembled_nonbacktracking (cs : ℕ→Chunk) : nonbacktracking (assembledWord cs) := by
  intro t
  let n := chunkIndex cs t
  have hn := chunkIndex_bounds cs t
  let u := t-offset cs n
  have htu : t=offset cs n+u := by
    have hh : offset cs n≤t := hn.1
    dsimp [u]
    omega
  have hlt : u<chunkLen (cs n) := by
    have hh : t<offset cs n+chunkLen (cs n) := hn.2
    omega
  by_cases hx : u+1<chunkLen (cs n)
  · rw [htu,add_assoc,assembled_at _ _ _ hx,assembled_at _ _ _ hlt]
    exact alternate_nonbacktrack (cs n).label_ne_zero u
  · have he : t+1=offset cs (n+1) := by change _ = offset cs n+chunkLen (cs n); omega
    have hne : chunkLen (cs (n+1))>0 := by
      unfold chunkLen
      have hp := (cs (n+1)).count_pos
      omega
    have hZ := assembled_at cs (n+1) 0 hne
    rw [add_zero] at hZ
    rw [he,hZ,htu,assembled_at _ _ _ hlt]
    have hp : u%2≠0 := by
      have hdim : u+1=2*(cs n).count := by unfold chunkLen at *; omega
      omega
    simp [alternate,hp,Ne.symm (cs n).label_ne_zero]

theorem assembled_recurrent (cs : ℕ→Chunk)
    (htags : ∀ j : Slot, j≠0 → ∀ b, ∃ n≥b, (cs n).label=j) :
    recurrent (assembledWord cs) := by
  intro i b
  by_cases hi : i=0
  · subst i
    have hlen : 0<chunkLen (cs b) := by
      unfold chunkLen; have hp := (cs b).count_pos; omega
    refine ⟨offset cs b,offset_least cs b,?_⟩
    simpa [alternate] using assembled_at cs b 0 hlen
  · obtain ⟨n,hn,hjn⟩ := htags i hi b
    have hlen : 1<chunkLen (cs n) := by
      unfold chunkLen; have hp := (cs n).count_pos; omega
    refine ⟨offset cs n+1, hn.trans ((offset_least cs n).trans (Nat.le_add_right _ _)),?_⟩
    simpa [alternate,hjn] using assembled_at cs n 1 hlen

theorem frame_prefix_congr {w₁ w₂ : Word} (n : ℕ) (h : ∀ i < n, w₁ i=w₂ i) :
    frame w₁ n=frame w₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [frame,frame,ih (fun i hi=>h i (by omega)), h n (by omega)]

theorem frame_shift (w : Word) (b n : ℕ) :
    frame w (b+n)=frame w b*frame (fun j=>w (b+j)) n := by
  induction n with
  | zero => simp [frame]
  | succ n ih => rw [←Nat.add_assoc,frame,frame,ih,mul_assoc]

theorem frame_inside (cs : ℕ→Chunk) (n u : ℕ) (hu : u≤chunkLen (cs n)) :
    frame (assembledWord cs) (offset cs n+u)=
      frame (assembledWord cs) (offset cs n)*frame (alternate (cs n).label) u := by
  rw [frame_shift]
  congr 1
  apply frame_prefix_congr
  intro i hi
  exact assembled_at cs n i (hi.trans_le hu)

theorem frame_next_offset (cs : ℕ→Chunk) (n : ℕ) :
    frame (assembledWord cs) (offset cs (n+1))=
      frame (assembledWord cs) (offset cs n)*(pairSpin (cs n).label)^(cs n).count := by
  change frame (assembledWord cs) (offset cs n+chunkLen (cs n))=_
  rw [frame_inside _ _ _ le_rfl,chunkLen,alternate_finish]

theorem chunkIndex_tendsto (cs : ℕ→Chunk) : Tendsto (chunkIndex cs) atTop atTop := by
  apply tendsto_atTop.2
  intro N
  apply Filter.eventually_atTop.2
  refine ⟨offset cs N,fun t ht=>?_⟩
  by_contra! h
  have hh := (offset_strict cs).monotone (show chunkIndex cs t+1≤N by omega)
  exact (not_lt_of_ge (hh.trans ht)) (chunkIndex_bounds cs t).2

#print axioms assembled_nonbacktracking
#print axioms assembled_recurrent
#print axioms frame_next_offset

end
end GaoHan
