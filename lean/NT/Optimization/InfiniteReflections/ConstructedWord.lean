import NT.Optimization.InfiniteReflections.NestedFrames
import NT.Optimization.InfiniteReflections.BlockWord

namespace GaoHan

open Set Filter
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

def aChunk {z : E} {n : ℕ} {b : FrameBall} (s : BlockStep z n b) : Chunk :=
  ⟨1,by decide,s.k,by have hk:=s.k_long; omega⟩
def bChunk {z : E} {n : ℕ} {b : FrameBall} (s : BlockStep z n b) : Chunk :=
  ⟨2,by decide,s.l,by have hl:=s.l_long; omega⟩

def firstChunk {z : E} {n : ℕ} {b : FrameBall} (s : BlockStep z n b) : Chunk :=
  if s.swap then bChunk s else aChunk s
def secondChunk {z : E} {n : ℕ} {b : FrameBall} (s : BlockStep z n b) : Chunk :=
  if s.swap then aChunk s else bChunk s

def chosenChunks (z : ℕ→E) (hz : ∀ n, ‖z n‖=1) (t : ℕ) : Chunk :=
  let s := stage z hz (t/2)
  if t%2=0 then firstChunk s else secondChunk s

@[simp] theorem chosen_even (z : ℕ→E) (hz : ∀ n, ‖z n‖=1) (n : ℕ) :
    chosenChunks z hz (2*n)=firstChunk (stage z hz n) := by
  have h₁ : (2*n)%2=0 := by omega
  have h₂ : (2*n)/2=n := by omega
  unfold chosenChunks
  rw [h₂]
  simp [h₁]

@[simp] theorem chosen_odd (z : ℕ→E) (hz : ∀ n, ‖z n‖=1) (n : ℕ) :
    chosenChunks z hz (2*n+1)=secondChunk (stage z hz n) := by
  have h₂ : (2*n+1)/2=n := by omega
  unfold chosenChunks
  rw [h₂]
  simp

theorem first_chunk_matrix {z : E} {n : ℕ} {b : FrameBall} (s : BlockStep z n b) :
    (pairSpin (firstChunk s).label)^(firstChunk s).count=firstBlock s.k s.l s.swap := by
  cases hs : s.swap <;> simp [firstChunk,aChunk,bChunk,firstBlock,spinA,spinB,hs]

theorem second_chunk_matrix {z : E} {n : ℕ} {b : FrameBall} (s : BlockStep z n b) :
    (pairSpin (secondChunk s).label)^(secondChunk s).count=secondBlock s.k s.l s.swap := by
  cases hs : s.swap <;> simp [secondChunk,aChunk,bChunk,secondBlock,spinA,spinB,hs]

def chosenWord (z : ℕ→E) (hz : ∀ n, ‖z n‖=1) : Word := assembledWord (chosenChunks z hz)

theorem chosen_recurrent (z : ℕ→E) (hz : ∀ n, ‖z n‖=1) :
    recurrent (chosenWord z hz) := by
  apply assembled_recurrent
  intro j hj b
  let s := stage z hz b
  fin_cases j
  · exact (hj rfl).elim
  · cases hs : s.swap
    · refine ⟨2*b,by omega,?_⟩
      simp [firstChunk,aChunk,show (stage z hz b).swap=false from hs]
    · refine ⟨2*b+1,by omega,?_⟩
      simp [secondChunk,aChunk,show (stage z hz b).swap=true from hs]
  · cases hs : s.swap
    · refine ⟨2*b+1,by omega,?_⟩
      simp [secondChunk,bChunk,show (stage z hz b).swap=false from hs]
    · refine ⟨2*b,by omega,?_⟩
      simp [firstChunk,bChunk,show (stage z hz b).swap=true from hs]

theorem chosen_nonbacktrack (z : ℕ→E) (hz : ∀ n, ‖z n‖=1) :
    nonbacktracking (chosenWord z hz) :=
  assembled_nonbacktracking _

theorem frame_even_offset (z : ℕ→E) (hz : ∀ n, ‖z n‖=1) (n : ℕ) :
    frame (chosenWord z hz) (offset (chosenChunks z hz) (2*n)) =
      (frameBalls z hz n).center := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : 2*(n+1)=2*n+1+1 := by omega
    unfold chosenWord at ih ⊢
    rw [he,frame_next_offset,frame_next_offset,ih,chosen_even,chosen_odd,
      first_chunk_matrix,second_chunk_matrix]
    exact (stage z hz n).frame_eq.symm

theorem frame_odd_offset (z : ℕ→E) (hz : ∀ n, ‖z n‖=1) (n : ℕ) :
    frame (chosenWord z hz) (offset (chosenChunks z hz) (2*n+1)) =
      (frameBalls z hz n).center * firstBlock (stage z hz n).k (stage z hz n).l (stage z hz n).swap := by
  have hh := frame_even_offset z hz n
  unfold chosenWord at hh ⊢
  rw [frame_next_offset,hh,chosen_even,first_chunk_matrix]

def startFrame (cs : ℕ→Chunk) (t : ℕ) : O :=
  frame (assembledWord cs) (offset cs (chunkIndex cs t))

theorem startFrame_tendsto {z : ℕ→E} {hz : ∀ n, ‖z n‖=1} {Q : O}
    (h₀ : Tendsto (fun n=>(frameBalls z hz n).center) atTop (𝓝 Q))
    (h₁ : Tendsto (fun n=>(frameBalls z hz n).center *
      firstBlock (stage z hz n).k (stage z hz n).l (stage z hz n).swap) atTop (𝓝 Q)) :
    Tendsto (startFrame (chosenChunks z hz)) atTop (𝓝 Q) := by
  let cs := chosenChunks z hz
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨k,hk⟩ := Metric.tendsto_atTop.1 h₀ ε hε
  obtain ⟨l,hl⟩ := Metric.tendsto_atTop.1 h₁ ε hε
  have h : ∀ᶠ t in atTop, 2*(max k l) ≤ chunkIndex cs t :=
    (tendsto_atTop.1 (chunkIndex_tendsto cs)) _
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨N,fun t ht=>?_⟩
  let j := chunkIndex cs t
  let n := j/2
  have hn : 2*(max k l)≤j := hN t ht
  have hkn : k≤n := by
    have he := le_max_left k l
    dsimp [n]
    omega
  have hln : l≤n := by
    have he := le_max_right k l
    dsimp [n]
    omega
  change dist (frame (chosenWord z hz) (offset cs j)) Q<ε
  by_cases hj : j%2=0
  · have he : j=2*n := by dsimp [n]; omega
    rw [he,frame_even_offset]
    exact hk n hkn
  · have he : j=2*n+1 := by dsimp [n]; omega
    rw [he,frame_odd_offset]
    exact hl n hln

end
end GaoHan
