import NT.MathematicalPhysics.KitaevSquares.Cycle

namespace LocalSquares

abbrev Site := ℤ × ℤ

def cheb (p q : Site) : ℕ := max (p.1-q.1).natAbs (p.2-q.2).natAbs

theorem cheb_bounds (p q : Site) (d : ℕ) :
    cheb p q ≤ d ↔ (-(d:ℤ) ≤ p.1-q.1 ∧ p.1-q.1 ≤ d) ∧
      (-(d:ℤ) ≤ p.2-q.2 ∧ p.2-q.2 ≤ d) := by
  unfold cheb
  rw [max_le_iff]
  omega

theorem cheb_symm (p q : Site) : cheb p q=cheb q p := by
  have h₁ : (p.1-q.1).natAbs = (q.1-p.1).natAbs := by omega
  have h₂ : (p.2-q.2).natAbs = (q.2-p.2).natAbs := by omega
  simp [cheb,h₁,h₂]

theorem cheb_triangle (p q r : Site) : cheb p r ≤ cheb p q+cheb q r := by
  have ha := (cheb_bounds p q _).mp le_rfl
  have hb := (cheb_bounds q r _).mp le_rfl
  rw [cheb_bounds]
  omega

def gridAdjacent (p q : Site) : Prop :=
  (p.1=q.1 ∧ (p.2=q.2+1 ∨ q.2=p.2+1)) ∨
  (p.2=q.2 ∧ (p.1=q.1+1 ∨ q.1=p.1+1))

instance (p q : Site) : Decidable (gridAdjacent p q) :=
  inferInstanceAs (Decidable ((_ ∧ (_ ∨ _)) ∨ (_ ∧ (_ ∨ _))))

theorem gridAdjacent_symm {p q : Site} (h : gridAdjacent p q) : gridAdjacent q p := by
  unfold gridAdjacent at *
  omega

/-- Counterclockwise square, without listing the initial vertex twice. -/
def sq {m : ℕ} (v : V m) : Site :=
  if v.val < 3*m then ((v.val:ℤ),0)
  else if v.val < 6*m then ((3*m:ℕ), (v.val:ℤ)-(3*m:ℕ))
  else if v.val < 9*m then ((9*m:ℕ)-(v.val:ℤ), (3*m:ℕ))
  else (0,(12*m:ℕ)-(v.val:ℤ))

theorem sq_inj {m : ℕ} : Function.Injective (sq (m:=m)) := by
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  unfold sq at h
  repeat' split at h
  all_goals simp only [Prod.mk.injEq,Nat.cast_mul,Nat.cast_ofNat] at h
  all_goals omega

theorem sq_box {m : ℕ} (v : V m) :
    0 ≤ (sq v).1 ∧ (sq v).1 ≤ (3*m:ℕ) ∧ 0 ≤ (sq v).2 ∧ (sq v).2 ≤ (3*m:ℕ) := by
  have hv := v.isLt
  unfold sq
  repeat' split
  all_goals simp only [Prod.fst,Prod.snd,Nat.cast_mul,Nat.cast_ofNat]
  all_goals omega

theorem sq_walk {m : ℕ} (v : V m) : gridAdjacent (sq v) (sq (next v)) := by
  have hv := v.isLt
  unfold next
  split
  · rename_i h
    unfold sq gridAdjacent
    simp only [Fin.val_mk,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    repeat' split
    all_goals simp only [Prod.fst,Prod.snd,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    all_goals ((try simp only [true_and,and_true,or_true,true_or]) <;> omega)
  · have hm : 0<m := by omega
    have hR : ¬ v.val < 3*m := by omega
    have hS : ¬ v.val < 6*m := by omega
    have hT : ¬ v.val < 9*m := by omega
    unfold sq gridAdjacent
    simp only [hR,hS,hT,if_false]
    have h : 0 < 3*m := by omega
    simp only [h,if_true,Fin.val_mk,Nat.cast_zero,Prod.fst,Prod.snd,Nat.cast_mul,Nat.cast_ofNat]
    simp only [true_and,and_true,or_true,true_or] <;> omega

theorem sq_no_chord {m : ℕ} (hm : 1<m) {a b : V m} (h : gridAdjacent (sq a) (sq b)) :
    b=next a ∨ a=next b := by
  have ha := a.isLt
  have hb := b.isLt
  have hindex : b.val = a.val+1 ∨ a.val=b.val+1 ∨
       b.val=0 ∧ a.val+1=12*m ∨ a.val=0 ∧ b.val+1=12*m := by
    unfold sq gridAdjacent at h
    repeat' split at h
    all_goals simp only [Prod.fst,Prod.snd,Nat.cast_mul,Nat.cast_ofNat] at h
    all_goals omega
  rcases hindex with he|he|⟨hz,he⟩|⟨hz,he⟩
  · exact Or.inl (Fin.ext (by simp [next,show a.val+1<12*m by omega,he]))
  · exact Or.inr (Fin.ext (by simp [next,show b.val+1<12*m by omega,he]))
  · exact Or.inl (Fin.ext (by simp [next,he,hz]))
  · exact Or.inr (Fin.ext (by simp [next,he,hz]))

theorem sq_indices_close {m : ℕ} (a b : V m) (d : ℕ)
    (hd : d < 3*m) (h : cheb (sq a) (sq b)≤d) :
    (a.val ≤ b.val+2*d ∧ b.val ≤ a.val+2*d) ∨
      b.val+12*m≤a.val+2*d ∨ a.val+12*m≤b.val+2*d := by
  have ha := a.isLt
  have hb := b.isLt
  rw [cheb_bounds] at h
  unfold sq at h
  repeat' split at h
  all_goals simp only [Prod.fst,Prod.snd,Nat.cast_mul,Nat.cast_ofNat] at h
  all_goals omega

theorem arc_cover_center {m : ℕ} (a : V m) (r : ℕ) (hr : 2*r < 3*m) :
    ∃ s : V m, ∀ b : V m, cheb (sq a) (sq b)≤2*r → b∈arcVertices s (8*r) := by
  have ha := a.isLt
  by_cases hl : 4*r≤a.val
  · let s : V m := ⟨a.val-4*r,by omega⟩
    refine ⟨s,fun b hb=>?_⟩
    have hb' := b.isLt
    rcases sq_indices_close a b (2*r) hr hb with h|h|h
    · refine ⟨b.val-(a.val-4*r),by omega,?_⟩
      apply Fin.ext
      rw [atOffset_val_small _ _ (by dsimp [s]; omega)]
      dsimp [s]
      omega
    · refine ⟨b.val+12*m-(a.val-4*r),by omega,?_⟩
      apply Fin.ext
      rw [atOffset_val_wrap _ _ (by dsimp [s]; omega) (by dsimp [s]; omega)]
      dsimp [s]
      omega
    · omega
  · let s : V m := ⟨12*m+a.val-4*r,by omega⟩
    refine ⟨s,fun b hb=>?_⟩
    have hb' := b.isLt
    rcases sq_indices_close a b (2*r) hr hb with h|h|h
    · refine ⟨b.val+12*m-(12*m+a.val-4*r),by omega,?_⟩
      apply Fin.ext
      rw [atOffset_val_wrap _ _ (by dsimp [s]; omega) (by dsimp [s]; omega)]
      dsimp [s]
      omega
    · omega
    · refine ⟨b.val-(12*m+a.val-4*r),by omega,?_⟩
      apply Fin.ext
      rw [atOffset_val_small _ _ (by dsimp [s]; omega)]
      dsimp [s]
      omega

theorem ball_arc {m : ℕ} (hm : 0<m) (j : Site) (r : ℕ) (hr : 2*r < 3*m) :
    ∃ a : V m, ∀ v : V m, cheb j (sq v) ≤ r → v∈arcVertices a (8*r) := by
  by_cases h : ∃ w : V m, cheb j (sq w) ≤ r
  · obtain ⟨w,hw⟩ := h
    obtain ⟨a,ha⟩ := arc_cover_center w r hr
    refine ⟨a,fun v hv=>ha v ?_⟩
    have ht := cheb_triangle (sq w) j (sq v)
    rw [cheb_symm _ j] at ht
    omega
  · exact ⟨⟨0,by omega⟩,fun v hv=>(h ⟨v,hv⟩).elim⟩

def width (k : ℕ) : ℕ := 100*(k+1)
def xOrigin (k : ℕ) : ℤ := 1000*(k:ℤ)*((k:ℤ)+1)
def translated (w : ℤ) (q : Site) : Site := (w+q.1,q.2)
def embedded (k : ℕ) (v : V (width k)) : Site := translated (xOrigin k) (sq v)

theorem translated_cheb (w : ℤ) (p q : Site) :
    cheb (translated w p) (translated w q)=cheb p q := by
  simp [cheb,translated]

theorem translated_adjacent (w : ℤ) (p q : Site) :
    gridAdjacent (translated w p) (translated w q) ↔ gridAdjacent p q := by
  simp only [gridAdjacent,translated]
  omega

theorem embedded_injective (k : ℕ) : Function.Injective (embedded k) := by
  intro a b h
  apply sq_inj
  simp only [embedded,translated,Prod.mk.injEq,add_right_inj] at h
  exact Prod.ext h.1 h.2

theorem xOrigin_gap (k : ℕ) : xOrigin k+(3*width k:ℕ)+1 < xOrigin (k+1) := by
  unfold xOrigin width
  push_cast
  nlinarith [show (0:ℤ) ≤ k by exact_mod_cast Nat.zero_le k]

theorem xOrigin_mono : StrictMono xOrigin := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := xOrigin_gap k
  omega

theorem embedded_x (k : ℕ) (v : V (width k)) :
    xOrigin k ≤ (embedded k v).1 ∧ (embedded k v).1 ≤ xOrigin k+(3*width k:ℕ) := by
  have h := sq_box v
  simp only [embedded,translated]
  omega

theorem embedded_gap {k l : ℕ} (h : k < l) (v : V (width k)) (w : V (width l)) :
    (embedded k v).1+1 < (embedded l w).1 := by
  have hg := xOrigin_gap k
  have hm := xOrigin_mono.monotone (show k+1≤l by omega)
  have hv := (embedded_x k v).2
  have hw := (embedded_x l w).1
  omega

theorem distinct_squares {k l : ℕ} (hk : k≠l) (v : V (width k)) (w : V (width l)) :
    embedded k v≠embedded l w := by
  intro h
  have he := congrArg Prod.fst h
  rcases lt_or_gt_of_ne hk with hk|hk
  · have hh := embedded_gap hk v w; omega
  · have hh := embedded_gap hk w v; omega

theorem embedded_ball_arc (k : ℕ) (j : Site) (r : ℕ) (hr : 2*r < 3*width k) :
    ∃ a : V (width k), ∀ v : V (width k),
      cheb j (embedded k v) ≤ r → v∈arcVertices a (8*r) := by
  let j' := translated (-(xOrigin k)) j
  obtain ⟨a,ha⟩ := ball_arc (m:=width k) (by simp [width]) j' r hr
  refine ⟨a,fun v hv=>ha v ?_⟩
  have he : translated (xOrigin k) j'=j := by ext <;> simp [j',translated]
  have hh := translated_cheb (xOrigin k) j' (sq v)
  rw [he] at hh
  exact hh ▸ hv

#print axioms sq_no_chord
#print axioms ball_arc
#print axioms distinct_squares
end LocalSquares
