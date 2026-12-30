import NT.Combinatorics.DickeyRosenberg.Canonical
import NT.Combinatorics.DickeyRosenberg.Moves

namespace DickeyRosenberg
open Set

def CanClose (A B : Tree) (n : ℕ) : Prop :=
  A.size+B.size=n ∧
  (canonical n=Tree.fork (canonical A.size) (canonical B.size) ∨
   canonical n=Tree.fork (canonical B.size) (canonical A.size))

theorem join_same_layer {p q h : ℕ}
    (hp : 2^h≤p) (hP : p≤2*2^h) (hq : 2^h≤q) (hQ : q≤2*2^h) :
    ∃ A B : Tree, Tree.fork (canonical p) (canonical q) ≼ₕ Tree.fork A B ∧
      CanClose A B (p+q) := by
  let a : ℕ := 2^h
  let e := p-a
  let f := q-a
  let X := expandPrefix h e
  let Y := (expandPrefix h f).mirror
  have he : e≤a := by dsimp [e,a]; omega
  have hf : f≤a := by dsimp [f,a]; omega
  have hz : (2:ℕ)^(h+1)=2*a := by rw [pow_succ]; dsimp [a]; omega
  have hX : canonical p=X := canonical_in_layer hp (by omega)
  have hY : (canonical q).mirror=Y := congrArg Tree.mirror (canonical_in_layer hq (by omega))
  have hm : Tree.fork (canonical p) (canonical q) ≼ₕ Tree.fork X Y := by
    rw [←hX,←hY]
    exact dominates_fork (dominates_refl _) (to_mirror _)
  have hA : (X.join Y).size=a+min a (e+f) := prefix_join_mirror_size he hf
  have hB : (X.meet Y).size=a+(e+f-a) := prefix_meet_mirror_size he hf
  have hrange : 2*2^h≤p+q ∧ p+q≤4*2^h := by omega
  refine ⟨X.join Y,X.meet Y,dominates_trans hm (polarize_fork X Y),⟨?_,Or.inl ?_⟩⟩
  · rw [hA,hB]; dsimp [a,e,f]; omega
  · rw [canonical_fork_layer hrange.1 hrange.2, hA,hB]
    have heq : e+f=p+q-2*a := by dsimp [e,f,a]; omega
    rw [heq, min_comm a]

theorem join_straddling_layer {p q h : ℕ} (hp : 2^h≤p) (hP : p≤2*2^h)
    (hq : 2*2^h≤q) (hQ : q≤3*2^h) :
    ∃ A B : Tree, Tree.fork (canonical p) (canonical q) ≼ₕ Tree.fork A B ∧
      CanClose A B (p+q) := by
  let a : ℕ := 2^h
  let e := p-a
  let f := q-2*a
  let X := expandPrefix h e
  let Y := (expandPrefix h f).mirror
  let P := canonical a
  have he : e≤a := by dsimp [e,a]; omega
  have hf : f≤a := by dsimp [f,a]; omega
  have hz : (2:ℕ)^(h+1)=2*a := by rw [pow_succ]; dsimp [a]; omega
  have ha : 0<a := pow_pos (by decide) _
  have hX : canonical p=X := canonical_in_layer hp (by omega)
  have hY : (canonical (a+f)).mirror=Y := by
    unfold Y
    congr 1
    have h := canonical_in_layer (h := h) (n := a+f) (by dsimp [a]; omega) (by omega)
    simpa [a] using h
  have hQsplit : canonical q = Tree.fork (canonical (a+f)) P := by
    have hq' : q≤4*2^h := by omega
    rw [canonical_fork_layer hq hq']
    have hm : min (q-2*2^h) (2^h)=f := by dsimp [a,f]; omega
    have hs : q-2*2^h-2^h=0 := by omega
    rw [hm,hs,Nat.add_zero]
  have hm : Tree.fork (canonical p) (canonical q) ≼ₕ Tree.fork X (.fork Y P) := by
    rw [hQsplit,←hX,←hY]
    exact dominates_fork (dominates_refl _) (dominates_fork (to_mirror _) (dominates_refl _))
  have hA : (X.join Y).size=a+min a (e+f) := prefix_join_mirror_size he hf
  have hB : (Tree.fork (X.meet Y) P).size=2*a+(e+f-a) := by
    rw [Tree.size,prefix_meet_mirror_size he hf,canonical_size ha]
    dsimp [a]
    omega
  have hN : p+q=3*a+(e+f) := by dsimp [a,e,f]; omega
  have hcanon : canonical (p+q) =
      Tree.fork (canonical (2*a+(e+f-a))) (canonical (a+min a (e+f))) := by
    by_cases hW : e+f≤a
    · have hL : 2*2^h≤p+q := by dsimp [a] at hN; omega
      have hU : p+q≤4*2^h := by dsimp [a] at hN hW; omega
      rw [canonical_fork_layer hL hU]
      have h1 : 2^h+min (p+q-2*2^h) (2^h) = 2*a+(e+f-a) := by
        dsimp [a] at hN hW ⊢; omega
      have h2 : 2^h+(p+q-2*2^h-2^h) = a+min a (e+f) := by
        dsimp [a] at hN hW ⊢; omega
      rw [h1,h2]
    · have hL : 2*2^(h+1)≤p+q := by rw [hz]; omega
      have hU : p+q≤4*2^(h+1) := by rw [hz]; omega
      rw [canonical_fork_layer hL hU,hz]
      have h1 : 2*a+min (p+q-2*(2*a)) (2*a) = 2*a+(e+f-a) := by omega
      have h2 : 2*a+(p+q-2*(2*a)-2*a)=a+min a (e+f) := by omega
      rw [h1,h2]
  refine ⟨X.join Y,.fork (X.meet Y) P,dominates_trans hm (polarize_inner X Y P), ⟨?_,Or.inr ?_⟩⟩
  · rw [hA,hB]
    omega
  · rwa [hA,hB]

theorem rotation_if_larger {p q r s : ℕ} (hp : 0<p) (_hs : 0<s) (hr : p<r)
    (hq : canonical q=Tree.fork (canonical r) (canonical s)) :
    Tree.fork (canonical p) (canonical q) ≼ₕ
      Tree.fork (canonical r) (.fork (canonical p) (canonical s)) := by
  rw [hq]
  have hS := canonical_mono hp hr.le
  have h := polarize_inner (canonical p) (canonical r) (canonical s)
  rwa [join_of_subset hS,meet_of_subset hS] at h

theorem canonical_dominates (T : Tree) : T ≼ₕ canonical T.size := by
  suffices ∀ n : ℕ, ∀ T : Tree, T.size=n → T ≼ₕ canonical n from this _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have close (A B : Tree) (h : CanClose A B n) : Tree.fork A B ≼ₕ canonical n := by
      obtain ⟨hs,hc⟩ := h
      have hA := ih A.size (by have := B.size_pos; omega) A rfl
      have hB := ih B.size (by have := A.size_pos; omega) B rfl
      rcases hc with hc|hc
      · rw [hc]; exact dominates_fork hA hB
      · rw [hc]
        exact dominates_trans (fork_swap A B) (dominates_fork hB hA)
    have inner : ∀ d : ℕ, ∀ A B : Tree, A.size+B.size=n →
        n-min A.size B.size=d → Tree.fork A B ≼ₕ canonical n := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d hstep =>
        have ordered (A B : Tree) (hSum : A.size+B.size=n) (hOrd : A.size≤B.size)
            (hd : n-min A.size B.size=d) : Tree.fork A B ≼ₕ canonical n := by
          let p := A.size
          let q := B.size
          have hp : 0<p := A.size_pos
          have hq : 0<q := B.size_pos
          have hP : p<n := by change p+q=n at hSum; omega
          have hQ : q<n := by change p+q=n at hSum; omega
          have hsub := dominates_fork (ih p hP A rfl) (ih q hQ B rfl)
          apply dominates_trans hsub
          let h := Nat.log2 p
          let a : ℕ := 2^h
          have hpA : a≤p := Nat.log2_self_le hp.ne'
          have hpa : p<2*a := by
            have h := Nat.lt_log2_self (n := p)
            simpa [a,h,pow_succ,Nat.mul_comm] using h
          by_cases hqa : q≤2*a
          · obtain ⟨X,Y,hMove,hClose⟩ := join_same_layer (h := h) hpA hpa.le
              (hpA.trans hOrd) hqa
            apply dominates_trans hMove
            exact close X Y (by rwa [hSum] at hClose)
          · have hq2 : 2≤q := by have ha : 0<a := pow_pos (by decide) _; omega
            obtain ⟨r,s,hs,hsr,hrs,hSplit⟩ := canonical_has_fork hq2
            by_cases hrot : p<r
            · let X := canonical r
              let Y := Tree.fork (canonical p) (canonical s)
              have hr : 0<r := hp.trans hrot
              have hX : X.size=r := canonical_size hr
              have hY : Y.size=p+s := by
                dsimp [Y,Tree.size]
                rw [canonical_size hp,canonical_size hs]
              have hSz : X.size+Y.size=n := by rw [hX,hY]; change p+q=n at hSum; omega
              have hpmin : min X.size Y.size>p := by rw [hX,hY]; omega
              have hd' : n-min X.size Y.size<d := by
                rw [min_eq_left hOrd] at hd
                change n-p=d at hd
                omega
              exact dominates_trans (rotation_if_larger hp hs hrot hSplit) (hstep _ hd' X Y hSz rfl)
            · have hqNear : q≤3*a := by
                have hqa4 : q≤4*a := by change A.size≤q at hOrd; omega
                have hEq := canonical_fork_layer (h := h) (by omega : 2*2^h≤q) hqa4
                rw [hEq] at hSplit
                have hLeft : canonical (a+min (q-2*a) a)=canonical r :=
                  congrArg (fun t : Tree => match t with | .leaf => Tree.leaf | .fork l _ => l) hSplit
                have ha : 0<a := pow_pos (by decide) _
                have hr : 0<r := hs.trans_le hsr
                have hx := congrArg Tree.size hLeft
                rw [canonical_size (show 0<a+min (q-2*a) a by omega),canonical_size hr] at hx
                omega
              obtain ⟨X,Y,hMove,hClose⟩ := join_straddling_layer (h := h) hpA hpa.le (by omega) hqNear
              exact dominates_trans hMove (close X Y (by rwa [hSum] at hClose))
        intro A B hSum hd
        by_cases hOrd : A.size≤B.size
        · exact ordered A B hSum hOrd hd
        · exact dominates_trans (fork_swap A B)
            (ordered B A (by omega) (by omega) (by simpa only [min_comm] using hd))
    intro T hn
    cases T
    · subst n
      exact dominates_refl _
    · exact inner _ _ _ hn rfl

#print axioms canonical_dominates
end DickeyRosenberg
