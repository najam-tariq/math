import NT.Combinatorics.DickeyRosenberg.StrictLift

namespace DickeyRosenberg

theorem internal_eq_of_size {A B : Tree} (h : A.size=B.size) : A.internal=B.internal := by
  rw [A.size_eq_internal,B.size_eq_internal] at h
  omega

theorem strict_to_canonical {A B : Tree} (h : serialStrict A B) :
    serialStrict A (canonical A.size) := by
  have hs : A.size=B.size := by rw [A.size_eq_internal,B.size_eq_internal,h.1]
  apply serialStrict_trans h (by rw [hs]; exact canonical_dominates B)
  exact internal_eq_of_size (by rw [canonical_size A.size_pos,hs])

theorem strict_shared_layer {p q h : ℕ} (hp : 2^h ≤ p) (hpq : p≤q) (hq : q≤2*2^h)
    (hDiff : ¬ SameShape (.fork (canonical p) (canonical q)) (canonical (p+q))) :
    serialStrict (.fork (canonical p) (canonical q)) (canonical (p+q)) := by
  let a : ℕ := 2^h
  have ha : 0<a := by dsimp [a]; positivity
  have hUp : (2:ℕ)^(h+1)=2*a := by rw [pow_succ]; dsimp [a]; omega
  have hc : canonical (p+q) =
      .fork (canonical (a+min (p+q-2*a) a)) (canonical (a+(p+q-2*a-a))) :=
    canonical_fork_layer (h := h) (by change 2*a≤p+q; omega) (by change p+q≤4*a; omega)
  have hA : a<p := by
    by_contra! hP
    have h₁ : a+min (p+q-2*a) a=q := by change a≤p at hp; omega
    have h₂ : a+(p+q-2*a-a)=p := by change a≤p at hp; omega
    rw [hc,h₁,h₂] at hDiff
    exact hDiff (.swap _ _)
  have hB : q<2*a := by
    by_contra! hQ
    have h₁ : a+min (p+q-2*a) a=q := by change a≤p at hp; omega
    have h₂ : a+(p+q-2*a-a)=p := by change a≤p at hp; omega
    rw [hc,h₁,h₂] at hDiff
    exact hDiff (.swap _ _)
  let e := p-a
  let f := q-a
  let X := expandPrefix h e
  let Y := (expandPrefix h f).mirror
  have he : e≤a := by dsimp [e]; omega
  have hf : f≤a := by dsimp [f]; omega
  have hX : canonical p=X := canonical_in_layer hp (by rw [hUp]; omega)
  have hY : (canonical q).mirror=Y := congrArg Tree.mirror
    (canonical_in_layer (h := h) (hp.trans hpq) (by rw [hUp]; omega))
  have hXS : X.size=p := by rw [←hX,canonical_size (by omega)]
  have hYS : Y.size=q := by rw [←hY,Tree.size_mirror,canonical_size (by omega)]
  have hJ : (X.join Y).size=a+min a (e+f) := prefix_join_mirror_size he hf
  have hYS' : Y.size < (X.join Y).size := by rw [hYS,hJ]; dsimp [e,f]; omega
  have hXS' : X.size < (X.join Y).size := by rw [hXS,hJ]; dsimp [e,f]; omega
  have hE₁ : ∃ t, t∈X.positions ∧ t∉Y.positions := by
    obtain ⟨t,ht,hn⟩ := position_outside hYS'
    rw [Tree.positions_join] at ht
    exact ⟨t,ht.resolve_right hn,hn⟩
  have hE₂ := not_subset_of_join_size_lt hXS'
  have hs := serialStrict_outer hE₁ hE₂
  have hDo : Tree.fork (canonical p) (canonical q) ≼ₕ Tree.fork X Y := by
    rw [←hX,←hY]
    exact dominates_fork (dominates_refl _) (to_mirror _)
  have hSizes : (Tree.fork (canonical p) (canonical q)).size=(Tree.fork X Y).size := by
    rw [Tree.size,Tree.size,canonical_size (by omega : 0<p),canonical_size (by omega : 0<q),hXS,hYS]
  have hOut := strict_to_canonical (serialStrict_pre hDo (internal_eq_of_size hSizes) hs)
  simpa only [Tree.size,canonical_size (by omega : 0<p),canonical_size (by omega : 0<q)] using hOut

theorem strict_larger_right {p q r s : ℕ} (hp : 0<p) (hq : 0<q) (hpr : p<r)
    (hS : canonical q=Tree.fork (canonical r) (canonical s)) :
    serialStrict (.fork (canonical p) (canonical q)) (canonical (p+q)) := by
  have hsizes : (canonical p).size < (canonical r).size := by
    rw [canonical_size hp,canonical_size (hp.trans hpr)]
    exact hpr
  obtain ⟨x,hB,hA⟩ := position_outside hsizes
  have h := strict_to_canonical (serialStrict_inner (C := canonical s) hB hA)
  rwa [←hS,Tree.size,canonical_size hp,canonical_size hq] at h

theorem strict_crossing_layer {p q h : ℕ} (hp : 2^h ≤ p) (hp' : p<2*2^h)
    (hq : 2*2^h < q) (hq' : q≤3*2^h) :
    serialStrict (.fork (canonical p) (canonical q)) (canonical (p+q)) := by
  let a : ℕ := 2^h
  let e := p-a
  let f := q-2*a
  let X := expandPrefix h e
  let Y := (expandPrefix h f).mirror
  let P := canonical a
  have ha : 0<a := by dsimp [a]; positivity
  have he : e≤a := by dsimp [e,a]; omega
  have hf : f≤a := by dsimp [f,a]; omega
  have hUp : (2:ℕ)^(h+1)=2*a := by rw [pow_succ]; dsimp [a]; omega
  have hX : canonical p=X := canonical_in_layer hp (by rw [hUp]; omega)
  have hY : (canonical (a+f)).mirror=Y := by
    unfold Y
    congr 1
    have h := canonical_in_layer (h := h) (n := a+f) (by dsimp [a]; omega) (by omega)
    simpa [a] using h
  have hQsplit : canonical q = Tree.fork (canonical (a+f)) P := by
    have hq'' : q≤4*2^h := by omega
    rw [canonical_fork_layer hq.le hq'']
    have hm : min (q-2*2^h) (2^h)=f := by dsimp [a,f]; omega
    have hz : q-2*2^h-2^h=0 := by omega
    rw [hm,hz,Nat.add_zero]
  have hm : Tree.fork (canonical p) (canonical q) ≼ₕ Tree.fork X (.fork Y P) := by
    rw [hQsplit,←hX,←hY]
    exact dominates_fork (dominates_refl _) (dominates_fork (to_mirror _) (dominates_refl _))
  have hSizes : (Tree.fork (canonical p) (canonical q)).size=(Tree.fork X (.fork Y P)).size := by
    rw [hX,hQsplit,Tree.size,Tree.size,Tree.size,Tree.size,←hY,Tree.size_mirror]
  have hXS : X.size=a+e := prefix_size he
  have hJ : (X.join Y).size=a+min a (e+f) := prefix_join_mirror_size he hf
  have hstrict : X.size<(X.join Y).size := by
    rw [hXS,hJ]
    change p<2*a at hp'
    change 2*a<q at hq
    dsimp [e,f]
    omega
  obtain ⟨x,hB,hA⟩ := not_subset_of_join_size_lt hstrict
  have hOut := strict_to_canonical (serialStrict_pre hm (internal_eq_of_size hSizes)
    (serialStrict_inner (C := P) hB hA))
  simpa only [Tree.size,canonical_size (by omega : 0<p),canonical_size (by omega : 0<q)] using hOut

theorem canonicalFork_strict_ordered {p q : ℕ} (hp : 0<p) (hpq : p≤q)
    (hDiff : ¬ SameShape (.fork (canonical p) (canonical q)) (canonical (p+q))) :
    serialStrict (.fork (canonical p) (canonical q)) (canonical (p+q)) := by
  let h := Nat.log2 p
  let a : ℕ := 2^h
  have hA : a≤p := Nat.log2_self_le hp.ne'
  have hP : p<2*a := by
    have hh := Nat.lt_log2_self (n := p)
    change p<2^(h+1) at hh
    rw [pow_succ] at hh
    dsimp [a]
    omega
  by_cases hQ : q≤2*a
  · exact strict_shared_layer (h := h) hA hpq hQ hDiff
  · have hq : 0<q := hp.trans_le hpq
    have ha : 0<a := by dsimp [a]; positivity
    obtain ⟨r,s,hs,hsr,hrs,hSplit⟩ := canonical_has_fork (by omega : 2≤q)
    by_cases hrot : p<r
    · exact strict_larger_right hp hq hrot hSplit
    · have hNear : q≤3*a := by
        have h4 : q≤4*a := by omega
        have hEq := canonical_fork_layer (h := h) (by omega : 2*2^h≤q) h4
        have hL : canonical (a+min (q-2*a) a)=canonical r :=
          congrArg (fun t : Tree => match t with | .leaf => Tree.leaf | .fork l _ => l) (hEq.symm.trans hSplit)
        have hr : 0<r := hs.trans_le hsr
        have hh := congrArg Tree.size hL
        rw [canonical_size (by omega : 0<a+min (q-2*a) a),canonical_size hr] at hh
        omega
      exact strict_crossing_layer (h := h) hA hP (by omega) hNear

theorem canonicalFork_strict {p q : ℕ} (hp : 0<p) (hq : 0<q)
    (hDiff : ¬ SameShape (.fork (canonical p) (canonical q)) (canonical (p+q))) :
    serialStrict (.fork (canonical p) (canonical q)) (canonical (p+q)) := by
  by_cases hpq : p≤q
  · exact canonicalFork_strict_ordered hp hpq hDiff
  · have hD : ¬ SameShape (.fork (canonical q) (canonical p)) (canonical (q+p)) := by
      intro hh
      apply hDiff
      exact (SameShape.swap _ _).trans (by simpa only [Nat.add_comm q p] using hh)
    have hS := canonicalFork_strict_ordered hq (by omega : q≤p) hD
    rw [Nat.add_comm q p] at hS
    exact serialStrict_pre (fork_swap _ _) (by simp [Tree.internal,Nat.add_comm]) hS

theorem strict_noncanonical (T : Tree) (hT : ¬ SameShape T (canonical T.size)) :
    serialStrict T (canonical T.size) := by
  induction T with
  | leaf => exact (hT (.refl _)).elim
  | fork A B ha hb =>
    by_cases hA : SameShape A (canonical A.size)
    · by_cases hB : SameShape B (canonical B.size)
      · have hD : ¬ SameShape (.fork (canonical A.size) (canonical B.size)) (canonical (A.size+B.size)) :=
          fun hf => hT ((SameShape.fork hA hB).trans hf)
        have hS := canonicalFork_strict A.size_pos B.size_pos hD
        have hs : (Tree.fork A B).size = (Tree.fork (canonical A.size) (canonical B.size)).size := by
          rw [Tree.size,Tree.size,canonical_size A.size_pos,canonical_size B.size_pos]
        exact serialStrict_pre (dominates_fork hA.counts.1 hB.counts.1) (internal_eq_of_size hs) hS
      · exact strict_to_canonical (serialStrict_forkRight (hb hB) (canonical_dominates B) A)
    · exact strict_to_canonical (serialStrict_forkLeft (ha hA) (canonical_dominates A) B)

/-- Conjecture 14(i), including uniqueness up to child swaps. This proof also
checks the no-ties strict inequality used in the original paper's reduction. -/
theorem conjecture14_i (T : Tree) :
    total T T.size = total (canonical T.size) T.size ↔ SameShape T (canonical T.size) := by
  constructor
  · intro he
    by_contra! hn
    have hZ := serialStrict_historyCount (strict_noncanonical T hn)
    have ht : T.internal<T.size := by rw [T.size_eq_internal]; omega
    exact (total_strict (canonical_dominates T) ht hZ).ne he
  · intro hs
    exact le_antisymm (total_le hs.counts.1 _) (total_le hs.counts.2 _)

#print axioms strict_noncanonical
#print axioms conjecture14_i
end DickeyRosenberg
