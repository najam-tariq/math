import NT.GraphTheory.LoopyGames.Wire

namespace KNSV

open Finset
open scoped BigOperators

def bucket (key : Nat→Nat) (p i : Nat) (xs : WireRows) : WireRows :=
  xs.filter fun r => key r.1 % p == i

def shardWith (key : Nat→Nat) (p : Nat) (xs : WireRows) : List WireRows :=
  (List.range p).map fun i => bucket key p i xs

def shard := shardWith id

def shardHash (c : Nat) : Nat := c % 65521

def wireAt (T : List WireRows) (i : Nat) : WireRows :=
  T[i]?.getD []

def gather (T : List (List WireRows)) (i : Nat) : WireRows :=
  T.flatMap fun sh => wireAt sh i

theorem wireAt_shard (key : Nat→Nat) (p : Nat) (xs : WireRows) (i : Fin p) :
    wireAt (shardWith key p xs) i.1 = bucket key p i.1 xs := by
  unfold wireAt shardWith
  simp

private theorem weighted_append' {K : Type*} (w : K→Nat) (L R : List (K×Nat)) :
    weighted w (L++R)=weighted w L+weighted w R := by
  simp [weighted,List.map_append,List.sum_append]

theorem bucket_sum (key : Nat→Nat) (p : Nat) (hp : 0<p) (xs : WireRows) (w : Nat→Nat) :
    (∑ i : Fin p, weighted w (bucket key p i.1 xs)) = weighted w xs := by
  induction xs with
  | nil => simp [bucket,weighted]
  | cons x xs ih =>
    obtain ⟨c,n⟩ := x
    let j : Fin p := ⟨key c % p,Nat.mod_lt _ hp⟩
    have term (i : Fin p) :
        weighted w (bucket key p i.1 ((c,n)::xs)) =
          (if i=j then n*w c else 0) + weighted w (bucket key p i.1 xs) := by
      by_cases hi : i=j
      · subst i
        simp [bucket,weighted,j]
      · have he : key c % p≠i.1 := by
          intro h
          exact hi (Fin.ext h.symm)
        simp [bucket,weighted,hi,he]
    simp_rw [term]
    rw [Finset.sum_add_distrib,ih]
    simp [weighted]

/-- This is the linearity of redistribution: all deliveries are
retained, independent of the supplied modulus or row order. -/
theorem shard_distribution (key : Nat→Nat) (p : Nat) (hp : 0<p) (chunks : List (List Route×List WireRows))
    (h : ∀ C∈chunks, shardWith key p (deliveries C.1)=C.2) (w : Nat→Nat) :
    (∑ i : Fin p, weighted w (gather (chunks.map Prod.snd) i.1)) =
      weighted w (deliveries (chunks.flatMap Prod.fst)) := by
  induction chunks with
  | nil => simp [gather,deliveries,weighted]
  | cons C Cs ih =>
    have hh := h C List.mem_cons_self
    have htail : ∀ D∈Cs, shardWith key p (deliveries D.1)=D.2 :=
      fun D hD => h D (List.mem_cons_of_mem _ hD)
    have ht := ih htail
    unfold gather
    simp only [List.map_cons,List.flatMap_cons]
    simp_rw [weighted_append',← hh,wireAt_shard]
    rw [Finset.sum_add_distrib,bucket_sum key p hp]
    change weighted w (deliveries C.1) +
        (∑ i : Fin p, weighted w (gather (Cs.map Prod.snd) i.1)) =
      weighted w (deliveries (C.1++Cs.flatMap Prod.fst))
    rw [ht]
    simp [deliveries,List.flatMap_append,weighted_append']

private theorem weighted_flatten_list (out : List WireRows) (w : Nat→Nat) :
    (out.map (weighted w)).sum = weighted w out.flatten := by
  induction out with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons,List.sum_cons,List.flatten_cons,weighted_append',ih]

private theorem weighted_flatten_length (out : List WireRows) (w : Nat→Nat) :
    (∑ i : Fin out.length, weighted w (wireAt out i.1)) =
      weighted w out.flatten := by
  have he (i : Fin out.length) : wireAt out i.1=out[i.1] := by
    unfold wireAt
    rw [List.getElem?_eq_getElem i.2]
    rfl
  simp_rw [he]
  rw [← List.sum_ofFn]
  have hh : (List.ofFn fun i : Fin out.length => weighted w out[i.1]) =
      out.map (weighted w) := by
    change List.ofFn ((weighted w) ∘ (fun i : Fin out.length => out[i.1])) = _
    rw [← List.map_ofFn,List.ofFn_getElem]
  rw [hh,weighted_flatten_list]

theorem bucketStage_checkedWith (key : Nat→Nat) (e : Edge) (es : List Edge) (p : Nat) (hp : 0<p)
    (chunks : List (List Route×List WireRows)) (out : List WireRows)
    (hroute : checkRoutes e es (chunks.flatMap Prod.fst)=true)
    (hshard : ∀ C∈chunks, shardWith key p (deliveries C.1)=C.2)
    (hlen : out.length=p)
    (hmerge : ∀ i : Fin p, collectWire (gather (chunks.map Prod.snd) i.1)=wireAt out i.1)
    (w : State→Nat) :
    weighted w (fastStep e es (unpackRows (sources (chunks.flatMap Prod.fst)))) =
      weighted w (unpackRows out.flatten) := by
  rw [routes_correct _ _ _ hroute,unpack_weight]
  rw [← shard_distribution key p hp chunks hshard]
  have h (i : Fin p) : weighted (fun c => w (unpack c)) (gather (chunks.map Prod.snd) i.1) =
      weighted (fun c => w (unpack c)) (wireAt out i.1) := by
    rw [← hmerge i,collectWire_correct]
  simp_rw [h]
  subst p
  exact weighted_flatten_length out _

theorem bucketStage_checked (e : Edge) (es : List Edge) (p : Nat) (hp : 0<p)
    (chunks : List (List Route×List WireRows)) (out : List WireRows)
    (hroute : checkRoutes e es (chunks.flatMap Prod.fst)=true)
    (hshard : ∀ C∈chunks, shard p (deliveries C.1)=C.2)
    (hlen : out.length=p)
    (hmerge : ∀ i : Fin p, collectWire (gather (chunks.map Prod.snd) i.1)=wireAt out i.1)
    (w : State→Nat) :
    weighted w (fastStep e es (unpackRows (sources (chunks.flatMap Prod.fst)))) =
      weighted w (unpackRows out.flatten) :=
  bucketStage_checkedWith id e es p hp chunks out hroute hshard hlen hmerge w

theorem checkRoutes_append (e : Edge) (es : List Edge) (A B : List Route) :
    checkRoutes e es (A++B) = (checkRoutes e es A && checkRoutes e es B) := by
  simp [checkRoutes,List.all_append]

#print axioms bucketStage_checked

end KNSV
