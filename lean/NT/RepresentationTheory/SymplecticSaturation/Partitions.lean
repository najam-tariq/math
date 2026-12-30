import NT.RepresentationTheory.SymplecticSaturation.Coordinates

namespace KTSymplectic
open Finset
noncomputable section
set_option maxHeartbeats 900000

theorem copies_iff {x r : Box} (hr : 0< total r) (k : ℕ) :
    k ≤ copies x r ↔ r.times k ≤ x := by
  let m := total x
  let q (a b : ℕ) := if b=0 then m else a/b
  have hh (a b : ℕ) (h : k ≤ q a b) : k*b ≤ a := by
    by_cases hb : b=0
    · simp [hb]
    · simp only [q,hb,if_false] at h
      exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hb)).1 h
  constructor
  · intro h
    change k  ≤  min (q x.a r.a) (min (q x.b r.b) (min (q x.c r.c) (q x.d r.d))) at h
    simp only [le_min_iff] at h
    exact (V4.le_def _ _).2 ⟨hh _ _ h.1,hh _ _ h.2.1,hh _ _ h.2.2.1,hh _ _ h.2.2.2⟩
  · rintro h
    obtain ⟨ha,hb,hc,hd⟩ := (V4.le_def _ _).1 h
    have htot : k*total r ≤ m := by
      have ht : total (r.times k)  ≤  total x := by
        unfold total
        omega
      have he : total (r.times k)=k*total r := by
        simp only [total,V4.times_a,V4.times_b,V4.times_c,V4.times_d]
        ring
      rw [he] at ht
      exact ht
    have hkm : k ≤ m := by
      have hk := Nat.mul_le_mul_left k (show 1 ≤ total r from hr)
      simpa using hk.trans htot
    have aux (a b : ℕ) (h : k*b ≤ a) : k ≤ q a b := by
      by_cases hb : b=0
      · simp [q,hb,hkm]
      · simp only [q,hb,if_false]
        exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hb)).2 h
    change k  ≤  min (q x.a r.a) (min (q x.b r.b) (min (q x.c r.c) (q x.d r.d)))
    simp only [le_min_iff]
    exact ⟨aux _ _ ha,aux _ _ hb,aux _ _ hc,aux _ _ hd⟩

def unitsRoots : List Box := [⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]

def basis (i : ℕ) : Weight :=
  ⟨if i=0 then 1 else 0,if i=1 then 1 else 0,if i=2 then 1 else 0,if i=3 then 1 else 0⟩

def rootsAsWeights : List Weight :=
  (List.range 4).flatMap fun i =>
    ((List.range 4).filter (fun j => i<j)).flatMap (fun j =>
      [basis i-basis j, basis i+basis j]) ++ [(basis i).times 2]

theorem roots_extract_all :
    rootsAsWeights.length=16 ∧ (rootsAsWeights.all (fun w => (extract w).isSome))=true :=
  by decide +kernel

theorem all_positive_roots :
    (rootsAsWeights.filterMap extract).Perm (unitsRoots++otherRoots) := by decide +kernel

/-- Bounded choices of multiplicities of the nonsimple roots. The terminal
case leaves exactly one choice of coefficients of the four simple roots. -/
def Allocation : List Box → Box → Type
  | [], _ => PUnit
  | r::rs, x => Σ k : Fin (copies x r+1), Allocation rs (x-r.times k.val)

instance finiteAllocation (rs : List Box) (x : Box) : Fintype (Allocation rs x) := by
  induction rs generalizing x with
  | nil => exact inferInstanceAs (Fintype PUnit)
  | cons r rs ih =>
    letI : ∀ k : Fin (copies x r+1),Fintype (Allocation rs (x-r.times k.val)) :=
      fun k => ih (x-r.times k.val)
    exact inferInstanceAs (Fintype (Σ k : Fin (copies x r+1), Allocation rs (x-r.times k.val)))

theorem partition_counts (rs : List Box) (x : Box) :
    partition rs x = Fintype.card (Allocation rs x) := by
  induction rs generalizing x with
  | nil =>
    change 1 = Fintype.card PUnit
    simp
  | cons r rs ih =>
    change ((List.range (copies x r+1)).map (fun k => partition rs (x-r.times k))).sum =
      Fintype.card (Σ k : Fin (copies x r+1), Allocation rs (x-r.times k.val))
    rw [Fintype.card_sigma]
    simp_rw [←ih]
    rw [Fin.sum_univ_eq_sum_range (f := fun k => partition rs (x-r.times k))]
    rw [←List.toFinset_range]
    exact (List.sum_toFinset _ List.nodup_range).symm

def accumulate : List Box → List ℕ → Box
  | r::rs,k::ks => r.times k + accumulate rs ks
  | _,_ => 0

theorem allocate_slack {d e : Box} (h : e ≤ d) : e+(d-e)=d := by
  obtain ⟨a,b,c,f⟩ := (V4.le_def _ _).1 h
  apply V4.ext4 <;> simp only [V4.add_a,V4.add_b,V4.add_c,V4.add_d,
    V4.sub_a,V4.sub_b,V4.sub_c,V4.sub_d] <;> omega

theorem slack_unique {d e f : Box} (h : e+f=d) : f=d-e := by
  apply V4.ext4
  · have h' := congrArg V4.a h
    simp only [V4.add_a,V4.sub_a] at *
    omega
  · have h' := congrArg V4.b h
    simp only [V4.add_b,V4.sub_b] at *
    omega
  · have h' := congrArg V4.c h
    simp only [V4.add_c,V4.sub_c] at *
    omega
  · have h' := congrArg V4.d h
    simp only [V4.add_d,V4.sub_d] at *
    omega

/-- A list of multiplicities for the displayed roots, together with an
upper bound on their coordinatewise sum. -/
def AllocList (rs : List Box) (x : Box) : Type :=
  {ks : List ℕ // ks.length=rs.length ∧ accumulate rs ks  ≤  x}

/-- The recursive kernel computation counts exactly the admissible
coefficient vectors. The simple roots then fill the remaining four
coordinates uniquely. -/
def allocationEquiv (rs : List Box) (x : Box) (hp : ∀ r∈rs, 0< total r) :
    Allocation rs x ≃ AllocList rs x := by
  induction rs generalizing x with
  | nil =>
    refine ⟨fun _ => ⟨[],rfl,?_⟩,fun _ => PUnit.unit,?_,?_⟩
    · exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
    · intro a; cases a; rfl
    · rintro ⟨l,hl,_⟩
      cases l with
      | nil => rfl
      | cons _ _ => simp at hl
  | cons r rs ih =>
    have hr : 0< total r := hp r (List.mem_cons_self ..)
    have hrs : ∀ z∈rs, 0< total z := fun z hz => hp z (List.mem_cons_of_mem _ hz)
    let equivTail (k : Nat) := ih (x-r.times k) hrs
    let pack (d : Σ k : Fin (copies x r+1), Allocation rs (x-r.times k.val)) :
        AllocList (r::rs) x := by
      let q := equivTail d.1.val d.2
      refine ⟨d.1.val::q.val,by simp [q.property.1],?_⟩
      have hk := (copies_iff hr _).1 (Nat.le_of_lt_succ d.1.isLt)
      have he := q.property.2
      change accumulate rs q.val  ≤  x-r.times d.1.val at he
      change r.times d.1.val+accumulate rs q.val ≤ x
      rcases hk with ⟨h₁,h₂,h₃,h₄⟩
      rcases he with ⟨h₅,h₆,h₇,h₈⟩
      rw [V4.le_def]
      simp only [V4.sub_a,V4.sub_b,V4.sub_c,V4.sub_d] at h₅ h₆ h₇ h₈
      simp only [V4.add_a,V4.add_b,V4.add_c,V4.add_d]
      exact ⟨by omega,by omega,by omega,by omega⟩
    have hSurj : Function.Surjective pack := by
      rintro ⟨ks,hLen,hTot⟩
      cases ks with
      | nil => simp at hLen
      | cons k ks =>
        change r.times k+accumulate rs ks ≤ x at hTot
        have hk : r.times k ≤ x := by
          rcases hTot with ⟨a,b,c,d⟩
          change _+_ ≤ _ at a b c d
          exact ⟨by omega,by omega,by omega,by omega⟩
        have hq : accumulate rs ks ≤ x-r.times k := by
          rcases hTot with ⟨a,b,c,d⟩
          change _+_ ≤ _ at a b c d
          exact ⟨by change _ ≤ _-_; omega,by change _ ≤ _-_; omega,
            by change _ ≤ _-_; omega,by change _ ≤ _-_; omega⟩
        let K : Fin (copies x r+1) := ⟨k,Nat.lt_succ_of_le ((copies_iff hr k).2 hk)⟩
        let q : AllocList rs (x-r.times k) := ⟨ks,by simpa using hLen,hq⟩
        refine ⟨⟨K,(equivTail k).symm q⟩,Subtype.ext ?_⟩
        change k::((equivTail k) ((equivTail k).symm q)).val=k::ks
        rw [Equiv.apply_symm_apply]
    have hInj : Function.Injective pack := by
      rintro ⟨i,a⟩ ⟨j,b⟩ he
      have hh : i.val::((equivTail i.val) a).val = j.val::((equivTail j.val) b).val :=
        congrArg Subtype.val he
      injection hh with h₁ h₂
      have hij : i=j := Fin.ext h₁
      subst j
      have hab : a=b := (equivTail i.val).injective (Subtype.ext h₂)
      subst b
      rfl
    exact Equiv.ofBijective pack ⟨hInj,hSurj⟩

theorem otherRoots_nonzero : ∀ r∈otherRoots, 0< total r := by
  intro r hr
  simp [otherRoots] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def fullRootChoices (x : Box) :
    Allocation otherRoots x ≃
      {p : List ℕ × Box // p.1.length=otherRoots.length ∧ accumulate otherRoots p.1+p.2=x} := by
  refine (allocationEquiv otherRoots x otherRoots_nonzero).trans ?_
  let f (p : AllocList otherRoots x) :
      {p : List ℕ × Box // p.1.length=otherRoots.length ∧ accumulate otherRoots p.1+p.2=x} :=
    ⟨(p.val,x-accumulate otherRoots p.val),p.property.1,allocate_slack p.property.2⟩
  have hh : Function.Bijective f := by
    constructor
    · intro p q h
      exact Subtype.ext (congrArg (fun z : {p : List ℕ × Box // p.1.length=otherRoots.length ∧
        accumulate otherRoots p.1+p.2=x} => z.val.1) h)
    · rintro ⟨⟨ks,e⟩,hlen,he⟩
      have hle : accumulate otherRoots ks ≤ x := by
        rw [←he,V4.le_def]
        simp only [V4.add_a,V4.add_b,V4.add_c,V4.add_d]
        omega
      refine ⟨⟨ks,hlen,hle⟩,Subtype.ext ?_⟩
      change (ks,x-accumulate otherRoots ks)=(ks,e)
      have he' : accumulate otherRoots ks + e=x := he
      rw [slack_unique he']
  exact Equiv.ofBijective f hh

theorem image_root_list :
    ((unitsRoots++otherRoots).map rootImage).Perm rootsAsWeights := by decide +kernel

/-- A decomposition is a coefficient list for the nonsimple positive roots,
and the four coefficients of the simple roots, with the specified weight. -/
def WeightDecomposition (x : Weight) : Type :=
  {p : List ℕ × Box // p.1.length=otherRoots.length ∧
    rootImage (accumulate otherRoots p.1+p.2)=x}

theorem kostant_is_card (x : Weight) :
    kostant x=(Nat.card (WeightDecomposition x) : ℤ) := by
  cases h : extract x with
  | none =>
      haveI : IsEmpty (WeightDecomposition x) := ⟨fun p => by
        have hs := extract_eq_some.mpr p.property.2
        rw [h] at hs
        cases hs⟩
      simp [kostant,h]
  | some d =>
      have he := rootImage_extract h
      let e : {p : List ℕ × Box // p.1.length=otherRoots.length ∧
          accumulate otherRoots p.1+p.2=d} ≃ WeightDecomposition x :=
        Equiv.subtypeEquivRight fun p => by
          rw [←he,rootImage_injective.eq_iff]
      have hcard := Nat.card_congr ((fullRootChoices d).trans e)
      rw [kostant,h,←hcard,Nat.card_eq_fintype_card]
      change (partition otherRoots d : ℤ) = _
      rw [partition_counts]

#print axioms kostant_is_card

#print axioms partition_counts
#print axioms fullRootChoices
end
end KTSymplectic
