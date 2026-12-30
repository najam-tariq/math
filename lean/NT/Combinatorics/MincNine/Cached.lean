import NT.Combinatorics.MincNine.Frontier

namespace Minc

def available (m w : ℕ) : Bool := decide (m/w%2=0)

theorem available_eq (m : ℕ) (j : I) : available m (2^j.val)=allowed m j := by
  simp [available,allowed,Nat.testBit_eq_decide_div_mod_eq,Nat.not_decide_mod_two_eq_one]

theorem add_eq_reserve (m : ℕ) (j : I) (h : available m (2^j.val)=true) :
    m+2^j.val=reserve m j := by
  let k := j.val
  let w := 2^k
  have hw : 0<w := Nat.two_pow_pos _
  have hm : m/w%2=0 := by simpa [available,w,k] using h
  have hDD : 2^(k+1)=2*w := by rw [pow_succ,mul_comm]
  have hx : m%2^(k+1)<w := by
    rw [hDD]
    have he : m=2*w*(m/(2*w))+m%w := by
      have ha := Nat.mod_add_div m w
      have hb := Nat.mod_add_div (m/w) 2
      rw [hm,zero_add,Nat.div_div_eq_div_mul,mul_comm w 2] at hb
      calc
        m = m%w + w*(m/w) := ha.symm
        _ = _ := by rw [←hb]; ring
    have hv := Nat.mod_lt m hw
    calc
      m%(2*w)=((2*w)*(m/(2*w))+m%w)%(2*w) := congrArg (·%(2*w)) he
      _ = (m%w)%(2*w) := Nat.mul_add_mod_self_left _ _ _
      _ = m%w := Nat.mod_eq_of_lt (by omega)
      _ < w := hv
  have ha := Nat.mod_add_div m (2^(k+1))
  have hbound : m%2^(k+1)+w<2^(k+1) := by rw [hDD] at hx ⊢; omega
  apply Nat.eq_of_testBit_eq
  intro i
  change (m+w).testBit i=(m|||w).testBit i
  rw [Nat.testBit_or,Nat.testBit_two_pow]
  rcases lt_trichotomy i k with hk|rfl|hk
  · rw [show m+w=2^k+m by rw [Nat.add_comm],Nat.testBit_two_pow_add_gt hk]
    simp [hk.ne']
  · have he : m.testBit k=false := by simp [Nat.testBit_eq_decide_div_mod_eq,show m/2^k%2=0 from hm]
    rw [show m+w=2^k+m by rw [Nat.add_comm],Nat.testBit_two_pow_add_eq,he]
    simp
  · have hb : m+w=2^(k+1)*(m/2^(k+1))+(m%2^(k+1)+w) := by omega
    nth_rw 2 [←ha]
    rw [hb]
    rw [Nat.testBit_two_pow_mul_add _ hbound]
    rw [show m%2^(k+1)+2^(k+1)*(m/2^(k+1))=
      2^(k+1)*(m/2^(k+1))+m%2^(k+1) by omega]
    rw [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
    simp [Nat.not_lt.mpr (Nat.succ_le_of_lt hk),hk.ne]

def weights (r : Row) : ℕ×ℕ×ℕ := (2^r.a.val,2^r.b.val,2^r.c.val)

def countArithmetic : List (ℕ×ℕ×ℕ)→ℕ→ℕ
  | [],_ => 1
  | (a,b,c)::rs,m =>
      (if available m a then countArithmetic rs (m+a) else 0)+
      (if available m b then countArithmetic rs (m+b) else 0)+
      (if available m c then countArithmetic rs (m+c) else 0)

theorem countArithmetic_eq (rs : List Row) (m : ℕ) :
    countArithmetic (rs.map weights) m=count rs m := by
  induction rs generalizing m with
  | nil => rfl
  | cons r t ih =>
    simp only [List.map_cons,weights,countArithmetic,count]
    have step (j : I) :
        (if available m (2^j.val) then countArithmetic (t.map weights) (m+2^j.val) else 0) =
        if allowed m j then count t (reserve m j) else 0 := by
      split
      · rename_i h
        have ha := (available_eq m j).symm.trans h
        simp [ha,ih,add_eq_reserve m j h]
      · rename_i h
        simp [← available_eq m j,h]
    rw [step,step,step]

def annotated (g : Keys) (rs : List Row) : List (Row×ℕ) :=
  rs.map (fun r=>(r,(normalize g r).pack))

def retained (r : Row) (rs : List (Row×ℕ)) : List Row :=
  (rs.filter (fun s=>decide (r.pack≤s.2))).map Prod.fst

theorem retained_eq (g : Keys) (r : Row) (rs : List Row) :
    retained r (annotated g rs)=rs.filter (fun s=>decide (r.pack≤(normalize g s).pack)) := by
  simp [retained,annotated,List.filter_map,List.map_map,Function.comp_def]

def searchCached : ℕ→ℕ→Keys→List Row→List Row→Bool
  | 0,_,_,_,chosen => decide (42≤countArithmetic (chosen.map weights) 0)
  | k+1,m,g,candidates,chosen =>
      let active := coreRows k m candidates
      let memo := annotated g active
      let options := active.filter (sortedInClasses g)
      options.all fun r=>
        searchCached k (m-r.pack) (updateKeys g r) (retained r memo) (chosen++[r])

theorem searchCached_eq (k m : ℕ) (g : Keys) (rs cs : List Row) :
    searchCached k m g rs cs=search k m g rs cs := by
  induction k generalizing m g rs cs with
  | zero => simp [searchCached,search,enough,countArithmetic_eq]
  | succ k ih =>
    simp [searchCached,search,ih,retained_eq]

def Node.runCached (s : Node) : Bool :=
  searchCached s.left s.quota s.keys s.candidates s.chosen

theorem Node.runCached_eq (s : Node) : s.runCached=s.run :=
  searchCached_eq _ _ _ _ _

end Minc
