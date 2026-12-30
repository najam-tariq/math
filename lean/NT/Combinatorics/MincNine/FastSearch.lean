import NT.Combinatorics.MincNine.PackedCount

namespace Minc

def enoughFast (rs : List Row) : Bool :=
  if rs.length=9 then decide (42≤countPacked rs) else enough rs

theorem enoughFast_eq (rs : List Row) : enoughFast rs=enough rs := by
  by_cases h : rs.length=9
  · simp [enoughFast,enough,h,countPacked_eq _ h]
  · simp [enoughFast,h]

def lastFast (m : ℕ) (g : Keys) (rs cs : List Row) : Bool :=
  rs.all (fun r=> if r.pack==m && sortedInClasses g r then enoughFast (cs++[r]) else true)

theorem lastFast_eq (m : ℕ) (g : Keys) (rs cs : List Row) :
    lastFast m g rs cs=search 1 m g rs cs := by
  simp only [lastFast,search,coreRows,ite_true,List.all_filter,List.filter_filter,eq_self]
  apply congrArg (fun f=>rs.all f)
  funext r
  simp only [enoughFast_eq]
  cases h₁ : r.pack==m <;> cases h₂ : sortedInClasses g r <;> simp [h₁,h₂]

/-- At the last decision there is just one possible residual row
code. Test its packed code before normalizing or sorting that row. -/
def lastTwoFast (m : ℕ) (g : Keys) (rs cs : List Row) : Bool :=
  let active := rs.filter (fits m)
  (active.filter (sortedInClasses g)).all (fun r=>
    active.all fun s=>
      if s.pack==(m-r.pack) && sortedInClasses (updateKeys g r) s &&
          decide (r.pack≤(normalize g s).pack)
      then enoughFast (cs++[r,s]) else true)

theorem lastTwoFast_eq (m : ℕ) (g : Keys) (rs cs : List Row) :
    lastTwoFast m g rs cs=search 2 m g rs cs := by
  unfold lastTwoFast
  change _=(rs.filter (fits m) |>.filter (sortedInClasses g)).all _
  apply congrArg (fun f=>(rs.filter (fits m) |>.filter (sortedInClasses g)).all f)
  funext r
  rw [←lastFast_eq]
  simp only [lastFast,coreRows,Nat.one_ne_zero,if_false,List.all_filter]
  apply congrArg (fun f=>rs.all f)
  funext s
  simp only [enoughFast_eq]
  by_cases h : r.pack≤(normalize g s).pack <;> by_cases hp : s.pack=m-r.pack <;>
    cases hs : sortedInClasses (updateKeys g r) s <;> simp [h,hp,hs,List.append_assoc]

def searchFast : ℕ→ℕ→Keys→List Row→List Row→Bool
  | 0,_,_,_,chosen => enoughFast chosen
  | 1,m,g,rs,cs => lastFast m g rs cs
  | 2,m,g,rs,cs => lastTwoFast m g rs cs
  | k+3,m,g,candidates,chosen =>
      let active := candidates.filter (fits m)
      let memo := annotated g active
      let options := active.filter (sortedInClasses g)
      options.all fun r=>
        searchFast (k+2) (m-r.pack) (updateKeys g r) (retained r memo) (chosen++[r])

theorem searchFast_eq (k m : ℕ) (g : Keys) (rs cs : List Row) :
    searchFast k m g rs cs=search k m g rs cs := by
  induction k generalizing m g rs cs with
  | zero => exact enoughFast_eq cs
  | succ k ih =>
    cases k with
    | zero => exact lastFast_eq m g rs cs
    | succ k =>
      cases k with
      | zero => exact lastTwoFast_eq m g rs cs
      | succ k =>
        rw [searchFast]
        rw [search]
        simp only [ih,retained_eq,coreRows,Nat.succ_ne_zero,ite_false]

def Node.runFast (s : Node) : Bool :=
  searchFast s.left s.quota s.keys s.candidates s.chosen

theorem Node.runFast_eq (s : Node) : s.runFast=s.run :=
  searchFast_eq _ _ _ _ _

end Minc
