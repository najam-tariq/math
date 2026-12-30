import NT.MetricGeometry.SparseBranches.MetricInverseLimit

namespace SparseBranching
noncomputable section

def upperPoint {n m : ℕ} (h : n≤m) (p : Point n) : Point m :=
  Nat.leRecOn (C:=Point) h (fun {k} => arclengthSection k) p

lemma upperPoint_self (n : ℕ) (p : Point n) : upperPoint (le_refl n) p=p :=
  Nat.leRecOn_self p

lemma upperPoint_succ {n m : ℕ} (h : n≤m) (p : Point n) :
    upperPoint (Nat.le.step h) p=arclengthSection m (upperPoint h p) :=
  Nat.leRecOn_succ h p

/-- Project back down a finite tower, respecting the dependent point
type at each level. -/
def lowerPoint : (n : ℕ) → Point n → (m : ℕ) → m≤n → Point m
  | 0,p,m,h => cast (congrArg Point (Nat.eq_zero_of_le_zero h).symm) p
  | n+1,p,m,h =>
    if hm : m=n+1 then cast (congrArg Point hm.symm) p
    else lowerPoint n (arclengthFold n p) m (by omega)

lemma lowerPoint_self (n : ℕ) (p : Point n) : lowerPoint n p n (le_refl n)=p := by
  cases n with
  | zero => rfl
  | succ n => simp [lowerPoint]

lemma lowerPoint_succ_of_le {n m : ℕ} (h : m≤n) (p : Point (n+1)) :
    lowerPoint (n+1) p m (Nat.le.step h)=lowerPoint n (arclengthFold n p) m h := by
  rw [lowerPoint.eq_2,dif_neg (show m≠n+1 by omega)]

lemma lowerPoint_compatible {n m : ℕ} (h : m+1≤n) (p : Point n) :
    arclengthFold m (lowerPoint n p (m+1) h)=lowerPoint n p m (by omega) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : m=n
    · subst n
      rw [lowerPoint_self,lowerPoint_succ_of_le (le_refl _),lowerPoint_self]
    · have hn : m+1≤n := by omega
      rw [lowerPoint_succ_of_le hn,lowerPoint_succ_of_le (show m≤n by omega)]
      exact ih hn (arclengthFold n p)

def threadAround (n : ℕ) (p : Point n) (m : ℕ) : Point m :=
  if h : n≤m then upperPoint h p else lowerPoint n p m (by omega)

lemma threadAround_at (n : ℕ) (p : Point n) : threadAround n p n=p := by
  unfold threadAround
  rw [dif_pos (le_refl _),upperPoint_self]

lemma threadAround_above {n m : ℕ} (p : Point n) (h : n≤m) :
    threadAround n p m=upperPoint h p := by
  unfold threadAround
  rw [dif_pos h]

lemma threadAround_below {n m : ℕ} (p : Point n) (h : m<n) :
    threadAround n p m=lowerPoint n p m h.le := by
  unfold threadAround
  rw [dif_neg (not_le.mpr h)]

lemma threadAround_compatible (n : ℕ) (p : Point n) (m : ℕ) :
    arclengthFold m (threadAround n p (m+1))=threadAround n p m := by
  by_cases h : n≤m
  · rw [threadAround_above p (Nat.le.step h),threadAround_above p h,
      upperPoint_succ h,arclengthFold_section]
  · by_cases he : n=m+1
    · subst n
      rw [threadAround_at,threadAround_below p (by omega),
        lowerPoint_succ_of_le (le_refl _),lowerPoint_self]
    · have hbelow : m+1<n := by omega
      rw [threadAround_below p hbelow,threadAround_below p (by omega)]
      exact lowerPoint_compatible hbelow.le p

/-- An actual section of each projected graph in the metric limit.
Follow folds below the chosen level and fixed sheets above it. -/
def levelSection (n : ℕ) (p : Point n) : TowerLimit :=
  ofThread ⟨threadAround n p,threadAround_compatible n p⟩

theorem project_levelSection (n : ℕ) (p : Point n) :
    project n (levelSection n p)=p := threadAround_at n p

theorem project_surjective (n : ℕ) : Function.Surjective (project n) :=
  fun p => ⟨levelSection n p,project_levelSection n p⟩

lemma upperPoint_dist {n m : ℕ} (h : n≤m) (p q : Point n) :
    dist (upperPoint h p) (upperPoint h q)=dist p q := by
  induction m, h using Nat.le_induction with
  | base => rw [upperPoint_self,upperPoint_self]
  | succ m h ih =>
    rw [upperPoint_succ h,upperPoint_succ h,(arclengthSection_isometry m).dist_eq,ih]

theorem levelSection_isometry (n : ℕ) : Isometry (levelSection n) := by
  apply Isometry.of_dist_eq
  intro p q
  apply le_antisymm
  · change limitDist (limitThread (levelSection n p)) (limitThread (levelSection n q))≤_
    apply csSup_le (Set.range_nonempty _)
    rintro z ⟨m,rfl⟩
    by_cases h : m≤n
    · refine (coordDistance_mono _ _ h).trans_eq ?_
      change dist (project n (levelSection n p)) (project n (levelSection n q))=_
      rw [project_levelSection,project_levelSection]
    · have hn : n≤m := le_of_lt (not_le.mp h)
      change dist (threadAround n p m) (threadAround n q m)≤dist p q
      rw [threadAround_above p hn,threadAround_above q hn,upperPoint_dist]
  · have h := project_dist_le n (levelSection n p) (levelSection n q)
    rwa [project_levelSection,project_levelSection] at h

#print axioms project_surjective
#print axioms levelSection_isometry

end
end SparseBranching
