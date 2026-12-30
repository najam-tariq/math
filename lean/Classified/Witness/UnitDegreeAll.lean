module

public import Witness.UnitSpread

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q d : ℕ}

def frame {b : K} (hb : norm b= -1) (d : ℕ) : Window K (d+2) d where
  v := Fin.cons 1 (Fin.cons b 0)
  L := (skip K (d+1)).comp (skip K d)
  null := by
    change pair (Fin.cons (1:K) (Fin.cons b (0:Vec K d))) _=0
    simp [pair_cons,show star b*b= -1 from hb]
  ne := by intro he; simpa using congrFun he 0
  perp x := by simp [skip,pair_cons]
  iso x y := by simp [skip,pair_cons]

theorem frame_scale {b : K} (hb : norm b= -1) (hd : 0<d) :
    Scalable (frame hb d).v := by
  let i : Fin d := ⟨0,hd⟩
  let y : Vec K (d+2) := Fin.cons 1 (Fin.cons 0 (Pi.single i b))
  have hy : lengthSq y=0 := by
    change pair y y=0
    have ht : pair (Pi.single i b) (Pi.single i b)= -1 := by
      rw [pair,dotProduct_single,Pi.star_apply,Pi.single_eq_same]; exact hb
    simp [y,pair_cons,ht]
  intro c hc
  apply scale_plane (frame hb d).null hy _ (i:=i.succ.succ) _ (j:=(0:Fin (d+1)).succ) _ hc
  · change pair y (frame hb d).v=1
    simp [y,frame,pair_cons]
  · simp [frame]
  simp [y]

theorem window_moved [Finite K] (h : FieldSize K q) (hn : 3≤n) (W : Window K n d)
    (α : Type) [MulAction (PSU K n) α] [FaithfulSMul (PSU K n) α] :
    ∃ x : α, ∃ t : traceZero K, π K n (transvection W.null t) • x≠x := by
  obtain ⟨a,ha⟩ := par_exists h
  by_contra! he
  have ht : root W.null a=1 :=
    FaithfulSMul.eq_of_smul_eq_smul (fun x => (he x a.toAdd).trans (one_smul _ x).symm)
  exact ha (root_inj h hn W.null W.ne (ht.trans (map_one _).symm))

theorem all_degree [Finite K] (h : FieldSize K q) (hn : 3≤n)
    (α : Type) [Finite α] [MulAction (PSU K n) α] [FaithfulSMul (PSU K n) α] :
    q^(n-1) ≤ Nat.card α := by
  obtain ⟨d,rfl⟩ : ∃ d, n=d+2 := ⟨n-2,by omega⟩
  obtain ⟨b,hb⟩ := fixed_norm h (a:= -1) (by simp) (by simp)
  obtain ⟨x,t,ht⟩ := window_moved h hn (frame hb d) α
  letI : MulAction (SU K (d+2)) α := MulAction.compHom α (π K (d+2))
  exact orbit_lower (frame hb d) h (frame_scale hb (by omega)) (x:=x) (t:=t) ht

#print axioms all_degree

end
end HS.AlmostSimple.Hermitian
