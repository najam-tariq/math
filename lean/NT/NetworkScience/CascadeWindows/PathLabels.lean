import NT.NetworkScience.CascadeWindows.TreeActivation

open Set SimpleGraph

namespace Watts

/-- Enumerate a simple walk's vertices in path order. -/
def walkLabels {V : Type*} {G : SimpleGraph V} {u v : V} {k : ℕ}
    (w : G.Walk u v) (hp : w.IsPath) (hk : w.length=k) : Fin (k+1) ↪ V where
  toFun a := w.getVert a.val
  inj' := fun a b h => Fin.ext ((Walk.IsPath.getVert_injOn_iff w).mpr hp
    (show a.val ≤ w.length by have := a.isLt; omega)
    (show b.val ≤ w.length by have := b.isLt; omega) h)

@[simp] theorem walkLabels_zero {V : Type*} {G : SimpleGraph V} {u v : V} {k : ℕ}
    (w : G.Walk u v) (hp : w.IsPath) (hk : w.length=k) :
    walkLabels w hp hk 0=u := w.getVert_zero

theorem walkLabels_adj {V : Type*} {G : SimpleGraph V} {u v : V} {k : ℕ}
    (w : G.Walk u v) (hp : w.IsPath) (hk : w.length=k) (i : Fin k) :
    G.Adj (walkLabels w hp hk i.castSucc) (walkLabels w hp hk i.succ) :=
  w.adj_getVert_succ (by rw [hk]; exact i.isLt)

end Watts
