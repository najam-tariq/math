import NT.Combinatorics.MincNine.Frontier

namespace Minc

def Node.encode (s : Node) : ℕ×ℕ×List ℕ×List Row×List Row :=
  (s.left,s.quota,List.ofFn s.keys,s.candidates,s.chosen)

theorem Node.encode_injective : Function.Injective Node.encode := by
  intro s t h
  cases s
  cases t
  simp only [Node.encode,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,hk,rfl,rfl⟩ := h
  cases List.ofFn_injective hk
  rfl

theorem runNamedPrefix_of_literal {p : List Row} {s : Node}
    (h : (initial.follow p).map Node.encode=some s.encode) (hs : s.run=true) :
    runNamedPrefix p=true := by
  unfold runNamedPrefix
  cases hfind : initial.follow p with
  | none => simp [hfind] at h
  | some t =>
    have ht : t.encode=s.encode := by simpa [hfind] using h
    cases Node.encode_injective ht
    exact hs

end Minc
