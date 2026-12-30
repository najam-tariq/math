import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

namespace MagnetizationPulse

/-- A dense polynomial from constant to highest coefficient. The
operations are the exact rational arithmetic of the archived audit. -/
abbrev Dense := List ℚ

def padd : Dense → Dense → Dense
  | [], y => y
  | x, [] => x
  | x::xs, y::ys => (x+y)::padd xs ys

def scale (a : ℚ) (p : Dense) : Dense := p.map (a * ·)

def pmul : Dense → Dense → Dense
  | [], _ => []
  | a::as, b => padd (scale a b) (0::pmul as b)

def peval (x : ℚ) (p : Dense) : ℚ := p.foldr (fun c y => c+x*y) 0

def chiSquareMoment : ℕ → ℚ
  | 0 => 1
  | n+1 => (2*(n:ℚ)+1)*chiSquareMoment n

def momentFrom : Dense → ℕ → ℚ
  | [], _ => 0
  | a::as, n => a*chiSquareMoment n+momentFrom as (n+1)

def E (p : Dense) : ℚ := momentFrom p 0

def laguerrePair : ℕ → Dense×Dense
  | 0 => ([1],[-3,1])
  | j+1 =>
    let (p,q) := laguerrePair j
    (q,padd (pmul [-(4*(j+1:ℕ):ℚ)-3,1] q) (scale (-(2*(j+1:ℕ):ℚ)*(2*(j+1:ℕ)+1)) p))

def L (j : ℕ) : Dense := (laguerrePair j).1

def hnorm (j : ℕ) : ℚ := (List.range j).foldl (fun a i => a*(2*(i+1:ℕ))*(2*(i+1:ℕ)+1)) 1

def Q : Dense := padd (scale 12960 (L 0)) (padd (scale (-4320) (L 1))
  (padd (scale 648 (L 2)) (padd (scale (-360/7) (L 3)) (L 4))))

def lam : ℚ := 14/(234*hnorm 4)

def P : Dense := 0::padd [1] (scale lam (pmul Q Q))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem tilted_moment_orthogonality :
    ∀ i j : Fin 5, E (0::pmul (L i.val) (L j.val))=if i=j then hnorm i.val else 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem pinning_moment_identity :
    E (pmul [0,-1,1] (pmul Q Q))=(-234/7)*hnorm 4 ∧
      0<lam ∧ E (pmul [-1,1] P)=0 := by
  decide +kernel

#print axioms tilted_moment_orthogonality
#print axioms pinning_moment_identity
end MagnetizationPulse
