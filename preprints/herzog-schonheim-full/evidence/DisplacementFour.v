From Stdlib Require Import Arith Lia.
(* Last possible case: if the 3s-cell fits into the 4s-cell, then
   a coset intersection forces 3s | 4s. *)
Example impossible_last_flow (s : nat) (hs : 0<s) : ~ Nat.divide (3*s) (4*s).
Proof.
  intros [k hk]. destruct k as [|[|l]]; nia.
Qed.
