From Coq Require Import ZArith List.
From AUXLib Require Import ListLib.
From MaxMinLib Require Import MaxMin.
Local Open Scope Z_scope.

(* Bytes before the first NUL; the C contract owns the terminator too. *)
Definition substring_at (hay needle : list Z) (i : Z) : Prop :=
  0 <= i /\ i + Zlength needle <= Zlength hay /\
  sublist i (i + Zlength needle) hay = needle.

Definition first_substring (hay needle : list Z) (i : Z) : Prop :=
  min_value_of_subset Z.le (substring_at hay needle) (fun j => j) i.

Definition strstr_result (hay needle : list Z) (base result : Z) : Prop :=
  (result = 0 /\ forall i, ~ substring_at hay needle i) \/
  (exists i, first_substring hay needle i /\ result = base + i).

(* Every stored byte preceding the NUL is a nonzero unsigned byte. *)
Definition nonzero_bytes (s : list Z) : Prop :=
  Forall (fun c => 0 < c < 256) s.
