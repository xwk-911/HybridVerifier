From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS.
Import ListNotations.

(* Only use certified valuation-independent answers. Open or opaque
   propositions remain unsupported rather than being guessed. *)
Definition ground_checker : symcheck := fun _ P =>
  match prop_ground P with Some b=>b | None=>false end.
Theorem ground_checker_sound : symcheck_sound ground_checker.
Proof.
  intros ps P Accepted rho Path; unfold ground_checker in Accepted.
  destruct(prop_ground P)as[b|]eqn:Ground; [|discriminate].
  subst b; apply(prop_ground_valid P Ground rho); reflexivity.
Qed.
Theorem ground_checker_literal_equality ps a b :
  ground_checker ps(sprop_eq(Lit a)(Lit b))=Nat.eqb a b.
Proof. reflexivity. Qed.
Theorem ground_checker_literal_reflexivity ps a :
  ground_checker ps(sprop_eq(Lit a)(Lit a))=true.
Proof. apply Nat.eqb_refl. Qed.
Example ground_checker_does_not_guess_symbol ps x :
  ground_checker ps(sprop_eq(Sym x)(Lit 0))=false.
Proof. reflexivity. Qed.
Example ground_checker_separates_constants ps :
  ground_checker ps(sprop_not(sprop_eq(Lit 1)(Lit 2)))=true.
Proof. reflexivity. Qed.
