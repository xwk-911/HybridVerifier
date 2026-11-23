From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ParameterInitialization.
Import ListNotations.
Set Implicit Arguments.

(* A signature contains names and cell types, never preselected actual values. *)
Fixpoint bind_call_parameters (formals:list(nat*nat))(values:list nat) :option(list parameter_binding) :=match formals,values with
 |[],[]=>Some[]
 |(x,T)::fs,v::vs=>option_map(cons(ParameterBinding x T(Lit v)))(bind_call_parameters fs vs)
 |_,_=>None end.
Theorem bind_call_parameters_exists formals values :
 (exists bs,bind_call_parameters formals values=Some bs) <->length formals=length values.
Proof.
 revert values; induction formals as[|[x T]fs IH]; intros[|v vs]; cbn; try(split; [intros[bs H]; discriminate|discriminate]).
 - split; [auto|intro H; exists[]; reflexivity].
 - destruct(bind_call_parameters fs vs)as[bs|]eqn:E; cbn.
   + split; [intro H; f_equal; apply IH; exists bs; exact E|intro H; eexists; reflexivity].
   + split; [intros[bs H]; discriminate|]. intro H; injection H as H.
     apply IH in H as[bs Found]; congruence.
Qed.
Theorem bind_call_parameters_signature formals values bs :bind_call_parameters formals values=Some bs ->
 map(fun b=>(parameter_name b,parameter_type b))bs=formals.
Proof.
 revert values bs; induction formals as[|[x T]fs IH]; intros[|v vs]bs Found; cbn in Found; try discriminate.
 - inversion Found; reflexivity.
 - destruct(bind_call_parameters fs vs)as[rest|]eqn:E; inversion Found; subst; cbn.
   f_equal; eapply IH; exact E.
Qed.
Theorem bind_call_parameters_values formals values bs :bind_call_parameters formals values=Some bs ->
 map parameter_value bs=map Lit values.
Proof.
 revert values bs; induction formals as[|[x T]fs IH]; intros[|v vs]bs Found; cbn in Found; try discriminate.
 - inversion Found; reflexivity.
 - destruct(bind_call_parameters fs vs)as[rest|]eqn:E; inversion Found; subst; cbn.
   f_equal; eapply IH; exact E.
Qed.
Corollary bind_call_parameters_denote formals values bs rho :bind_call_parameters formals values=Some bs ->
 terms_denote rho(map parameter_value bs)=values.
Proof.
 intro Bound; rewrite(@bind_call_parameters_values formals values bs Bound); unfold terms_denote.
 clear Bound; induction values as[|v vs IH]; cbn; [reflexivity|rewrite IH; reflexivity].
Qed.
Corollary bind_call_parameters_variables formals values bs :bind_call_parameters formals values=Some bs ->parameter_vars bs=[].
Proof.
 revert values bs; induction formals as[|[x T]fs IH]; intros[|v vs]bs Found; cbn in Found; try discriminate.
 - inversion Found; reflexivity.
 - destruct(bind_call_parameters fs vs)as[rest|]eqn:E; inversion Found; subst; cbn.
   eapply IH; exact E.
Qed.
