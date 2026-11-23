From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState Expressions MemoryFrame
 DeclarationCPS ParameterInitialization ParameterSourcePrecondition.
Import ListNotations.
Set Implicit Arguments.

(* Allocation proceeds left to right; the last binding of a name wins. *)
Fixpoint formal_parameter_index x bs : option (nat*nat) := match bs with
 | [] => None
 | b::rest => match formal_parameter_index x rest with
   | Some(i,T) => Some(S i,T)
   | None => if Nat.eq_dec x (parameter_name b) then Some(0,parameter_type b) else None end end.
Lemma formal_parameter_absent x bs : formal_parameter_index x bs=None <-> ~In x(map parameter_name bs).
Proof.
 induction bs as[|b bs IH]; cbn; [tauto|].
 destruct(formal_parameter_index x bs)as[[i T]|]eqn:E.
 - split; [discriminate|]. intro Outside; assert(N:~In x(map parameter_name bs))by tauto.
   apply IH in N; congruence.
 - assert(N:~In x(map parameter_name bs))by(apply IH; reflexivity).
   destruct(Nat.eq_dec x(parameter_name b)); split; intros H; try discriminate; intuition congruence.
Qed.
Theorem initialized_parameter_local_read rho before bs entry addresses :
 parameters_run rho before bs entry addresses ->forall x i T,
 formal_parameter_index x bs=Some(i,T) ->exists v,
 nth_error(map(fun b=>denote rho(parameter_value b))bs)i=Some v /\
 evaluates rho entry(ELocal x T)v.
Proof.
 intro Run; induction Run as[w|w b bs a after addresses Fresh Run IH]; intros x i T Found; cbn in Found; [discriminate|].
 destruct(formal_parameter_index x bs)as[[j U]|]eqn:E.
 - inversion Found; subst; destruct(IH x j T E)as[v[Nth Eval]]. exists v; split; assumption.
 - destruct(Nat.eq_dec x(parameter_name b))as[Eq|Ne]; [|discriminate].
   inversion Found; subst x i T. exists(denote rho(parameter_value b)); split; [reflexivity|].
   eapply Eval_local with(a:=a).
   + rewrite(parameters_preserve_unbound_local Run (parameter_name b)).
     * cbn; unfold bind_env; destruct(Nat.eq_dec(parameter_name b)(parameter_name b)); congruence.
     * apply formal_parameter_absent; exact E.
   + apply(parameters_permissions Run a); left; right; reflexivity.
   + exact(proj1 Fresh).
   + rewrite <-(parameters_memory Run a); [|right; reflexivity].
     cbn; unfold write; destruct(Nat.eq_dec a a); congruence.
Qed.
Corollary initialized_parameter_local_value rho before bs entry addresses x i T v :
 parameters_run rho before bs entry addresses ->formal_parameter_index x bs=Some(i,T) ->
 (evaluates rho entry(ELocal x T)v <->nth_error(map(fun b=>denote rho(parameter_value b))bs)i=Some v).
Proof.
 intros Run Found; destruct(initialized_parameter_local_read Run x Found)as[u[Nth Eval]].
 split; intro H.
 - assert(u=v)by(eapply evaluates_deterministic; eassumption); congruence.
 - assert(u=v)by congruence; subst; exact Eval.
Qed.
