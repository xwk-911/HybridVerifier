From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions Instantiation
 BoundReadExpressions ReadArguments ReadBindingPreparation ReadSourceAssertions ReadSourcePreparation ReadSourceInstantiation
 AutomaticReadSourceCases AutomaticSeededSource.
Import ListNotations.
Set Implicit Arguments.
Lemma resolve_instantiated_term t :forall depth args out locals,length locals=depth ->
 instantiate_term depth args t=Some out ->resolve_term locals out=resolve_term(locals++args)t.
Proof.
 induction t as[t|i|op a IH|op a IHa b IHb]; intros depth args out locals Len Run; cbn in Run|-*.
 - inversion Run; reflexivity.
 - change((if Nat.ltb i depth then Some(QBound i)else match nth_error args(i-depth)with Some t=>Some(QFree t)|None=>None end)=Some out)in Run.
   destruct(i<?depth)eqn:B.
   + inversion Run; subst out; cbn; rewrite nth_error_app1; [reflexivity|apply Nat.ltb_lt in B; lia].
   + destruct(nth_error args(i-depth))as[t|]eqn:E; [|discriminate]. inversion Run; subst out; cbn.
     rewrite nth_error_app2; [rewrite Len,E; reflexivity|apply Nat.ltb_ge in B; lia].
 - destruct(instantiate_term depth args a)as[a'|]eqn:A; inversion Run; subst out; cbn; rewrite(IH depth args a' locals Len A); reflexivity.
 - destruct(instantiate_term depth args a)as[a'|]eqn:A; [|discriminate].
   destruct(instantiate_term depth args b)as[b'|]eqn:B; inversion Run; subst out; cbn.
   rewrite(IHa depth args a' locals Len A),(IHb depth args b' locals Len B); reflexivity.
Qed.
Theorem prepare_instantiated_bound e :forall depth args out locals,length locals=depth ->
 instantiate_bound_read depth args e=Some out ->prepare_bound_read locals out=prepare_bound_read(locals++args)e.
Proof.
 induction e as[t|x T|a IH T|op a IH|op a IHa b IHb|g IHg a IHa b IHb]; intros depth args out locals Len Run; cbn in Run.
 - destruct(instantiate_term depth args t)as[t'|]eqn:E; inversion Run; subst out; cbn.
   rewrite(@resolve_instantiated_term t depth args t' locals Len E); reflexivity.
 - inversion Run; reflexivity.
 - destruct(instantiate_bound_read depth args a)as[a'|]eqn:A; inversion Run; subst out; cbn; rewrite(IH depth args a' locals Len A); reflexivity.
 - destruct(instantiate_bound_read depth args a)as[a'|]eqn:A; inversion Run; subst out; cbn; rewrite(IH depth args a' locals Len A); reflexivity.
 - destruct(instantiate_bound_read depth args a)as[a'|]eqn:A; [|discriminate].
   destruct(instantiate_bound_read depth args b)as[b'|]eqn:B; inversion Run; subst out; cbn.
   rewrite(IHa depth args a' locals Len A),(IHb depth args b' locals Len B); reflexivity.
 - destruct(instantiate_bound_read depth args g)as[g'|]eqn:G; [|discriminate].
   destruct(instantiate_bound_read depth args a)as[a'|]eqn:A; [|discriminate].
   destruct(instantiate_bound_read depth args b)as[b'|]eqn:B; inversion Run; subst out; cbn.
   rewrite(IHg depth args g' locals Len G),(IHa depth args a' locals Len A),(IHb depth args b' locals Len B); reflexivity.
Qed.
Lemma prepare_instantiated_arguments es :forall depth args out locals,length locals=depth ->
 instantiate_read_arguments depth args es=Some out ->prepare_read_arguments locals out=prepare_read_arguments(locals++args)es.
Proof.
 induction es as[|e es IH]; intros depth args out locals Len Run; cbn in Run.
 - inversion Run; reflexivity.
 - destruct(instantiate_bound_read depth args e)as[e'|]eqn:E; [|discriminate].
   destruct(instantiate_read_arguments depth args es)as[es'|]eqn:Es; inversion Run; subst out; cbn.
   rewrite(@prepare_instantiated_bound e depth args e' locals Len E),(IH depth args es' locals Len Es); reflexivity.
Qed.
Theorem prepare_instantiated_source f :forall depth args out locals start,length locals=depth ->
 instantiate_read_formula depth args f=Some out ->
 prepare_read_source locals out start=prepare_read_source(locals++args)f start.
Proof.
 induction f as[k es|id es body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb];
 intros depth args out locals start Len Run; cbn in Run.
 - destruct(instantiate_read_arguments depth args es)as[es'|]eqn:E; inversion Run; subst out; cbn.
   rewrite(@prepare_instantiated_arguments es depth args es' locals Len E); reflexivity.
 - destruct(instantiate_read_arguments depth args es)as[es'|]eqn:E; [|discriminate].
   destruct(instantiate_read_formula depth args body)as[body'|]eqn:B; inversion Run; subst out; cbn.
   rewrite(@prepare_instantiated_arguments es depth args es' locals Len E),(IH depth args body' locals start Len B); reflexivity.
 - destruct(instantiate_read_formula depth args a)as[a'|]eqn:A; [|discriminate].
   destruct(instantiate_read_formula depth args b)as[b'|]eqn:B; inversion Run; subst out; cbn.
   rewrite(IHa depth args a' locals start Len A).
   destruct(prepare_read_source(locals++args)a start)as[[fa next]|]; [rewrite(IHb depth args b' locals next Len B)|]; reflexivity.
 - destruct(instantiate_read_formula depth args a)as[a'|]eqn:A; [|discriminate].
   destruct(instantiate_read_formula depth args b)as[b'|]eqn:B; inversion Run; subst out; cbn.
   rewrite(IHa depth args a' locals start Len A).
   destruct(prepare_read_source(locals++args)a start)as[[fa next]|]; [rewrite(IHb depth args b' locals next Len B)|]; reflexivity.
 - destruct(instantiate_read_formula(S depth)args body)as[body'|]eqn:B; inversion Run; subst out; cbn.
   exact(IH(S depth)args body'(Sym start::locals)(S start)ltac:(cbn; lia)B).
 - destruct(instantiate_bound_read depth args g)as[g'|]eqn:G; [|discriminate].
   destruct(instantiate_read_formula depth args a)as[a'|]eqn:A; [|discriminate].
   destruct(instantiate_read_formula depth args b)as[b'|]eqn:B; inversion Run; subst out; cbn.
   rewrite(@prepare_instantiated_bound g depth args g' locals Len G),(IHa depth args a' locals start Len A).
   destruct(prepare_bound_read(locals++args)g); [|reflexivity].
   destruct(prepare_read_source(locals++args)a start)as[[fa next]|]; [rewrite(IHb depth args b' locals next Len B)|]; reflexivity.
Qed.
Theorem automatic_instantiated_cases args f out start :instantiate_read_source args f=Some out ->
 automatic_read_source_cases[]out start=automatic_read_source_cases args f start.
Proof.
 intro Run; unfold automatic_read_source_cases.
 rewrite(@prepare_instantiated_source f 0 args out[]start eq_refl Run); reflexivity.
Qed.
Theorem compile_instantiated_source check context args f out start :instantiate_read_source args f=Some out ->
 compile_seeded_source check context[]out start=compile_seeded_source check context args f start.
Proof. intro Run; unfold compile_seeded_source; rewrite(@automatic_instantiated_cases args f out start Run); reflexivity. Qed.
Theorem instantiated_source_coverage context args f out start :instantiate_read_source args f=Some out ->
 (seeded_source_coverage context[]out start <->seeded_source_coverage context args f start).
Proof. intro Run; unfold seeded_source_coverage; rewrite(@automatic_instantiated_cases args f out start Run); reflexivity. Qed.
