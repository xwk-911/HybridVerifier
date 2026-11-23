From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions MixedProduction MixedMatching MixedConsumeCPS
 ResourceCaseAlgebra AutomaticMixedViews MixedViewCompilation.
Import ListNotations.
Set Implicit Arguments.
Definition produce_normalized_mixed check s env f start log Q :=match automatic_mixed_views env f start with
 |None=>(false,log)|Some views=>produce_mixed check s(compile_mixed_views start views)start log Q end.
Definition consume_normalized_mixed pred nl cert check keep loc s env f start plan log Q :=match automatic_mixed_views env f start with
 |None=>(false,log)|Some views=>consume_mixed pred nl cert check keep loc s(compile_mixed_views start views)plan log Q end.
Lemma produce_normalized_mixed_keeps check s env f start log Q :
 (forall next,preserves_log(Q next)) ->forall vc,In vc log ->In vc(snd(produce_normalized_mixed check s env f start log Q)).
Proof. intros Keep vc Member; unfold produce_normalized_mixed; destruct(automatic_mixed_views env f start); [apply produce_mixed_keeps_log; assumption|exact Member]. Qed.
Lemma consume_normalized_mixed_keeps pred nl cert check keep loc s env f start plan log Q :
 preserves_log Q ->forall vc,In vc log ->In vc(snd(consume_normalized_mixed pred nl cert check keep loc s env f start plan log Q)).
Proof. intros Keep vc Member; unfold consume_normalized_mixed; destruct(automatic_mixed_views env f start); [apply consume_mixed_keeps_log; assumption|exact Member]. Qed.
Theorem produce_normalized_mixed_sound pred nl rho check s w env f start po pc log Q final :
 symcheck_sound check ->models pred nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 below start(terms_vars env) ->below start(hformula_vars f) ->
 heap_meaning pred rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
 mixed_meaning pred nl rho(map(denote rho)env)w f pc ->subperm pc(wperm w) ->disjoint pc po ->
 (forall next,preserves_log(Q next)) ->produce_normalized_mixed check s env f start log Q=(true,final) ->log_valid pred nl final ->
 exists rho' next out pout ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning pred rho'(h(freeze out))(wmem w)pout /\joins po pc pout /\
 Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Model Wf State Env Vars Heap Subo Source Subc Apart Keep Run Valid.
 unfold produce_normalized_mixed in Run; destruct(automatic_mixed_views env f start)as[views|]eqn:Generated; [|discriminate].
 assert(mixed_meaning pred nl rho[]w(compile_mixed_views start views)pc)as Compiled.
 { apply(@automatic_mixed_compilation_meaning pred nl rho env f start views w pc Env Vars Generated).
   exists pc; split; [intro a; reflexivity|exact Source]. }
 eapply produce_mixed_sound; [exact Sound|exact Model|exact Wf|exact State|apply compile_mixed_views_bounded|
 exact Heap|exact Subo|exact Compiled|exact Subc|exact Apart|exact Keep|exact Run|exact Valid].
Qed.
Lemma transfer_holds_equivalent F w p q :same_permission p q ->holds_in F(transfer w p) ->holds_in F(transfer w q).
Proof.
 intros Equal[owned[Sub Heap]]; exists owned; split; [|exact Heap].
 intros a Own; destruct(Sub a Own)as[Before Absent]; split; [exact Before|intro Taken; apply Absent,Equal,Taken].
Qed.
Lemma symbolic_transfer_equivalent pred rho s w p q :same_permission p q ->
 symbolic_models pred rho s(transfer w p) ->symbolic_models pred rho s(transfer w q).
Proof.
 intros Equal[Heap[Cache[Env Path]]]; split; [eapply transfer_holds_equivalent; eassumption|].
 split; [|auto]. eapply Forall_impl; [|exact Cache]; intros r H; eapply transfer_holds_equivalent; eassumption.
Qed.
Theorem consume_normalized_mixed_sound pred nl rho cert check keep loc s w env f start plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 below start(terms_vars env) ->below start(hformula_vars f) ->preserves_log Q ->
 consume_normalized_mixed pred nl cert check keep loc s env f start plan log Q=(true,final) ->log_valid pred nl final ->
 exists pc out ll lf,
 subperm pc(wperm w) /\mixed_meaning pred nl rho(map(denote rho)env)w f pc /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Env Vars Keep Run Valid; unfold consume_normalized_mixed in Run.
 destruct(automatic_mixed_views env f start)as[views|]eqn:Generated; [|discriminate].
 destruct(@consume_mixed_sound pred nl rho cert check keep loc s w(compile_mixed_views start views)plan log Q final
 Sound Policy Model Wf Keep Run Valid)as[pc[out[ll[lf[Sub[Compiled[After[Wout Rest]]]]]]]].
 apply(@automatic_mixed_compilation_meaning pred nl rho env f start views w pc Env Vars Generated)in Compiled as[original[Equal Source]].
 exists original,out,ll,lf; split; [intros a H; apply Sub,Equal,H|].
 split; [exact Source|]. split; [eapply symbolic_transfer_equivalent; eassumption|].
 split; [exact Wout|exact Rest].
Qed.
