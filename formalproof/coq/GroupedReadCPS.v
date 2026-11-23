From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
 QuantifiedAssertions QuantifiedSupport ProductionBinders ResourceProduction MixedAssertions MixedProduction MixedMatching MixedConsumeCPS
 ReadArguments ArgumentCoverage RefiningLoad RefiningArguments RefiningContextNL GroupedReadArguments GroupedReadCompilation.
Import ListNotations.
Set Implicit Arguments.
Definition produce_grouped_reads check s env groups origin log Q :=
 produce_mixed check(clear_ordinary_context s)(compile_grouped_reads check s env groups origin)origin log Q.
(* This entry consumes the whole compiled context. Transfer-only consumption
   with a retained private suffix must use a separate footprint partition. *)
Definition consume_grouped_context pred nl cert check keep loc s env groups origin plan log Q :=
 consume_mixed pred nl cert check keep loc s(compile_grouped_reads check s env groups origin)plan log Q.
Lemma produce_grouped_reads_keeps check s env groups origin log Q :
 (forall next,preserves_log(Q next)) ->forall vc,In vc log ->In vc(snd(produce_grouped_reads check s env groups origin log Q)).
Proof. apply produce_mixed_keeps_log. Qed.
Lemma consume_grouped_context_keeps pred nl cert check keep loc s env groups origin plan log Q :
 preserves_log Q ->forall vc,In vc log ->In vc(snd(consume_grouped_context pred nl cert check keep loc s env groups origin plan log Q)).
Proof. apply consume_mixed_keeps_log. Qed.
Theorem produce_grouped_reads_sound pred nl rho check s w env groups origin log Q final :
 symcheck_sound check ->models pred nl rho s w ->heap_wf(freeze s) ->bounded_state origin s ->
 below origin(terms_vars env) ->below origin(arguments_vars(flatten_groups groups)) ->arguments_scoped(length env)(flatten_groups groups) ->
 Forall storage_resource(h(freeze s)) ->argument_locals_covered(gamma(freeze s))env(flatten_groups groups) ->
 source_groups nl rho env w groups ->(forall next,preserves_log(Q next)) ->
 produce_grouped_reads check s env groups origin log Q=(true,final) ->log_valid pred nl final ->
 exists rho' next out pout owned ll lf,
 agrees_below origin rho rho' /\origin<=next /\bounded_state next out /\
 models pred nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning pred rho'(h(freeze out))(wmem w)pout /\joins(fun _=>False)owned pout /\
 Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Model Wf State Env Vars Scope Shape Locals Source Keep Run Valid.
 destruct(@source_grouped_reads_compile pred nl rho check s w env groups origin
 Sound Model State Env Vars Scope Shape Locals Source)as[owned[Formula Sub]].
 destruct(@produce_mixed_sound pred nl rho check(clear_ordinary_context s)w
 (compile_grouped_reads check s env groups origin)origin(fun _=>False)owned log Q final
 Sound(clear_ordinary_context_model Model)Wf(clear_ordinary_context_bounded State)
 (@compile_grouped_reads_bounded check s env groups origin)
 ltac:(intros a F; contradiction)ltac:(intros a F; contradiction)Formula Sub
 ltac:(intros a H F; contradiction)Keep Run Valid)
 as[rho'[next[out[pout[ll[lf Facts]]]]]].
 exists rho',next,out,pout,owned,ll,lf; exact Facts.
Qed.
Theorem consume_grouped_context_sound pred nl rho cert check keep loc s w env groups origin plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->bounded_state origin s ->
 below origin(terms_vars env) ->below origin(arguments_vars(flatten_groups groups)) ->arguments_scoped(length env)(flatten_groups groups) ->
 preserves_log Q ->consume_grouped_context pred nl cert check keep loc s env groups origin plan log Q=(true,final) ->log_valid pred nl final ->
 exists pc out ll lf,subperm pc(wperm w) /\
 mixed_meaning pred nl rho[]w(compile_grouped_reads check s env groups origin)pc /\source_groups nl rho env w groups /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf State Env Vars Scope Keep Run Valid.
 destruct(@consume_mixed_sound pred nl rho cert check keep loc s w(compile_grouped_reads check s env groups origin)plan log Q final
 Sound Policy Model Wf Keep Run Valid)as[pc[out[ll[lf[Sub[Formula Rest]]]]]].
 exists pc,out,ll,lf; split; [exact Sub|]. split; [exact Formula|]. split; [|exact Rest].
 eapply compiled_grouped_reads_source; eassumption.
Qed.
