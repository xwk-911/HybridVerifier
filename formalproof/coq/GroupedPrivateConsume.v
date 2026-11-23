From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions MixedMatching MixedConsumeCPS MixedClosure ElaborationClosure ReadArguments ArgumentCoverage
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningDelta InitializedLoadCoverage RefiningWitnesses RefiningExplicitConsume
 ResourceCaseAlgebra MixedViewCompilation GroupedReadArguments GroupedReadCompilation.
Import ListNotations.
Set Implicit Arguments.
Definition open_grouped_transfer context groups p :=quote_case_nls(group_atoms groups(refined_arguments p))
 (ResourceCase(refinement_delta(h(freeze context))(h(freeze(refined_context p))))
 (fun values=>Forall(fun v=>v<>0)values)(refined_tests p)).
Lemma open_grouped_transfer_meaning pred nl rho w context groups p pc :
 mixed_meaning pred nl rho[]w(open_grouped_transfer context groups p)pc <->
 group_values_hold nl w groups(terms_denote rho(refined_arguments p)) /\
 heap_meaning pred rho(refinement_delta(h(freeze context))(h(freeze(refined_context p))))(wmem w)pc /\
 refined_arguments_hold rho p.
Proof.
 unfold open_grouped_transfer; rewrite quote_case_nls_meaning,group_atoms_meaning.
 unfold case_meaning; cbn[case_relation case_terms case_resources]; unfold terms_denote; rewrite Forall_map.
 unfold refined_arguments_hold; tauto.
Qed.
Definition grouped_path_vc pred nl loc s groups p :=HVC loc(freeze s)(mixed_goal pred nl(open_grouped_path groups p)).
Definition certified_grouped_state pred nl loc s groups p :=
 with_heaps(State(freeze s)(grouped_path_vc pred nl loc s groups p::vcs s))
 (h(freeze(refined_context p)))(hopt(freeze s)).
Definition consume_grouped_path pred nl cert check loc context groups p s plan log Q :=
 consume_mixed pred nl cert check(fun _=>true)loc(certified_grouped_state pred nl loc s groups p)
 (open_grouped_transfer context groups p)plan(grouped_path_vc pred nl loc s groups p::log)Q.
Lemma consume_grouped_path_keeps pred nl cert check loc context groups p s plan log Q :
 preserves_log Q ->forall vc,In vc log ->In vc(snd(consume_grouped_path pred nl cert check loc context groups p s plan log Q)).
Proof. intros Keep vc Member; apply consume_mixed_keeps_log; [exact Keep|right; exact Member]. Qed.
Lemma consume_grouped_path_certificate pred nl rho cert check loc context groups p s w plan log Q final :
 models pred nl rho s w ->preserves_log Q ->
 consume_grouped_path pred nl cert check loc context groups p s plan log Q=(true,final) ->log_valid pred nl final ->
 exists owned,subperm owned(wperm w) /\mixed_meaning pred nl rho[]w(open_grouped_path groups p)owned.
Proof.
 intros Model Keep Run Valid.
 assert(In(grouped_path_vc pred nl loc s groups p)final)as Member.
 { pose proof(@consume_mixed_keeps_log pred nl cert check(fun _=>true)loc
   (certified_grouped_state pred nl loc s groups p)(open_grouped_transfer context groups p)plan
   (grouped_path_vc pred nl loc s groups p::log)Q Keep(grouped_path_vc pred nl loc s groups p)(or_introl eq_refl))as InFinal.
   change(In(grouped_path_vc pred nl loc s groups p)(snd(consume_grouped_path pred nl cert check loc context groups p s plan log Q)))in InFinal.
   rewrite Run in InFinal; exact InFinal. }
 apply Forall_forall with(x:=grouped_path_vc pred nl loc s groups p)in Valid; [exact(Valid rho w Model)|exact Member].
Qed.
Theorem consume_grouped_path_resources pred nl rho cert check loc context groups p s w plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 extends_refined_heap(h(freeze context))(h(freeze(refined_context p))) ->
 Forall storage_resource(refinement_delta(h(freeze context))(h(freeze(refined_context p)))) ->
 preserves_log Q ->consume_grouped_path pred nl cert check loc context groups p s plan log Q=(true,final) ->log_valid pred nl final ->
 exists pc retained out ll lf,
 group_values_hold nl w groups(terms_denote rho(refined_arguments p)) /\subperm pc(wperm w) /\
 heap_meaning pred rho(refinement_delta(h(freeze context))(h(freeze(refined_context p))))(wmem w)pc /\
 heap_meaning pred rho(refinement_base(h(freeze context))(h(freeze(refined_context p))))(wmem w)retained /\
 heap_meaning pred rho(h(freeze context))(wmem w)retained /\disjoint pc retained /\
 subperm retained(wperm(transfer w pc)) /\symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Origin Init Keep Run Valid.
 destruct(@consume_grouped_path_certificate pred nl rho cert check loc context groups p s w plan log Q final
 Model Keep Run Valid)as[owned[SubFull Full]].
 apply open_grouped_path_meaning in Full as[NL[Heap Tests]].
 assert(models pred nl rho(certified_grouped_state pred nl loc s groups p)w)as Certified.
 { destruct Model as[Old Rest]; split; [exists owned; auto|exact Rest]. }
 destruct(@consume_mixed_sound pred nl rho cert check(fun _=>true)loc
 (certified_grouped_state pred nl loc s groups p)w(open_grouped_transfer context groups p)plan
 (grouped_path_vc pred nl loc s groups p::log)Q final Sound Policy Certified Wf Keep Run Valid)
 as[pc[out[ll[lf[Sub[Target[After[Wout[Next[VL VF]]]]]]]]]].
 apply open_grouped_transfer_meaning in Target as[NL'[Delta Tests']].
 destruct(@refined_heap_partition_meaning pred rho(h(freeze context))(h(freeze(refined_context p)))(wmem w)owned Origin Heap)
 as[pd[pb[Hd[Hb[Ho[Apart Join]]]]]].
 pose proof(@storage_heap_footprint_unique pred rho
 (refinement_delta(h(freeze context))(h(freeze(refined_context p))))(wmem w)pc pd Init Delta Hd)as Equal.
 assert(disjoint pc pb)as Disjoint by(intros a A B; apply(Apart a); [apply Equal,A|exact B]).
 assert(subperm pb(wperm(transfer w pc)))as Retained.
 { intros a Own; split; [apply SubFull,Join; right; exact Own|intro Taken; exact(Disjoint a Taken Own)]. }
 exists pc,pb,out,ll,lf; split; [exact NL|]. split; [exact Sub|].
 split; [exact Delta|]. split; [exact Hb|]. split; [exact Ho|]. split; [exact Disjoint|].
 split; [exact Retained|]. split; [exact After|]. split; [exact Wout|auto].
Qed.
Lemma witness_grouped_path_meaning pred nl rho w start witnesses groups p owned :
 mixed_meaning pred nl rho[]w(open_grouped_path groups(witness_path start witnesses p))owned <->
 mixed_meaning pred nl(env_valuation start rho(terms_denote rho witnesses))[]w(open_grouped_path groups p)owned.
Proof.
 rewrite !open_grouped_path_meaning; cbn[refined_arguments witness_path refined_context refined_tests freeze with_heaps h].
 rewrite witness_terms_meaning,witness_heap_meaning; unfold refined_arguments_hold; cbn[refined_tests witness_path].
 rewrite witness_tests_meaning; reflexivity.
Qed.
Lemma witnessed_grouped_path_closed pred nl rho w start witnesses groups p owned :
 start<=refined_next p ->below(refined_next p)(hformula_vars(open_grouped_path groups p)) ->
 length witnesses=refined_next p-start ->
 mixed_meaning pred nl rho[]w(open_grouped_path groups(witness_path start witnesses p))owned ->
 mixed_meaning pred nl rho[]w(close_grouped_path start groups p)owned.
Proof.
 intros Le Bound Arity Formula; apply witness_grouped_path_meaning in Formula.
 apply(@closed_grouped_path_meaning pred nl rho w start groups p owned Le Bound).
 exists(env_valuation start rho(terms_denote rho witnesses)); split; [apply env_valuation_agrees|].
 apply open_grouped_path_meaning in Formula; exact Formula.
Qed.
Definition consume_grouped_choice pred nl cert check loc context env groups start choice witnesses s plan log Q :=
 match nth_error(expand_refining_arguments check context env(flatten_groups groups)start)choice with
 |None=>(false,log)
 |Some p=>if Nat.eqb(length witnesses)(refined_next p-start)
   then consume_grouped_path pred nl cert check loc context groups(witness_path start witnesses p)s plan log Q
   else(false,log)end.
Theorem consume_grouped_choice_sound pred nl rho cert check loc context env groups start choice witnesses s w plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 models pred nl rho context w ->bounded_state start context ->below start(terms_vars env) ->below start(arguments_vars(flatten_groups groups)) ->
 arguments_scoped(length env)(flatten_groups groups) ->preserves_log Q ->
 consume_grouped_choice pred nl cert check loc context env groups start choice witnesses s plan log Q=(true,final) ->
 log_valid pred nl final ->exists owned pc retained out ll lf,
 mixed_meaning pred nl rho[]w(compile_grouped_reads check context env groups start)owned /\subperm owned(wperm w) /\
 source_groups nl rho env w groups /\subperm pc(wperm w) /\
 (exists p,nth_error(expand_refining_arguments check context env(flatten_groups groups)start)choice=Some p /\
 length witnesses=refined_next p-start /\
 heap_meaning pred rho(refinement_delta(h(freeze context))(h(freeze(refined_context(witness_path start witnesses p)))))(wmem w)pc) /\
 heap_meaning pred rho(h(freeze context))(wmem w)retained /\disjoint pc retained /\subperm retained(wperm(transfer w pc)) /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Context State Env Vars Scope Keep Run Valid; unfold consume_grouped_choice in Run.
 destruct(nth_error(expand_refining_arguments check context env(flatten_groups groups)start)choice)as[p|]eqn:Choice; [|discriminate].
 destruct(Nat.eqb(length witnesses)(refined_next p-start))eqn:Arity; [apply Nat.eqb_eq in Arity|discriminate].
 assert(In p(expand_refining_arguments check context env(flatten_groups groups)start))as Member by(eapply nth_error_In; exact Choice).
 destruct(@consume_grouped_path_certificate pred nl rho cert check loc context groups(witness_path start witnesses p)s w plan log Q final
 Model Keep Run Valid)as[owned[SubFull Full]].
 assert(mixed_meaning pred nl rho[]w(compile_grouped_reads check context env groups start)owned)as Closed.
 { apply close_grouped_paths_member; exists p; split; [exact Member|].
   destruct(@refining_arguments_bounded(flatten_groups groups)check context env start p State Env Vars Member)as[Le[St[Vt Tt]]].
   eapply witnessed_grouped_path_closed; [exact Le|eapply open_grouped_path_bounded; eassumption|exact Arity|exact Full]. }
 assert(source_groups nl rho env w groups)as Source by(eapply compiled_grouped_reads_source; eassumption).
 pose proof(@witnessed_arguments_origin check context env(flatten_groups groups)start p witnesses State Member)as Origin.
 assert(extends_refined_heap(h(freeze context))(h(freeze(refined_context(witness_path start witnesses p)))))as Ext.
 { destruct Origin as[d[b[E[I R]]]]; exists d,b; auto. }
 pose proof(read_origin_delta_initialized Origin)as Initialized.
 assert(Forall storage_resource(refinement_delta(h(freeze context))(h(freeze(refined_context(witness_path start witnesses p))))))as Init.
 { eapply Forall_impl; [|exact Initialized]; intros r H; destruct r as[[a T[v|]]|id args]; cbn in *; tauto. }
 destruct(@consume_grouped_path_resources pred nl rho cert check loc context groups(witness_path start witnesses p)s w plan log Q final
 Sound Policy Model Wf Ext Init Keep Run Valid)
 as[pc[retained[out[ll[lf[NL[Sub[Delta[Base[Old[Apart[Retained[After[Wout[Next[VL VF]]]]]]]]]]]]]]]].
 exists owned,pc,retained,out,ll,lf; split; [exact Closed|]. split; [exact SubFull|]. split; [exact Source|].
 split; [exact Sub|]. split; [exists p; auto|]. split; [exact Old|]. split; [exact Apart|]. split; [exact Retained|].
 split; [exact After|]. split; [exact Wout|auto].
Qed.
