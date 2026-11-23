From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders ResourceProduction Expand ControlExpansion
 BoundReadExpressions ReadArguments ArgumentCoverage SourceArgumentCompilation MixedAssertions MixedClosure MixedReadExpansion
 RefiningLoad RefiningExpressions RefiningControl RefiningArguments RefiningHeapOrigin RefiningContextNL
 ResourceCaseAlgebra MixedResourceCases MixedViewCompilation GroupedReadArguments.
Import ListNotations.
Set Implicit Arguments.
Definition grouped_path_case p :=ResourceCase(h(freeze(refined_context p)))
 (fun values=>Forall(fun v=>v<>0)values)(refined_tests p).
Definition open_grouped_path groups p :=quote_case_nls(group_atoms groups(refined_arguments p))(grouped_path_case p).
Definition close_grouped_path origin groups p :=close_mixed origin(refined_next p-origin)(open_grouped_path groups p).
Fixpoint close_grouped_paths origin groups paths :=match paths with
 |[]=>HPhi(QAtom(QRelation(fun _=>False)[]))
 |p::ps=>HOr(close_grouped_path origin groups p)(close_grouped_paths origin groups ps)end.
Definition compile_grouped_reads check s env groups origin :=
 close_grouped_paths origin groups(expand_refining_arguments check s env(flatten_groups groups)origin).
Lemma open_grouped_path_meaning pred nl rho w groups p owned :
 mixed_meaning pred nl rho[]w(open_grouped_path groups p)owned <->
 group_values_hold nl w groups(terms_denote rho(refined_arguments p)) /\
 heap_meaning pred rho(h(freeze(refined_context p)))(wmem w)owned /\refined_arguments_hold rho p.
Proof.
 unfold open_grouped_path; rewrite quote_case_nls_meaning,group_atoms_meaning.
 unfold grouped_path_case,case_meaning; cbn[case_relation case_terms case_resources].
 unfold terms_denote; rewrite Forall_map; unfold refined_arguments_hold; tauto.
Qed.
Lemma open_grouped_path_bounded n groups p :bounded_state n(refined_context p) ->
 below n(terms_vars(refined_arguments p)) ->below n(terms_vars(refined_tests p)) ->
 below n(hformula_vars(open_grouped_path groups p)).
Proof.
 intros State Values Tests; apply quote_case_nls_bounded; [unfold case_vars,grouped_path_case; cbn|apply group_atoms_bounded,Values].
 apply below_app; split; [apply bound_h,State|exact Tests].
Qed.
Lemma closed_grouped_path_meaning pred nl rho w origin groups p owned :
 origin<=refined_next p ->below(refined_next p)(hformula_vars(open_grouped_path groups p)) ->
 mixed_meaning pred nl rho[]w(close_grouped_path origin groups p)owned <->
 exists rho',agrees_below origin rho rho' /\group_values_hold nl w groups(terms_denote rho'(refined_arguments p)) /\
 heap_meaning pred rho'(h(freeze(refined_context p)))(wmem w)owned /\refined_arguments_hold rho' p.
Proof.
 intros Le Bound; unfold close_grouped_path; rewrite close_mixed_meaning by
 (replace(origin+(refined_next p-origin))with(refined_next p)by lia; exact Bound).
 unfold expanded_mixed_meaning; setoid_rewrite open_grouped_path_meaning; reflexivity.
Qed.
Lemma close_grouped_paths_member pred nl rho w origin groups ps owned :
 mixed_meaning pred nl rho[]w(close_grouped_paths origin groups ps)owned <->
 exists p,In p ps /\mixed_meaning pred nl rho[]w(close_grouped_path origin groups p)owned.
Proof.
 induction ps as[|p ps IH]; cbn[mixed_meaning close_grouped_paths]; [cbn; unfold pure; firstorder|].
 rewrite IH; split.
 - intros[H|[q[Member H]]]; [exists p|exists q]; cbn; auto.
 - intros[q[[<-|Member]H]]; [left; exact H|right; exists q; auto].
Qed.
Lemma compile_grouped_reads_bounded check s env groups origin :
 below origin(hformula_vars(compile_grouped_reads check s env groups origin)).
Proof.
 unfold compile_grouped_reads; induction(expand_refining_arguments check s env(flatten_groups groups)origin)as[|p ps IH]; cbn.
 - intros x F; contradiction.
 - apply below_app; split; [apply close_mixed_bounded|exact IH].
Qed.
Theorem source_grouped_reads_compile pred nl rho check s w env groups origin :
 symcheck_sound check ->models pred nl rho s w ->bounded_state origin s ->
 below origin(terms_vars env) ->below origin(arguments_vars(flatten_groups groups)) ->arguments_scoped(length env)(flatten_groups groups) ->
 Forall storage_resource(h(freeze s)) ->argument_locals_covered(gamma(freeze s))env(flatten_groups groups) ->
 source_groups nl rho env w groups ->exists owned,
 mixed_meaning pred nl rho[]w(compile_grouped_reads check s env groups origin)owned /\subperm owned(wperm w).
Proof.
 intros Sound Model State Env Vars Scope Shape Locals Source; apply source_groups_flat in Source as[values[Eval NL]].
 destruct(@refining_arguments_coverage(flatten_groups groups)pred nl rho check s w env origin values
 Sound Model State Env Vars Scope Shape Locals Eval)as[rho'[p[Agree[Member[Tests[Out Values]]]]]].
 destruct(proj1 Out)as[owned[Sub Heap]]; exists owned; split; [|exact Sub].
 apply close_grouped_paths_member; exists p; split; [exact Member|].
 destruct(@refining_arguments_bounded(flatten_groups groups)check s env origin p State Env Vars Member)as[Le[St[Vt Tt]]].
 apply(@closed_grouped_path_meaning pred nl rho w origin groups p owned Le
 (@open_grouped_path_bounded _ groups p St Vt Tt)); exists rho'; split; [exact Agree|].
 split; [rewrite Values; exact NL|auto].
Qed.
Theorem compiled_grouped_reads_source pred nl rho check s w env groups origin owned :
 symcheck_sound check ->models pred nl rho s w ->bounded_state origin s ->
 below origin(terms_vars env) ->below origin(arguments_vars(flatten_groups groups)) ->arguments_scoped(length env)(flatten_groups groups) ->
 mixed_meaning pred nl rho[]w(compile_grouped_reads check s env groups origin)owned ->subperm owned(wperm w) ->
 source_groups nl rho env w groups.
Proof.
 intros Sound Model State Env Vars Scope Formula Sub; apply close_grouped_paths_member in Formula as[p[Member Formula]].
 destruct(@refining_arguments_bounded(flatten_groups groups)check s env origin p State Env Vars Member)as[Le[St[Vt Tt]]].
 apply(@closed_grouped_path_meaning pred nl rho w origin groups p owned Le
 (@open_grouped_path_bounded _ groups p St Vt Tt))in Formula.
 destruct Formula as[rho'[Agree[NL[Heap Tests]]]].
 assert(models pred nl rho' s w)as Old.
 { apply(@snapshot_agree pred nl rho rho'(freeze s)w(bounded_agreement State Agree)); exact Model. }
 assert(models pred nl rho'(refined_context p)w)as Out.
 { eapply heap_update_only_model; [eapply refining_arguments_shell; exact Member|exact Old|exact Heap|exact Sub]. }
 apply source_groups_flat; exists(terms_denote rho'(refined_arguments p)); split; [|exact NL].
 apply(@arguments_evaluate_below_agree(flatten_groups groups)env origin rho rho' w _ Scope Env Vars Agree).
 exact(@refining_arguments_correct(flatten_groups groups)pred nl rho' check s w env origin p Sound Member Tests Out).
Qed.
Theorem grouped_reads_equivalent pred nl rho check s w env groups origin :
 symcheck_sound check ->models pred nl rho s w ->bounded_state origin s ->
 below origin(terms_vars env) ->below origin(arguments_vars(flatten_groups groups)) ->arguments_scoped(length env)(flatten_groups groups) ->
 Forall storage_resource(h(freeze s)) ->argument_locals_covered(gamma(freeze s))env(flatten_groups groups) ->
 (source_groups nl rho env w groups <->exists owned,
 mixed_meaning pred nl rho[]w(compile_grouped_reads check s env groups origin)owned /\subperm owned(wperm w)).
Proof.
 intros Sound Model State Env Vars Scope Shape Locals; split.
 - eapply source_grouped_reads_compile; eassumption.
 - intros[owned[Formula Sub]]; eapply compiled_grouped_reads_source; eassumption.
Qed.
Theorem compiled_grouped_reads_partition pred nl rho check s w env groups origin owned :
 bounded_state origin s ->below origin(terms_vars env) ->below origin(arguments_vars(flatten_groups groups)) ->
 mixed_meaning pred nl rho[]w(compile_grouped_reads check s env groups origin)owned ->
 exists rho' p added retained,agrees_below origin rho rho' /\
 In p(expand_refining_arguments check s env(flatten_groups groups)origin) /\
 group_values_hold nl w groups(terms_denote rho'(refined_arguments p)) /\
 heap_meaning pred rho'(refinement_delta(h(freeze s))(h(freeze(refined_context p))))(wmem w)added /\
 heap_meaning pred rho'(refinement_base(h(freeze s))(h(freeze(refined_context p))))(wmem w)retained /\
 heap_meaning pred rho'(h(freeze s))(wmem w)retained /\disjoint added retained /\joins added retained owned.
Proof.
 intros State Env Vars Formula; apply close_grouped_paths_member in Formula as[p[Member Formula]].
 destruct(@refining_arguments_bounded(flatten_groups groups)check s env origin p State Env Vars Member)as[Le[St[Vt Tt]]].
 apply(@closed_grouped_path_meaning pred nl rho w origin groups p owned Le
 (@open_grouped_path_bounded _ groups p St Vt Tt))in Formula.
 destruct Formula as[rho'[Agree[NL[Heap Tests]]]].
 destruct(@refining_arguments_footprints pred rho' check s env(flatten_groups groups)origin p(wmem w)owned Member Heap)
 as[added[retained[Delta[Base[Old[Apart Join]]]]]].
 exists rho',p,added,retained; split; [exact Agree|]. split; [exact Member|]. split; [exact NL|].
 split; [exact Delta|]. split; [exact Base|]. split; [exact Old|auto].
Qed.
