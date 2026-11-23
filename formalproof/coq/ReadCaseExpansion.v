From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders ResourceProduction Expand ControlExpansion BoundReadExpressions ReadArguments ArgumentCoverage
 RefiningLoad RefiningExpressions RefiningControl RefiningArguments RefiningHeapOrigin RefiningContextNL
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments.
Import ListNotations.
Set Implicit Arguments.
Definition expand_read_case check context c start :=expand_refining_arguments check context[](read_case_arguments c)start.
Definition read_case_path_result pred nl rho w c path logical_owned :=
 read_case_values pred nl w c(terms_denote rho(refined_arguments path))logical_owned /\refined_arguments_hold rho path.
Theorem read_case_expansion_bounded check context c start path :bounded_state start context ->below start(read_case_vars c) ->
 In path(expand_read_case check context c start) ->
 start<=refined_next path /\bounded_state(refined_next path)(refined_context path) /\
 below(refined_next path)(terms_vars(refined_arguments path)) /\below(refined_next path)(terms_vars(refined_tests path)).
Proof.
 intros State Vars Member; eapply(@refining_arguments_bounded(read_case_arguments c)check context[]start path); [exact State|intros x F; contradiction|rewrite read_case_arguments_vars; exact Vars|exact Member].
Qed.
Theorem source_read_case_expands pred nl rho check context w c start logical_owned :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->below start(read_case_vars c) ->read_case_scoped 0 c ->
 Forall storage_resource(h(freeze context)) ->argument_locals_covered(gamma(freeze context))[](read_case_arguments c) ->
 read_case_meaning pred nl rho[]w c logical_owned ->
 exists rho' path,agrees_below start rho rho' /\In path(expand_read_case check context c start) /\
 models pred nl rho'(refined_context path)w /\read_case_path_result pred nl rho' w c path logical_owned.
Proof.
 intros Sound Model State Vars Scope Shape Locals Source; apply read_case_arguments_meaning in Source as[values[Eval Result]].
 destruct(@refining_arguments_coverage(read_case_arguments c)pred nl rho check context w[]start values
 Sound Model State ltac:(intros x F; contradiction)ltac:(rewrite read_case_arguments_vars; exact Vars)
 (read_case_arguments_scoped Scope)Shape Locals Eval)as[rho'[path[Agree[Member[Tests[Out Values]]]]]].
 exists rho',path; split; [exact Agree|]. split; [exact Member|]. split; [exact Out|].
 split; [rewrite Values; exact Result|exact Tests].
Qed.
Theorem expanded_read_case_source pred nl rho rho' check context w c start path logical_owned :
 symcheck_sound check ->bounded_state start context ->below start(read_case_vars c) ->read_case_scoped 0 c ->
 agrees_below start rho rho' ->In path(expand_read_case check context c start) ->
 models pred nl rho'(refined_context path)w ->read_case_path_result pred nl rho' w c path logical_owned ->
 read_case_meaning pred nl rho[]w c logical_owned.
Proof.
 intros Sound State Vars Scope Agree Member Out[Result Tests].
 apply read_case_arguments_meaning; exists(terms_denote rho'(refined_arguments path)); split; [|exact Result].
 apply(@arguments_evaluate_below_agree(read_case_arguments c)[]start rho rho' w _ (read_case_arguments_scoped Scope)
 ltac:(intros x F; contradiction)ltac:(rewrite read_case_arguments_vars; exact Vars)Agree).
 eapply refining_arguments_correct; eassumption.
Qed.
Theorem read_case_expansion_equivalent pred nl rho check context w c start logical_owned :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->below start(read_case_vars c) ->read_case_scoped 0 c ->
 Forall storage_resource(h(freeze context)) ->argument_locals_covered(gamma(freeze context))[](read_case_arguments c) ->
 (read_case_meaning pred nl rho[]w c logical_owned <->
 exists rho' path,agrees_below start rho rho' /\In path(expand_read_case check context c start) /\
 models pred nl rho'(refined_context path)w /\read_case_path_result pred nl rho' w c path logical_owned).
Proof.
 intros Sound Model State Vars Scope Shape Locals; split.
 - eapply source_read_case_expands; eassumption.
 - intros[rho'[path[Agree[Member[Out Result]]]]]; eapply expanded_read_case_source; eassumption.
Qed.
Theorem read_case_path_footprints pred rho check context w c start path full_owned :
 In path(expand_read_case check context c start) ->heap_meaning pred rho(h(freeze(refined_context path)))(wmem w)full_owned ->
 subperm full_owned(wperm w) ->exists added retained,
 heap_meaning pred rho(refinement_delta(h(freeze context))(h(freeze(refined_context path))))(wmem w)added /\
 heap_meaning pred rho(refinement_base(h(freeze context))(h(freeze(refined_context path))))(wmem w)retained /\
 heap_meaning pred rho(h(freeze context))(wmem w)retained /\disjoint added retained /\joins added retained full_owned /\
 subperm retained(wperm(transfer w added)).
Proof.
 intros Member Heap Sub; destruct(@refining_arguments_footprints pred rho check context[](read_case_arguments c)start path(wmem w)full_owned Member Heap)
 as[added[retained[Delta[Base[Old[Apart Join]]]]]].
 exists added,retained; split; [exact Delta|]. split; [exact Base|]. split; [exact Old|]. split; [exact Apart|]. split; [exact Join|].
 intros a Own; split; [apply Sub,Join; right; exact Own|intro Taken; exact(Apart a Taken Own)].
Qed.
Definition expand_read_source check context env f start :=match automatic_read_source_cases env f start with
 |None=>[]
 |Some(cases,next)=>flat_map(fun c=>map(fun path=>(c,path))(expand_read_case check context c next))cases end.
Definition read_source_locals_covered context env f start :=match automatic_read_source_cases env f start with
 |None=>False
 |Some(cases,_)=>Forall(fun c=>argument_locals_covered(gamma(freeze context))[](read_case_arguments c))cases end.
Theorem automatic_read_source_coverage pred nl rho check context w env f start logical_owned :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->below start(terms_vars env) ->below start(read_formula_vars f) ->
 read_formula_scoped(length env)f ->Forall storage_resource(h(freeze context)) ->read_source_locals_covered context env f start ->
 read_source_meaning pred nl rho(map(denote rho)env)w f logical_owned ->
 exists rho' c path,agrees_below start rho rho' /\In(c,path)(expand_read_source check context env f start) /\
 models pred nl rho'(refined_context path)w /\read_case_path_result pred nl rho' w c path logical_owned.
Proof.
 intros Sound Model State Env Vars Scope Shape Locals Source.
 destruct(@scoped_source_has_read_cases env f start Scope)as[cases[next Generated]].
 destruct(@automatic_read_cases_bounded env f start cases next Env Vars Generated)as[Le[Bounds Scopes]].
 destruct(proj1(@automatic_read_cases_meaning pred nl rho env f start cases next w logical_owned Env Vars Generated)Source)as[rho1[Ag1[c[Member Case]]]].
 assert(models pred nl rho1 context w)as Model1 by(apply(@snapshot_agree pred nl rho rho1(freeze context)w(bounded_agreement State Ag1)); exact Model).
 unfold read_source_locals_covered in Locals; rewrite Generated in Locals.
 apply Forall_forall with(x:=c)in Bounds; [|exact Member]. apply Forall_forall with(x:=c)in Scopes; [|exact Member].
 apply Forall_forall with(x:=c)in Locals; [|exact Member].
 destruct(@source_read_case_expands pred nl rho1 check context w c next logical_owned Sound Model1(@below_mono start next _ Le State)
 Bounds Scopes Shape Locals Case)as[rho2[path[Ag2[Path[Out Result]]]]].
 exists rho2,c,path; split; [intros x H; rewrite Ag2; [apply Ag1,H|lia]|]. split; [|auto].
 unfold expand_read_source; rewrite Generated; apply in_flat_map; exists c; split; [exact Member|apply in_map,Path].
Qed.
Theorem automatic_read_source_reflection pred nl rho rho' check context w env f start c path logical_owned :
 symcheck_sound check ->bounded_state start context ->below start(terms_vars env) ->below start(read_formula_vars f) ->
 agrees_below start rho rho' ->In(c,path)(expand_read_source check context env f start) ->
 models pred nl rho'(refined_context path)w ->read_case_path_result pred nl rho' w c path logical_owned ->
 read_source_meaning pred nl rho(map(denote rho)env)w f logical_owned.
Proof.
 intros Sound State Env Vars Agree Member Out Result; unfold expand_read_source in Member.
 destruct(automatic_read_source_cases env f start)as[[cases next]|]eqn:Generated; [|contradiction].
 apply in_flat_map in Member as[chosen[Case Member]]; apply in_map_iff in Member as[p[Eq Path]]; inversion Eq; subst.
 destruct(@automatic_read_cases_bounded env f start cases next Env Vars Generated)as[Le[Bounds Scopes]].
 apply Forall_forall with(x:=c)in Bounds; [|exact Case]. apply Forall_forall with(x:=c)in Scopes; [|exact Case].
 apply(@automatic_read_cases_meaning pred nl rho env f start cases next w logical_owned Env Vars Generated).
 exists rho'; split; [exact Agree|]. exists c; split; [exact Case|].
 eapply expanded_read_case_source; [exact Sound|exact(@below_mono start next _ Le State)|exact Bounds|exact Scopes|
 intros x H; reflexivity|exact Path|exact Out|exact Result].
Qed.
