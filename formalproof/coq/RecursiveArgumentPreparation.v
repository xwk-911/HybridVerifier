From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadPredicateDeclarations
 RecursiveReadPredicates PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax
 SourceExposureCoverage IndexedSymbolicUnfold VerifiedSymbolicUnfold AutomaticPredicateExposure
 BoundReadExpressions ReadArguments ArgumentCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure CheckedArgumentExposure.
Import ListNotations.
Set Implicit Arguments.
Definition prepare_recursive_arguments fuel check actual_check table nl s env es start loc log K :=
 unfold_predicates fuel actual_check table s start log(fun next out ll=>
 check_argument_exposure(recursive_read_predicates check table nl)out env es loc ll
 (fun checked logs=>K next checked(expand_refining_arguments actual_check checked env es next)logs)).
Theorem prepare_recursive_arguments_keeps fuel check actual_check table nl s env es start loc log K :
 (forall next out paths ll v,In v ll ->In v(snd(K next out paths ll))) ->forall v,In v log ->
 In v(snd(prepare_recursive_arguments fuel check actual_check table nl s env es start loc log K)).
Proof.
 intros Keep; apply unfold_predicates_keeps; intros next out ll; apply check_argument_exposure_keeps.
 intros checked logs; apply Keep.
Qed.
Theorem prepare_recursive_arguments_sound fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args start,length args=read_predicate_arity(table id) ->below start(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))start) ->
 forall rho s w start owned env es values reads loc log K final,
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 below start(terms_vars env) ->below start(arguments_vars es) ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze s))(wmem w)owned ->subperm owned(wperm w) ->
 argument_reads rho env w es values reads ->
 (forall next out paths ll v,In v ll ->In v(snd(K next out paths ll))) ->
 prepare_recursive_arguments fuel check actual_check table nl s env es start loc log K=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho1 next checked ll lf rho2 path,
 agrees_below start rho rho1 /\start<=next /\bounded_state next checked /\
 models(recursive_read_predicates check table nl)nl rho1 checked w /\heap_wf(freeze checked) /\
 heap_meaning(recursive_read_predicates check table nl)rho1(h(freeze checked))(wmem w)owned /\
 K next checked(expand_refining_arguments actual_check checked env es next)ll=(true,lf) /\
 log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf /\
 agrees_below start rho rho2 /\agrees_below next rho1 rho2 /\
 In path(expand_refining_arguments actual_check checked env es next) /\refined_arguments_hold rho2 path /\
 models(recursive_read_predicates check table nl)nl rho2(refined_context path)w /\terms_denote rho2(refined_arguments path)=values /\
 heap_meaning(recursive_read_predicates check table nl)rho2(h(freeze(refined_context path)))(wmem w)(trace_footprint owned reads) /\
 trace_addresses_visible rho2(h(freeze(refined_context path)))reads.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho s w start owned env es values reads loc log K final
 Model Wf Bound Env Vars Heap Sub Trace Keep Run Valid.
 unfold prepare_recursive_arguments in Run.
 assert(forall next,preserves_log(fun out ll=>check_argument_exposure(recursive_read_predicates check table nl)out env es loc ll
 (fun checked logs=>K next checked(expand_refining_arguments actual_check checked env es next)logs)))as KeepTail.
 { intros next out ll; apply check_argument_exposure_keeps; intros checked logs; apply Keep. }
 destruct(@unfold_predicates_sound fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho s w start owned log _ final Model Wf Bound Heap Sub KeepTail Run Valid)
 as[rho1[next[out[local_log[local_final[A1[Le[B1[M1[W1[H1[Step[V1 V2]]]]]]]]]]]]].
 assert(argument_reads rho1 env w es values reads)as Trace1 by(eapply argument_reads_agree; eassumption).
 destruct(@checked_arguments_exact(recursive_read_predicates check table nl)nl rho1 actual_check out w env es next owned values reads loc
 local_log(fun checked logs=>K next checked(expand_refining_arguments actual_check checked env es next)logs)local_final
 ActualSound M1 B1(@below_mono start next _ Le Env)(@below_mono start next _ Le Vars)H1 Sub Trace1
 ltac:(intros checked logs; apply Keep)Step V2)
 as[checked[ll[rho2[path[Freeze[KRun[Vll[A2[Member Rest]]]]]]]]].
 exists rho1,next,checked,ll,local_final,rho2,path; split; [exact A1|]. split; [exact Le|].
 split; [unfold bounded_state; rewrite Freeze; exact B1|]. split; [unfold models; rewrite Freeze; exact M1|].
 split; [rewrite Freeze; exact W1|]. split; [rewrite Freeze; exact H1|].
 split; [exact KRun|]. split; [exact Vll|]. split; [exact V2|]. split.
 - intros x Lt; rewrite(A2 x ltac:(lia)); exact(A1 x Lt).
 - split; [exact A2|]. split; [exact Member|exact Rest].
Qed.
