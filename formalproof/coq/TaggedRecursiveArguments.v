From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadPredicateDeclarations
 RecursiveReadPredicates PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax
 SourceExposureCoverage IndexedSymbolicUnfold VerifiedSymbolicUnfold AutomaticPredicateExposure
 BoundReadExpressions ReadArguments ArgumentCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure CheckedArgumentExposure TaggedHeapPartition TaggedHeapRefinement
 TaggedPredicatePreparation TaggedReadPartition.
Import ListNotations.
Set Implicit Arguments.
Definition tagged_argument_paths tags paths :=map(fun path=>
 (path,read_result_tags tags(h(freeze(refined_context path)))))paths.
Definition prepare_tagged_recursive_arguments fuel check actual_check table nl s tags env es start loc log K :=
 unfold_tagged_predicates fuel actual_check table s tags start log(fun next tags out ll=>
 check_argument_exposure(recursive_read_predicates check table nl)out env es loc ll
 (fun checked logs=>K next checked(tagged_argument_paths tags(expand_refining_arguments actual_check checked env es next))logs)).
Theorem prepare_tagged_recursive_arguments_keeps fuel check actual_check table nl s tags env es start loc log K :
 (forall next out paths ll v,In v ll ->In v(snd(K next out paths ll))) ->forall v,In v log ->
 In v(snd(prepare_tagged_recursive_arguments fuel check actual_check table nl s tags env es start loc log K)).
Proof.
 intros Keep; apply unfold_tagged_predicates_keeps; intros next tags1 out ll; apply check_argument_exposure_keeps.
 intros checked logs; apply Keep.
Qed.
Definition tagged_argument_path_model pred nl rho w values reads logical private total pair :=
 let '(path,tags):=pair in
 refined_arguments_hold rho path /\models pred nl rho(refined_context path)w /\
 terms_denote rho(refined_arguments path)=values /\
 heap_meaning pred rho(h(freeze(refined_context path)))(wmem w)(trace_footprint total reads) /\
 trace_addresses_visible rho(h(freeze(refined_context path)))reads /\
 map snd tags=h(freeze(refined_context path)) /\
 heap_meaning pred rho(partition_side true tags)(wmem w)(read_logical_permission logical total reads) /\
 heap_meaning pred rho(partition_side false tags)(wmem w)private /\
 disjoint(read_logical_permission logical total reads)private /\
 joins(read_logical_permission logical total reads)private(trace_footprint total reads).
Theorem prepare_tagged_recursive_arguments_sound fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho s w tags start logical private total env es values reads loc log K final,
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->map snd tags=h(freeze s) ->
 below start(terms_vars env) ->below start(arguments_vars es) ->
 heap_meaning(recursive_read_predicates check table nl)rho(partition_side true tags)(wmem w)logical ->
 heap_meaning(recursive_read_predicates check table nl)rho(partition_side false tags)(wmem w)private ->
 disjoint logical private ->joins logical private total ->subperm total(wperm w) ->
 argument_reads rho env w es values reads ->
 (forall next out paths ll v,In v ll ->In v(snd(K next out paths ll))) ->
 prepare_tagged_recursive_arguments fuel check actual_check table nl s tags env es start loc log K=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho1 next checked unfolded_tags ll lf rho2 pair,
 agrees_below start rho rho1 /\start<=next /\bounded_state next checked /\
 models(recursive_read_predicates check table nl)nl rho1 checked w /\heap_wf(freeze checked) /\
 map snd unfolded_tags=h(freeze checked) /\
 heap_meaning(recursive_read_predicates check table nl)rho1(partition_side true unfolded_tags)(wmem w)logical /\
 heap_meaning(recursive_read_predicates check table nl)rho1(partition_side false unfolded_tags)(wmem w)private /\
 K next checked(tagged_argument_paths unfolded_tags(expand_refining_arguments actual_check checked env es next))ll=(true,lf) /\
 log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf /\
 agrees_below start rho rho2 /\agrees_below next rho1 rho2 /\
 In pair(tagged_argument_paths unfolded_tags(expand_refining_arguments actual_check checked env es next)) /\
 tagged_argument_path_model(recursive_read_predicates check table nl)nl rho2 w values reads logical private total pair.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho s w tags start logical private total env es values reads loc log K final
 Model Wf Bound Shape Env Vars L P D J Sub Trace Keep Run Valid.
 unfold prepare_tagged_recursive_arguments in Run.
 assert(forall next tags out ll v,In v ll ->In v(snd(check_argument_exposure(recursive_read_predicates check table nl)out env es loc ll
 (fun checked logs=>K next checked(tagged_argument_paths tags(expand_refining_arguments actual_check checked env es next))logs))))as KeepTail.
 { intros next tags1 out ll; apply check_argument_exposure_keeps; intros checked logs; apply Keep. }
 destruct(@unfold_tagged_predicates_sound fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho s w tags start logical private total log _ final Model Wf Bound Shape L P D J Sub KeepTail Run Valid)
 as(rho1 & next & out & tags1 & local_log & local_final & A1 & Le & B1 & M1 & W1 & Shape1 & L1 & P1 & H1 & Step & V1 & V2).
 assert(argument_reads rho1 env w es values reads)as Trace1 by(eapply argument_reads_agree; eassumption).
 destruct(@checked_arguments_fixed_partition(recursive_read_predicates check table nl)nl rho1 actual_check out w tags1 env es next logical private total
 values reads loc local_log(fun checked logs=>K next checked(tagged_argument_paths tags1(expand_refining_arguments actual_check checked env es next))logs)local_final
 ActualSound M1 B1 Shape1(@below_mono start next _ Le Env)(@below_mono start next _ Le Vars)L1 P1 D J Sub Trace1
 ltac:(intros checked logs; apply Keep)Step V2)
 as(checked & ll & rho2 & path & Freeze & KRun & Vll & A2 & Member & Result).
 exists rho1,next,checked,tags1,ll,local_final,rho2,(path,read_result_tags tags1(h(freeze(refined_context path)))).
 split; [exact A1|]; split; [exact Le|]; split; [unfold bounded_state; rewrite Freeze; exact B1|].
 split; [unfold models; rewrite Freeze; exact M1|]; split; [rewrite Freeze; exact W1|].
 split; [rewrite Freeze; exact Shape1|]; split; [exact L1|]; split; [exact P1|].
 split; [exact KRun|]; split; [exact Vll|]; split; [exact V2|]; split.
 - intros x Lt; rewrite(A2 x ltac:(lia)); exact(A1 x Lt).
 - split; [exact A2|]; split; [unfold tagged_argument_paths; apply in_map_iff; exists path; auto|exact Result].
Qed.
