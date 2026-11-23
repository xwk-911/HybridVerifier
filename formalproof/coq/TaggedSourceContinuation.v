From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
From HybridQCP Require Import ReadSourceInstantiation ReadInstantiationProperties ReadInstantiationCompilation CertifiedTaggedSourceConsume CertifiedTaggedSourceExit.
From HybridQCP Require Import TaggedSourceInstantiation.
Import ListNotations.
Set Implicit Arguments.
Definition tagged_continuation_bound start out :=
 Nat.max start (S(fold_right Nat.max 0(snapshot_vars(freeze out)))).
Lemma symbol_below_maximum xs x :In x xs ->x<=fold_right Nat.max 0 xs.
Proof.
 induction xs as[|a rest IH]; cbn; [contradiction|]. intros[<-|Member];
 [apply Nat.le_max_l|eapply Nat.le_trans; [apply IH,Member|apply Nat.le_max_r]].
Qed.
Lemma tagged_continuation_bounded start out :
 start<=tagged_continuation_bound start out /\bounded_state(tagged_continuation_bound start out)out.
Proof.
 split; [apply Nat.le_max_l|]. intros x Member.
 pose proof(symbol_below_maximum _ _ Member).
 unfold tagged_continuation_bound; pose proof(Nat.le_max_r start(S(fold_right Nat.max 0(snapshot_vars(freeze out))))); lia.
Qed.
Definition resuming_tagged_source_transfer pred nl rho w start logical private reads Q :=exists rho' next out ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\
 subperm(read_logical_permission logical(union_perm logical private)reads)(wperm w) /\
 symbolic_models pred rho'(freeze out)(transfer w(read_logical_permission logical(union_perm logical private)reads)) /\
 heap_wf(freeze out) /\hopt(freeze out)=[] /\heap_meaning pred rho'(h(freeze out))(wmem w)private /\
 subperm private(wperm(transfer w(read_logical_permission logical(union_perm logical private)reads))) /\
 Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Lemma tagged_source_transfer_resumes pred nl rho w start logical private reads Q :
 tagged_source_transfer pred nl rho w start logical private reads(fun out ll=>Q(tagged_continuation_bound start out)out ll) ->
 resuming_tagged_source_transfer pred nl rho w start logical private reads Q.
Proof.
 intros(rho' & out & ll & lf & Agree & Sub & Model & Wf & Empty & Private & Retained & Run & VL & VF).
 destruct(tagged_continuation_bounded start out)as[Le Bound].
 exists rho',(tagged_continuation_bound start out),out,ll,lf.
 split; [exact Agree|]; split; [exact Le|]; split; [exact Bound|]; split; [exact Sub|]; split; [exact Model|];
 split; [exact Wf|]; split; [exact Empty|]; split; [exact Private|]; split; [exact Retained|]; split; [exact Run|]; split; assumption.
Qed.
Definition consume_resuming_tagged_source fuel check actual_check table nl cert keep context args f start loc log Q :=
 consume_instantiated_tagged_source fuel check actual_check table nl cert keep context args f start loc log
 (fun out ll=>Q(tagged_continuation_bound start out)out ll).
Lemma consume_resuming_tagged_source_keeps fuel check actual_check table nl cert keep context args f start loc log Q :
 (forall next,preserves_log(Q next)) ->forall v,In v log ->In v(snd(consume_resuming_tagged_source fuel check actual_check table nl cert keep context args f start loc log Q)).
Proof. intros Keep v Member; apply consume_instantiated_tagged_source_keeps; [intros out ll; apply Keep|exact Member]. Qed.
Theorem consume_resuming_tagged_source_sound fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w env f start cert keep loc log Q final,
 policy_sound(recursive_read_predicates check table nl)cert ->
 models(recursive_read_predicates check table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 (forall next,preserves_log(Q next)) ->
 consume_resuming_tagged_source fuel check actual_check table nl cert keep context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists owned logical private reads,
 mixed_meaning(recursive_read_predicates check table nl)nl rho[]w(compile_seeded_source check context env f start)owned /\subperm owned(wperm w) /\
 source_value_trace(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical reads /\
 read_source_meaning(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical /\
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze context))(wmem w)private /\disjoint logical private /\
 resuming_tagged_source_transfer(recursive_read_predicates check table nl)nl rho w start logical private reads Q.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w env f start cert keep loc log Q final
 Policy Model Wf State Env Vars Keep Run Valid.
 destruct(@consume_instantiated_tagged_source_sound fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho context w env f start cert keep loc log(fun out ll=>Q(tagged_continuation_bound start out)out ll)final
 Policy Model Wf State Env Vars ltac:(intros out ll; apply Keep)Run Valid)
 as(owned & logical & private & reads & Formula & Sub & Trace & Meaning & Private & Apart & Transfer).
 exists owned,logical,private,reads; split; [exact Formula|]; split; [exact Sub|]; split; [exact Trace|]; split; [exact Meaning|];
 split; [exact Private|]; split; [exact Apart|]; apply tagged_source_transfer_resumes,Transfer.
Qed.
