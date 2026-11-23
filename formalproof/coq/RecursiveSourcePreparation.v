From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RecursiveSeededPreparation.
Import ListNotations.
Set Implicit Arguments.
Fixpoint prepare_source_cases (action:read_source_case->list hybrid_vc->bool*list hybrid_vc) cases log :=match cases with
 |[] =>(true,log)
 |c::rest=>let '(ok,ll):=action c log in let '(done,final):=prepare_source_cases action rest ll in(ok&&done,final)end.
Lemma prepare_source_cases_keeps action cases :
 (forall c log v,In v log ->In v(snd(action c log))) ->forall log v,In v log ->In v(snd(prepare_source_cases action cases log)).
Proof.
 intro Keep; induction cases as[|c rest IH]; intros log v Member; [exact Member|].
 cbn; pose proof(Keep c log v Member)as Head; destruct(action c log)as[ok ll]; cbn in Head.
 pose proof(IH ll v Head)as Tail; destruct(prepare_source_cases action rest ll); exact Tail.
Qed.
Lemma prepare_source_cases_member pred nl action cases c log final :
 (forall c log v,In v log ->In v(snd(action c log))) ->In c cases ->
 prepare_source_cases action cases log=(true,final) ->log_valid pred nl final ->
 exists before after,action c before=(true,after) /\log_valid pred nl after.
Proof.
 intro Keep; revert log final; induction cases as[|head rest IH]; intros log final Member Run Valid; [contradiction|].
 cbn in Run; destruct(action head log)as[ok ll]eqn:Head; destruct(prepare_source_cases action rest ll)as[done lf]eqn:Tail.
 injection Run as Result Eq; subst lf; apply andb_true_iff in Result as[-> ->].
 destruct Member as[<-|Member]; [exists log,ll; split; [exact Head|]|eapply IH; eassumption].
 eapply valid_sublog; [|exact Valid]; intros v InLog.
 pose proof(@prepare_source_cases_keeps action rest Keep ll v InLog)as Kept; rewrite Tail in Kept; exact Kept.
Qed.
Definition prepare_recursive_source fuel check actual_check table nl context env f start loc log K :=
 match automatic_read_source_cases env f start with
 |None=>(false,log)
 |Some(cases,next)=>prepare_source_cases
 (fun c ll=>prepare_recursive_seeded_case fuel check actual_check table nl context c next loc ll(K c))cases log end.
Theorem prepare_recursive_source_keeps fuel check actual_check table nl context env f start loc log K :
 (forall c rs next checked paths ll v,In v ll ->In v(snd(K c rs next checked paths ll))) ->forall v,In v log ->
 In v(snd(prepare_recursive_source fuel check actual_check table nl context env f start loc log K)).
Proof.
 intros Keep; unfold prepare_recursive_source; destruct(automatic_read_source_cases env f start)as[[cases next]|]; [|auto].
 apply prepare_source_cases_keeps; intros c ll; apply prepare_recursive_seeded_case_keeps,Keep.
Qed.
Theorem prepare_recursive_source_sound fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w env f start logical private reads loc log K final,
 models(recursive_read_predicates check table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 source_value_trace(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical reads ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze context))(wmem w)private ->
 subperm private(wperm w) ->subperm logical(wperm w) ->disjoint logical private ->
 (forall c rs next checked paths ll v,In v ll ->In v(snd(K c rs next checked paths ll))) ->
 prepare_recursive_source fuel check actual_check table nl context env f start loc log K=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists cases origin c rs rho' next checked ll lf path,
 automatic_read_source_cases env f start=Some(cases,origin) /\In c cases /\prepare_read_seed c origin=Some rs /\
 agrees_below start rho rho' /\
 K c rs next checked(expand_refining_arguments actual_check checked[](read_case_arguments c)next)ll=(true,lf) /\
 log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf /\
 In path(expand_refining_arguments actual_check checked[](read_case_arguments c)next) /\
 models(recursive_read_predicates check table nl)nl rho'(refined_context path)w /\seeded_case_checks nl rho' w c origin path /\
 heap_meaning(recursive_read_predicates check table nl)rho'(h(freeze(refined_context path)))(wmem w)
 (trace_footprint(fun x=>logical x \/private x)reads) /\trace_addresses_visible rho'(h(freeze(refined_context path)))reads.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w env f start logical private reads loc log K final
 Model Wf State Env Vars Trace Private SubPrivate SubSource Apart Keep Run Valid.
 unfold prepare_recursive_source in Run; destruct(automatic_read_source_cases env f start)as[[cases origin]|]eqn:Normalized; [|discriminate].
 destruct(@automatic_read_cases_bounded env f start cases origin Env Vars Normalized)as[Le[Bounds Scopes]].
 assert(exists original,source_value_trace(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical original /\
 same_read_addresses reads original)as Source by(exists reads; split; [exact Trace|apply same_read_addresses_refl]).
 apply(@automatic_source_address_sets(recursive_read_predicates check table nl)nl rho env f start cases origin w logical reads Env Vars Normalized)in Source.
 destruct Source as(rho1 & c & values & case_reads & Agree & Member & CaseTrace & CaseMeaning & Same).
 pose proof(@trace_footprint_same_addresses(fun x=>logical x \/private x)reads case_reads Same)as Foot.
 assert(models(recursive_read_predicates check table nl)nl rho1 context w)as Model1 by
 (apply(@snapshot_agree(recursive_read_predicates check table nl)nl rho rho1(freeze context)w(bounded_agreement State Agree)); exact Model).
 assert(heap_meaning(recursive_read_predicates check table nl)rho1(h(freeze context))(wmem w)private)as Private1 by
 (apply(@heap_agree(recursive_read_predicates check table nl)rho rho1(h(freeze context))(bounded_agreement(bound_h State)Agree)); exact Private).
 destruct(@prepare_source_cases_member(recursive_read_predicates check table nl)nl
 (fun c ll=>prepare_recursive_seeded_case fuel check actual_check table nl context c origin loc ll(K c))cases c log final
 ltac:(intros c' logs; apply prepare_recursive_seeded_case_keeps,Keep)Member Run Valid)as[before[after[CaseRun CaseValid]]].
 apply Forall_forall with(x:=c)in Bounds; [|exact Member].
 destruct(@prepare_recursive_seeded_case_sound fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho1 context w c origin logical private values case_reads loc before(K c)after Model1 Wf(@below_mono start origin _ Le State)Bounds
 CaseTrace CaseMeaning Private1 SubPrivate SubSource Apart(Keep c)CaseRun CaseValid)
 as(rs & rho2 & next & checked & ll & lf & rho3 & path & Seed & Agree3 & Le3 & Bound3 & Model3 & Wf3 & KRun & Vl & Vf & Path & Out & Tests & Heap & Seen & SeedHeap).
 exists cases,origin,c,rs,rho3,next,checked,ll,lf,path; split; [reflexivity|]. split; [exact Member|]. split; [exact Seed|]. split.
 - intros x Lt; rewrite(Agree3 x ltac:(lia)); exact(Agree x Lt).
 - split; [exact KRun|]. split; [exact Vl|]. split; [exact Vf|]. split; [exact Path|]. split; [exact Out|]. split; [exact Tests|]. split.
   + eapply heap_footprint_equivalent; [intro x; symmetry; apply Foot|exact Heap].
   + unfold trace_addresses_visible in *; rewrite Forall_forall in *; intros x InRead.
     apply Seen; apply(Same x); exact InRead.
Qed.

Theorem prepare_recursive_source_from_meaning fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w env f start logical private loc log K final,
 models(recursive_read_predicates check table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 read_source_meaning(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze context))(wmem w)private ->
 subperm private(wperm w) ->subperm logical(wperm w) ->disjoint logical private ->
 (forall c rs next checked paths ll v,In v ll ->In v(snd(K c rs next checked paths ll))) ->
 prepare_recursive_source fuel check actual_check table nl context env f start loc log K=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists reads,source_value_trace(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical reads /\
 exists cases origin c rs rho' next checked ll lf path,
 automatic_read_source_cases env f start=Some(cases,origin) /\In c cases /\prepare_read_seed c origin=Some rs /\
 agrees_below start rho rho' /\
 K c rs next checked(expand_refining_arguments actual_check checked[](read_case_arguments c)next)ll=(true,lf) /\
 log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf /\
 In path(expand_refining_arguments actual_check checked[](read_case_arguments c)next) /\
 models(recursive_read_predicates check table nl)nl rho'(refined_context path)w /\seeded_case_checks nl rho' w c origin path /\
 heap_meaning(recursive_read_predicates check table nl)rho'(h(freeze(refined_context path)))(wmem w)
 (trace_footprint(fun x=>logical x \/private x)reads) /\trace_addresses_visible rho'(h(freeze(refined_context path)))reads.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w env f start logical private loc log K final
 Model Wf State Env Vars Meaning Private SubPrivate SubSource Apart Keep Run Valid.
 destruct(@source_meaning_has_value_trace f(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w logical Meaning)as[reads Trace].
 exists reads; split; [exact Trace|]. eapply prepare_recursive_source_sound; eassumption.
Qed.
