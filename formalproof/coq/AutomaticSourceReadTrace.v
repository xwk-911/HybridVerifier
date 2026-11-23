From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions QuantifiedSupport ProductionBinders
 BoundReadExpressions ReadArguments ReadSourceAssertions ReadSourcePreparation ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments BoundValueReadTrace SourceValueReadTrace PreparedSourceReadTrace PreparedSourceTraceRealization
 ArgumentReadFootprint ResolvedReadTrace ReadCaseValueTrace NormalizedSourceReadTrace ExpressionReadFootprint.
Import ListNotations.
Set Implicit Arguments.
Theorem automatic_source_address_sets pred nl rho env f start cases next w p addresses :
 below start(terms_vars env) ->below start(read_formula_vars f) ->automatic_read_source_cases env f start=Some(cases,next) ->
 ((exists original,source_value_trace pred nl rho(map(denote rho)env)w f p original /\same_read_addresses addresses original) <->
 exists rho' c values reads,agrees_below start rho rho' /\In c cases /\
 argument_reads rho'[]w(read_case_arguments c)values reads /\read_case_values pred nl w c values p /\same_read_addresses addresses reads).
Proof.
 intros Env Vars Run; unfold automatic_read_source_cases in Run.
 destruct(prepare_read_source env f start)as[[prepared last]|]eqn:P; [|discriminate].
 destruct(normalize_read_source prepared)as[cs|]eqn:C; inversion Run; subst cs last.
 assert(Forall(read_case_scoped 0)cases)as Scopes.
 { eapply normalized_read_cases_scoped; [exact C|exact(proj1(@prepared_read_source_closed f env start prepared next P))]. }
 split.
 - intros[original[T S]].
   destruct(@prepare_source_value_trace_realizes f pred nl rho env start prepared next w p original Env Vars P T)as[rho'[Agree Prepared]].
   destruct(@normalized_source_trace_realizes prepared cases pred nl rho'[]w p original C Prepared)as[c[reads[Member[CT Same]]]].
   apply case_value_trace_arguments in CT as[values[Trace Meaning]].
   exists rho',c,values,reads; split; [exact Agree|]. split; [exact Member|]. split.
   + apply(@argument_reads_value_environment (read_case_arguments c)rho'[]w values reads).
     * apply read_case_arguments_scoped; apply Forall_forall with(x:=c)in Scopes; assumption.
     * exact Trace.
   + split; [exact Meaning|eapply same_read_addresses_trans; eassumption].
 - intros[rho'[c[values[reads[Agree[Member[Trace[Meaning Same]]]]]]]].
   assert(arguments_scoped(length([]:list term))(read_case_arguments c))as Scope.
   { apply read_case_arguments_scoped; apply Forall_forall with(x:=c)in Scopes; assumption. }
   apply(@argument_reads_value_environment (read_case_arguments c)rho'[]w values reads Scope)in Trace.
   assert(case_value_trace pred nl rho'[]w c p reads)as CT by(apply case_value_trace_arguments; exists values; auto).
   destruct(@normalized_source_trace_reflect prepared cases pred nl rho'[]w c p reads C Member CT)as[original[Prepared S]].
   exists original; split.
   + apply(@source_preparation_trace_equivalent pred nl rho env f start prepared next w p original Env Vars P); exists rho'; auto.
   + eapply same_read_addresses_trans; eassumption.
Qed.
Lemma trace_footprint_same_addresses old a b :same_read_addresses a b ->forall x,trace_footprint old a x <->trace_footprint old b x.
Proof. intros Same x; unfold trace_footprint; rewrite(Same x); reflexivity. Qed.
Theorem automatic_source_trace_footprint pred nl rho env f start cases next w p original old :
 below start(terms_vars env) ->below start(read_formula_vars f) ->automatic_read_source_cases env f start=Some(cases,next) ->
 source_value_trace pred nl rho(map(denote rho)env)w f p original ->
 exists rho' c values reads,agrees_below start rho rho' /\In c cases /\argument_reads rho'[]w(read_case_arguments c)values reads /\
 read_case_values pred nl w c values p /\forall x,trace_footprint old original x <->trace_footprint old reads x.
Proof.
 intros Env Vars Run Trace.
 assert(exists original',source_value_trace pred nl rho(map(denote rho)env)w f p original' /\same_read_addresses original original')as Source.
 { exists original; split; [exact Trace|apply same_read_addresses_refl]. }
 apply(@automatic_source_address_sets pred nl rho env f start cases next w p original Env Vars Run)in Source.
 destruct Source as[rho'[c[values[reads[Agree[Member[T[M Same]]]]]]]].
 exists rho',c,values,reads; split; [exact Agree|]. split; [exact Member|]. split; [exact T|]. split; [exact M|apply trace_footprint_same_addresses,Same].
Qed.
