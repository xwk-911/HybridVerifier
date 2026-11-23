From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction ProductionBinders QuantifiedAssertions QuantifiedSupport Expand ControlExpansion AliasLoad
 BoundReadExpressions ReadArguments ArgumentCoverage SourceArgumentCompilation MixedAssertions MixedProduction MixedMatching MixedConsumeCPS GroundChecker
 RefiningLoad RefiningExpressions RefiningArguments RefiningHeapOrigin RefiningContextNL
 ResourceCaseAlgebra MixedViewCompilation GroupedReadArguments GroupedReadCompilation GroupedReadCPS
 RefiningLoadExamples RefiningArgumentExamples RefiningContextExamples NormalizedMixedExamples SourceExamples.
Import ListNotations.
Definition repeated_groups :=[SourceNLGroup 0[repeated_bound_read];SourceNLGroup 1[repeated_bound_read]].
Example grouped_reads_flatten :flatten_groups repeated_groups=shared_bound_arguments.
Proof. reflexivity. Qed.
Example cross_group_sharing :
 In shared_bound_path(expand_refining_arguments no_solver unknown_read_state[Lit 1](flatten_groups repeated_groups)0) /\
 group_atoms repeated_groups(refined_arguments shared_bound_path)=[NLAtom 0[Sym 0];NLAtom 1[Sym 0]] /\
 length(h(freeze(refined_context shared_bound_path)))=1 /\refined_next shared_bound_path=1.
Proof. split; [exact shared_bound_path_present|repeat split; reflexivity]. Qed.
Lemma grouped_unknown_model rho :models no_pred paired_nl rho unknown_read_state initialized_unknown_world.
Proof.
 split; [exists(fun a=>a=1); split; [intros a H; exact H|apply unknown_read_heap]|].
 split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Lemma repeated_groups_source rho :source_groups paired_nl rho[Lit 1]initialized_unknown_world repeated_groups.
Proof.
 constructor; [exists[7]; split; [constructor; [apply repeated_bound_actual|constructor]|reflexivity]|].
 constructor; [exists[7]; split; [constructor; [apply repeated_bound_actual|constructor]|reflexivity]|constructor].
Qed.
Theorem grouped_unknown_compile_exists :exists owned,
 mixed_meaning no_pred paired_nl zero_valuation[]initialized_unknown_world
 (compile_grouped_reads no_solver unknown_read_state[Lit 1]repeated_groups 0)owned /\subperm owned(wperm initialized_unknown_world).
Proof.
 eapply source_grouped_reads_compile; [exact no_solver_sound|apply grouped_unknown_model|exact unknown_read_bounded| | |
 exact shared_bound_arguments_scoped| |exact shared_bound_arguments_locals|apply repeated_groups_source].
 - intros x F; cbn in F; contradiction.
 - intros x F; cbn in F; contradiction.
 - constructor; [exact I|constructor].
Qed.
Definition grouped_produce :=produce_grouped_reads no_solver unknown_read_state[Lit 1]repeated_groups 0[](fun _ _ log=>(true,log)).
Example grouped_produce_success :grouped_produce=(true,[]).
Proof. reflexivity. Qed.
Theorem grouped_produce_has_model :exists rho' next out,
 agrees_below 0 zero_valuation rho' /\bounded_state next out /\models no_pred paired_nl rho' out initialized_unknown_world.
Proof.
 destruct(@produce_grouped_reads_sound no_pred paired_nl zero_valuation no_solver unknown_read_state initialized_unknown_world
 [Lit 1]repeated_groups 0[](fun _ _ log=>(true,log))[]
 no_solver_sound(grouped_unknown_model _)ltac:(split; [constructor|reflexivity])unknown_read_bounded
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)
 shared_bound_arguments_scoped ltac:(constructor; [exact I|constructor])shared_bound_arguments_locals(repeated_groups_source _)
 ltac:(intros next s log vc Member; exact Member)grouped_produce_success ltac:(constructor))
 as[rho'[next[out[pout[owned[ll[lf[A[Le[B[Model Rest]]]]]]]]]]].
 exists rho',next,out; auto.
Qed.
Definition grouped_plan :=PlanLeft(PlanSep PlanAtom(PlanSep PlanAtom(PlanSep PlanAtom(PlanSep PlanAtom PlanAtom)))).
Definition grouped_consume :=consume_grouped_context no_pred paired_nl conservative_policy ground_checker(fun _=>true)0
 paired_runtime[Lit 1]repeated_groups 0 grouped_plan[](fun _ log=>(true,log)).
Definition grouped_log :=Eval cbv in snd grouped_consume.
Example grouped_consume_success :grouped_consume=(true,grouped_log).
Proof. reflexivity. Qed.
Definition grouped_known_path :=RefiningArgumentPath[Lit 7;Lit 7]0 paired_runtime[].
Lemma grouped_known_compilation :compile_grouped_reads ground_checker paired_runtime[Lit 1]repeated_groups 0=
 HOr(open_grouped_path repeated_groups grouped_known_path)(HPhi(QAtom(QRelation(fun _=>False)[]))).
Proof. reflexivity. Qed.
Lemma grouped_open_certificate :vc_valid no_pred paired_nl
 (HVC 0(freeze paired_runtime)(mixed_goal no_pred paired_nl(open_grouped_path repeated_groups grouped_known_path))).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub Heap]]; exists owned; split; [exact Sub|].
 apply open_grouped_path_meaning; split; [repeat split; reflexivity|split; [exact Heap|constructor]].
Qed.
Lemma grouped_closed_certificate :vc_valid no_pred paired_nl
 (HVC 0(freeze paired_runtime)(mixed_goal no_pred paired_nl(compile_grouped_reads ground_checker paired_runtime[Lit 1]repeated_groups 0))).
Proof.
 intros rho w Model; destruct(grouped_open_certificate rho w Model)as[owned[Sub Formula]].
 exists owned; split; [exact Sub|rewrite grouped_known_compilation; left; exact Formula].
Qed.
Lemma grouped_log_valid :log_valid no_pred paired_nl grouped_log.
Proof.
 constructor; [intros rho w Model; constructor|].
 constructor; [intros rho w Model; constructor|].
 constructor; [exact grouped_open_certificate|].
 constructor; [exact grouped_closed_certificate|constructor].
Qed.
Example grouped_consume_clears_owner :consume_grouped_context no_pred paired_nl conservative_policy ground_checker(fun _=>true)0
 paired_runtime[Lit 1]repeated_groups 0 grouped_plan[]
 (fun out log=>(match h(freeze out)with []=>true|_=>false end,log))=(true,grouped_log).
Proof. reflexivity. Qed.
Local Opaque consume_grouped_context grouped_log.
Theorem grouped_consume_source_and_transfer :exists pc out,
 source_groups paired_nl zero_valuation[Lit 1]initialized_unknown_world repeated_groups /\
 symbolic_models no_pred zero_valuation(freeze out)(transfer initialized_unknown_world pc) /\
 ~wperm(transfer initialized_unknown_world pc)1.
Proof.
 destruct(@consume_grouped_context_sound no_pred paired_nl zero_valuation conservative_policy ground_checker(fun _=>true)0
 paired_runtime initialized_unknown_world[Lit 1]repeated_groups 0 grouped_plan[](fun _ log=>(true,log))grouped_log
 ground_checker_sound(conservative_policy_sound _)(paired_runtime_model _)
 ltac:(split; [constructor|discriminate])ltac:(intros x F; cbn in F; contradiction)
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)shared_bound_arguments_scoped
 ltac:(intros s log vc Member; exact Member)grouped_consume_success grouped_log_valid)
 as[pc[out[ll[lf[Sub[Formula[Source[After Rest]]]]]]]].
 exists pc,out; split; [exact Source|]. split; [exact After|].
 intros[Before Absent]; apply Absent.
 destruct(@compiled_grouped_reads_partition no_pred paired_nl zero_valuation ground_checker paired_runtime initialized_unknown_world
 [Lit 1]repeated_groups 0 pc ltac:(intros x F; cbn in F; contradiction)
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)Formula)
 as[rho'[p[added[retained[A[M[N[Delta[Base[Heap[D J]]]]]]]]]]].
 apply J; right; destruct Heap as[pr[pt[Dr[Jr[[NZ[Mem Foot]]Empty]]]]]; apply Jr; left; apply Foot; reflexivity.
Qed.
Lemma single_group_owns_cell pred nl rho w id owned :mixed_meaning pred nl rho[]w
 (compile_grouped_reads no_solver unknown_read_state[Lit 1][SourceNLGroup id[repeated_bound_read]]0)owned ->owned 1.
Proof.
 intro Formula.
 destruct(@compiled_grouped_reads_partition pred nl rho no_solver unknown_read_state w[Lit 1][SourceNLGroup id[repeated_bound_read]]0 owned
 unknown_read_bounded ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)Formula)
 as[rho'[p[added[retained[A[M[N[Delta[Base[Heap[D J]]]]]]]]]]].
 apply J; right; destruct Heap as[pr[pt[Dr[Jr[[NZ[Mem Foot]]Empty]]]]]; apply Jr; left; apply Foot; reflexivity.
Qed.
Theorem independent_groups_duplicate_ownership pred nl rho w owned :~mixed_meaning pred nl rho[]w
 (HSep(compile_grouped_reads no_solver unknown_read_state[Lit 1][SourceNLGroup 0[repeated_bound_read]]0)
      (compile_grouped_reads no_solver unknown_read_state[Lit 1][SourceNLGroup 1[repeated_bound_read]]0))owned.
Proof.
 intros[pa[pb[D[J[A B]]]]]; exact(D 1(@single_group_owns_cell pred nl rho w 0 pa A)(@single_group_owns_cell pred nl rho w 1 pb B)).
Qed.
Example empty_and_different_arity_groups_are_preserved :group_atoms
 [SourceNLGroup 2[];SourceNLGroup 0[repeated_bound_read];SourceNLGroup 1 shared_bound_arguments]
 [Sym 0;Sym 1;Sym 2]=[NLAtom 2[];NLAtom 0[Sym 0];NLAtom 1[Sym 1;Sym 2]].
Proof. reflexivity. Qed.
