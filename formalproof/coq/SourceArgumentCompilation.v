From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS
  PredicateConsume ResourceProduction ProductionBinders QuantifiedSupport Expand ControlExpansion
  BoundReadExpressions ReadArguments MixedAssertions MixedClosure MixedArgumentExpansion
  InitializedLoadCoverage ArgumentCoverage BoundExpression ParameterInitialization ParameterVerify.
Import ListNotations.
Set Implicit Arguments.

Lemma heap_append_split pred rho first rest m owned : heap_meaning pred rho(first++rest)m owned ->
  exists pc po,heap_meaning pred rho first m pc /\heap_meaning pred rho rest m po /\disjoint pc po /\joins pc po owned.
Proof.
  revert owned; induction first as[|r first IH]; intros owned Heap; cbn in Heap.
  - exists(fun _=>False),owned; split; [intros x F; contradiction|]. split; [exact Heap|].
    split; [intros x F; contradiction|intro x; tauto].
  - destruct Heap as[pr[pt[D[J[Cell Tail]]]]]; destruct(IH pt Tail)as[pc[po[First[Rest[Sep Join]]]]].
    exists(union_perm pr pc),po; split.
    + exists pr,pc; split; [intros x R C; apply(D x R); apply Join; left; exact C|].
      split; [intro x; reflexivity|auto].
    + split; [exact Rest|]. split.
      * intros x[R|C]O; [apply(D x R); apply Join; right; exact O|exact(Sep x C O)].
      * intro x; unfold union_perm; rewrite(J x),(Join x); tauto.
Qed.
Lemma initialize_parameters_initialized bs : forall s n,
  initialized_heap(h(freeze s)) ->initialized_heap(h(freeze(initialize_parameters s bs n))).
Proof.
  induction bs as[|b bs IH]; intros s n Shape; [exact Shape|].
  apply IH; constructor; [exact I|exact Shape].
Qed.
Lemma parameter_entry_initialized bs n : initialized_heap(h(freeze(parameter_entry bs n))).
Proof. apply initialize_parameters_initialized; constructor. Qed.

(* Source meaning mentions only concrete evaluation and the NL interpretation.
   It does not mention compilation, existential symbolic witnesses or a VC. *)
Definition source_argument_nl (nl:nl_interpretation) rho env w es id :=
  exists values,arguments_evaluate rho(map(denote rho)env)w es values /\nl id values w.
Theorem source_arguments_compile pred nl rho check context w env es origin id :
  symcheck_sound check ->models pred nl rho context w ->bounded_state origin context ->
  below origin(terms_vars env) ->below origin(arguments_vars es) ->arguments_scoped(length env)es ->
  initialized_heap(h(freeze context)) ->argument_locals_covered(gamma(freeze context))env es ->
  source_argument_nl nl rho env w es id ->
  exists pc po,mixed_meaning pred nl rho[]w(compile_arguments_nl check context env es origin id)pc /\
    subperm pc(wperm w) /\heap_meaning pred rho(h(freeze context))(wmem w)po /\subperm po(wperm w) /\disjoint pc po.
Proof.
  intros Sound Model State Env Vars Scope Shape Locals[values[Eval NL]].
  destruct(@arguments_coverage es pred nl rho check context w env origin values Sound Model State Env Vars Scope Shape Locals Eval)
    as[rho'[p[Agree[Member[Tests[Out Value]]]]]].
  destruct(proj1 Out)as[owned[Sub Heap]].
  destruct(@heap_append_split pred rho'(argument_delta p)(h(freeze context))(wmem w)owned Heap)
    as[pc[po[Delta[Old[Separate Join]]]]].
  destruct(@expand_arguments_bounded es check context env origin p State Env Vars Member)as[Le[State'[Values TestsBound]]].
  assert(below(argument_next p)(hformula_vars(open_arguments_nl id p)))as Bound.
  { apply open_arguments_nl_bounded; [|split; assumption].
    pose proof(bound_h State')as H; change(below(argument_next p)(flat_map resource_vars(argument_delta p++h(freeze context))))in H.
    rewrite flat_map_app in H; apply below_app in H; exact(proj1 H). }
  exists pc,po; split.
  - apply close_argument_paths_member; exists p; split; [exact Member|].
    apply(@closed_arguments_nl_meaning pred nl rho w origin id p pc Le Bound).
    exists rho'; split; [exact Agree|]. split; [rewrite Value; exact NL|auto].
  - split; [intros x Own; apply Sub,Join; left; exact Own|]. split.
    + apply(@heap_agree pred rho rho'(h(freeze context))(bounded_agreement(bound_h State)Agree)); exact Old.
    + split; [intros x Own; apply Sub,Join; right; exact Own|exact Separate].
Qed.
Theorem source_arguments_compilation_equivalent pred nl rho check context w env es origin id :
  symcheck_sound check ->models pred nl rho context w ->bounded_state origin context ->
  below origin(terms_vars env) ->below origin(arguments_vars es) ->arguments_scoped(length env)es ->
  initialized_heap(h(freeze context)) ->argument_locals_covered(gamma(freeze context))env es ->
  (source_argument_nl nl rho env w es id <->
   exists pc po,mixed_meaning pred nl rho[]w(compile_arguments_nl check context env es origin id)pc /\
    subperm pc(wperm w) /\heap_meaning pred rho(h(freeze context))(wmem w)po /\subperm po(wperm w) /\disjoint pc po).
Proof.
  intros Sound Model State Env Vars Scope Shape Locals; split.
  - apply source_arguments_compile; assumption.
  - intros[pc[po[Meaning[Sub[Heap[Subo Separate]]]]]].
    exact(@compiled_arguments_nl_evaluate pred nl rho check context w env es origin id po pc Sound Model State Scope Env Vars Heap Subo Meaning Sub Separate).
Qed.

Theorem produce_source_arguments_sound pred nl rho check context w env es origin id log Q final :
  symcheck_sound check ->models pred nl rho context w ->heap_wf(freeze context) ->bounded_state origin context ->
  below origin(terms_vars env) ->below origin(arguments_vars es) ->arguments_scoped(length env)es ->
  initialized_heap(h(freeze context)) ->argument_locals_covered(gamma(freeze context))env es ->
  source_argument_nl nl rho env w es id ->(forall next,preserves_log(Q next)) ->
  produce_arguments_nl check context env es origin id context origin log Q=(true,final) ->log_valid pred nl final ->
  exists rho' next out pout po pc ll lf,
    agrees_below origin rho rho' /\origin<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out) /\
    heap_meaning pred rho'(h(freeze out))(wmem w)pout /\joins po pc pout /\
    Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Sound Model Wf State Env Vars Scope Shape Locals Source Keep Run Valid.
  destruct(@source_arguments_compile pred nl rho check context w env es origin id Sound Model State Env Vars Scope Shape Locals Source)
    as[pc[po[Meaning[Sub[Heap[Subo Separate]]]]]].
  destruct(@produce_arguments_nl_sound pred nl rho check context env es origin id context w origin po pc log Q final
    Sound Model Wf State(Nat.le_refl origin)Heap Subo Meaning Sub Separate Keep Run Valid)
    as[rho'[next[out[pout[ll[lf[Agree[Le[Bound[Out[Wfout[Hout[Join[Next[VL VF]]]]]]]]]]]]]]].
  exists rho',next,out,pout,po,pc,ll,lf; tauto.
Qed.
