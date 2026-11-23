From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
  PredicatePrecision ConsumeSplit ConsumeFrame QuantifiedAssertions QuantifiedSupport QuantifiedControl
  ResourceProduction ProduceCPS ProductionBinders ProductionBounds MemoryFrame CallBoundary Instantiation ConsumeBounds.
Import ListNotations.
Set Implicit Arguments.

(* A declared contract is instantiated by the actual symbolic arguments. For
   Ensure, its parameter list starts with __return, followed by formal args.
   Bound existential variables remain bound after this substitution. *)
Definition consume_instantiated pred cert check s template args plan log Q :=
  match instantiate args template with
  | Some f => consume_assertion pred cert check s f plan log Q
  | None => (false,log) end.
Definition produce_instantiated check s template args n log Q :=
  match instantiate args template with
  | Some f => produce_assertion check s f n log Q
  | None => (false,log) end.
Lemma consume_instantiated_keeps_log pred cert check s template args plan log Q :
  preserves_log Q -> forall v, In v log ->
  In v (snd (consume_instantiated pred cert check s template args plan log Q)).
Proof.
  intros Keep v H; unfold consume_instantiated; destruct (instantiate args template);
    [apply consume_assertion_keeps_log; auto|exact H].
Qed.
Lemma produce_instantiated_keeps_log check s template args n log Q :
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd (produce_instantiated check s template args n log Q)).
Proof.
  intros Keep v H; unfold produce_instantiated; destruct (instantiate args template);
    [apply produce_assertion_keeps_log; auto|exact H].
Qed.
Theorem consume_instantiated_sound pred nl rho cert check s w template args plan log Q final :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w ->
  heap_wf (freeze s) -> preserves_log Q ->
  consume_instantiated pred cert check s template args plan log Q = (true,final) -> log_valid pred nl final ->
  exists pc out local_log after_log,
    subperm pc (wperm w) /\ formula_meaning pred rho (terms_denote rho args) template (wmem w) pc /\
    symbolic_models pred rho (freeze out) (transfer w pc) /\ heap_wf (freeze out) /\
    Q out local_log = (true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Policy Model Wf Keep Run Valid; unfold consume_instantiated in Run.
  destruct (instantiate args template) as [f|] eqn:E; [|discriminate].
  destruct (@consume_assertion_sound_wf pred nl rho cert check s w f plan log Q final
    Sound Policy Model Wf Keep Run Valid)
    as [pc [out [local_log [after_log [Sub [Target Rest]]]]]].
  exists pc,out,local_log,after_log; split; [exact Sub|]. split; [|exact Rest].
  apply (@instantiate_correct args template f pred rho (wmem w) pc E); exact Target.
Qed.
Theorem produce_instantiated_sound pred nl rho check s w template args n po pc log Q final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) ->
  bounded_state n s -> below n (terms_vars args) -> below n (qformula_vars template) ->
  heap_meaning pred rho (h (freeze s)) (wmem w) po -> subperm po (wperm w) ->
  formula_meaning pred rho (terms_denote rho args) template (wmem w) pc ->
  subperm pc (wperm w) -> disjoint pc po -> (forall next, preserves_log (Q next)) ->
  produce_instantiated check s template args n log Q = (true,final) -> log_valid pred nl final ->
  exists rho' next out pout local_log after_log,
    agrees_below n rho rho' /\ n <= next /\ bounded_state next out /\
    models pred nl rho' out w /\ heap_wf (freeze out) /\
    heap_meaning pred rho' (h (freeze out)) (wmem w) pout /\ joins po pc pout /\
    Q next out local_log = (true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Model Wf Bs Bargs Bt Heap Subh Target Subp D Keep Run Valid; unfold produce_instantiated in Run.
  destruct (instantiate args template) as [f|] eqn:E; [|discriminate].
  apply (@produce_assertion_sound pred nl rho check s w f n po pc log Q final); auto.
  - exact (@instantiate_formula_bounded template 0 args f n Bargs Bt E).
  - apply (@instantiate_correct args template f pred rho (wmem w) pc E); exact Target.
Qed.

(* Postconditions may contain their own existentials. Their generated symbols
   extend, rather than overwrite, the already-interpreted return symbol. *)
Definition produce_call_template check residual template args n log Q :=
  produce_instantiated check (call_post_boundary residual) template args n log Q.
Theorem produce_call_template_sound pred nl rho check residual w consumed middle template args n pc log Q final :
  symcheck_sound check -> predicates_local pred -> call_frame_effect w consumed middle ->
  symbolic_models pred rho (freeze residual) (transfer w consumed) -> heap_wf (freeze residual) ->
  bounded_state n (call_post_boundary residual) -> below n (terms_vars args) -> below n (qformula_vars template) ->
  formula_meaning pred rho (terms_denote rho args) template (wmem middle) pc ->
  subperm pc (wperm middle) -> disjoint pc (subtract_perm (wperm w) consumed) ->
  (forall next, preserves_log (Q next)) ->
  produce_call_template check residual template args n log Q = (true,final) -> log_valid pred nl final ->
  exists rho' next out local_log after_log,
    agrees_below n rho rho' /\ n <= next /\ bounded_state next out /\
    models pred nl rho' out middle /\ heap_wf (freeze out) /\
    Q next out local_log = (true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Local Effect Frame Wf Bs Bargs Bt Target Subp D Keep Run Valid.
  pose proof Frame as [[po [Subold Heap]] _].
  assert (heap_meaning pred rho (h (freeze residual)) (wmem middle) po) as Heap'.
  { eapply assertion_after_call; [apply heap_local; exact Local|exact Effect|exact Subold|exact Heap]. }
  destruct (@produce_instantiated_sound pred nl rho check (call_post_boundary residual) middle template args n po pc log Q final
    Sound (@call_post_boundary_sound pred nl rho residual w consumed middle Local Effect Frame) Wf Bs Bargs Bt Heap'
    ltac:(intros a H; apply (call_frame_permission Effect),Subold,H) Target Subp
    ltac:(intros a Hpc Hpo; apply (D a Hpc),Subold,Hpo) Keep Run Valid)
    as [rho' [next [out [pout [local_log [after_log [Agree [Le [Bound [M [Wo [Heapout [Join [End [Vl Va]]]]]]]]]]]]]]].
  exists rho',next,out,local_log,after_log; tauto.
Qed.

Theorem consume_instantiated_bounded_congruence pred cert check s template args plan log Q Q' n :
  bounded_state n s -> below n (terms_vars args) -> below n (qformula_vars template) -> below n (plan_vars plan) ->
  (forall out l, bounded_state n out -> Q out l = Q' out l) ->
  consume_instantiated pred cert check s template args plan log Q = consume_instantiated pred cert check s template args plan log Q'.
Proof.
  intros Bs Bargs Bt Bplan Equal; unfold consume_instantiated.
  destruct (instantiate args template) as [f|] eqn:E; [|reflexivity].
  apply (@consume_assertion_bounded_congruence pred cert check s f plan log Q Q' n); auto.
  exact (@instantiate_formula_bounded template 0 args f n Bargs Bt E).
Qed.
Theorem consume_instantiated_sound_bounded pred nl rho cert check s w template args plan log Q final n :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w -> heap_wf (freeze s) ->
  bounded_state n s -> below n (terms_vars args) -> below n (qformula_vars template) -> below n (plan_vars plan) ->
  preserves_log Q -> consume_instantiated pred cert check s template args plan log Q = (true,final) -> log_valid pred nl final ->
  exists pc out local_log after_log,
    subperm pc (wperm w) /\ formula_meaning pred rho (terms_denote rho args) template (wmem w) pc /\
    symbolic_models pred rho (freeze out) (transfer w pc) /\ heap_wf (freeze out) /\ bounded_state n out /\
    Q out local_log = (true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Policy Model Wf Bs Bargs Bt Bplan Keep Run Valid.
  assert (consume_instantiated pred cert check s template args plan log Q =
    consume_instantiated pred cert check s template args plan log (bounded_continuation n Q)) as Eq.
  { apply (@consume_instantiated_bounded_congruence pred cert check s template args plan log Q _ n); auto.
    intros out l B; unfold bounded_continuation; apply state_boundb_spec in B; rewrite B; reflexivity. }
  rewrite Eq in Run.
  destruct (@consume_instantiated_sound pred nl rho cert check s w template args plan log (bounded_continuation n Q) final
    Sound Policy Model Wf (bounded_continuation_keeps n Keep) Run Valid)
    as [pc [out [local_log [after_log [Sub [Target [Frame [Wo [K [Vl Va]]]]]]]]]].
  unfold bounded_continuation in K; destruct (state_boundb n out) eqn:Bound; [|discriminate].
  apply state_boundb_spec in Bound; exists pc,out,local_log,after_log; tauto.
Qed.
