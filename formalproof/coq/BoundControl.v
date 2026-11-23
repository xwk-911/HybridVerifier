From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport QuantifiedControl ProductionBinders
  ProductionBounds ResourceProduction Expand ElaborationClosure ElaborationInterface ControlExpansion ControlElaboration
  Rebinding CallArguments SourceCall.
Import ListNotations.
Set Implicit Arguments.

(* A compiled expression's [0,origin) free symbols are parameter positions.
   Each boundary supplies new arguments. We never rerun expansion using the
   consume heap, and we never substitute inside fresh existential binders. *)
Definition rebound_control origin paths args := rebind_formula args(closed_control origin paths).
Lemma rebound_control_meaning pred rho origin paths args m p :
  Forall(fun path=>expansion_scoped origin(assertion_path path))paths ->
  formula_meaning pred rho [] (rebound_control origin paths args)m p <->
  control_meaning pred(parameter_valuation rho args)origin paths m p.
Proof. intro Scope; unfold rebound_control; rewrite rebind_formula_meaning; apply closed_control_meaning,Scope. Qed.
Lemma rebound_control_bounded origin paths args n : origin=length args -> below n(terms_vars args) ->
  below n(qformula_vars(rebound_control origin paths args)).
Proof.
  intros Arity Args; unfold rebound_control; apply rebind_formula_bounded; [rewrite <-Arity; apply closed_control_bounded|exact Args].
Qed.
Definition consume_rebound_control pred cert check s origin paths args plan log Q :=
  if Nat.eqb origin(length args) then consume_assertion pred cert check s (rebound_control origin paths args) plan log Q
  else(false,log).
Definition produce_rebound_control check s origin paths args n log Q :=
  if Nat.eqb origin(length args) then produce_assertion check s (rebound_control origin paths args) n log Q
  else(false,log).
Lemma consume_rebound_keeps_log pred cert check s origin paths args plan log Q : preserves_log Q -> forall v,
  In v log -> In v(snd(consume_rebound_control pred cert check s origin paths args plan log Q)).
Proof. intros Keep; unfold consume_rebound_control; destruct(Nat.eqb origin(length args)); [apply consume_assertion_keeps_log; exact Keep|auto]. Qed.
Lemma produce_rebound_keeps_log check s origin paths args n log Q : (forall next,preserves_log(Q next)) -> forall v,
  In v log -> In v(snd(produce_rebound_control check s origin paths args n log Q)).
Proof. intros Keep; unfold produce_rebound_control; destruct(Nat.eqb origin(length args)); [apply produce_assertion_keeps_log; exact Keep|auto]. Qed.
Theorem consume_rebound_sound pred nl rho cert check s w origin paths args plan log Q final :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w -> heap_wf(freeze s) ->
  Forall(fun p=>expansion_scoped origin(assertion_path p))paths -> preserves_log Q ->
  consume_rebound_control pred cert check s origin paths args plan log Q=(true,final) -> log_valid pred nl final ->
  origin=length args /\ exists pc out ll lf, subperm pc(wperm w) /\
    control_meaning pred(parameter_valuation rho args)origin paths(wmem w)pc /\
    symbolic_models pred rho(freeze out)(transfer w pc) /\ heap_wf(freeze out) /\
    Q out ll=(true,lf) /\ log_valid pred nl ll /\ log_valid pred nl lf.
Proof.
  intros Sound Policy Model Wf Scope Keep Run Valid; unfold consume_rebound_control in Run.
  destruct(Nat.eqb origin(length args)) eqn:Arity; [apply Nat.eqb_eq in Arity|discriminate].
  split; [exact Arity|].
  destruct(@consume_assertion_sound_wf pred nl rho cert check s w(rebound_control origin paths args)plan log Q final
    Sound Policy Model Wf Keep Run Valid) as [pc [out [ll [lf [Sub [Target Rest]]]]]].
  exists pc,out,ll,lf; split; [exact Sub|]. split; [|exact Rest].
  apply (@rebound_control_meaning pred rho origin paths args(wmem w)pc Scope); exact Target.
Qed.
Theorem produce_rebound_sound pred nl rho check s w origin paths args n po pc log Q final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s ->
  below n(terms_vars args) -> Forall(fun p=>expansion_scoped origin(assertion_path p))paths ->
  heap_meaning pred rho(h(freeze s))(wmem w)po -> subperm po(wperm w) ->
  control_meaning pred(parameter_valuation rho args)origin paths(wmem w)pc -> subperm pc(wperm w) -> disjoint pc po ->
  (forall next,preserves_log(Q next)) -> produce_rebound_control check s origin paths args n log Q=(true,final) ->
  log_valid pred nl final ->
  origin=length args /\ exists rho' next out pout ll lf,
    agrees_below n rho rho' /\ n<=next /\ bounded_state next out /\ models pred nl rho' out w /\ heap_wf(freeze out) /\
    heap_meaning pred rho'(h(freeze out))(wmem w)pout /\ joins po pc pout /\
    Q next out ll=(true,lf) /\ log_valid pred nl ll /\ log_valid pred nl lf.
Proof.
  intros Sound Model Wf Bs Bargs Scope Old Subo Target Subc D Keep Run Valid; unfold produce_rebound_control in Run.
  destruct(Nat.eqb origin(length args)) eqn:Arity; [apply Nat.eqb_eq in Arity|discriminate].
  split; [exact Arity|]. apply(@produce_assertion_sound pred nl rho check s w(rebound_control origin paths args)n po pc log Q final);
    try assumption.
  - apply rebound_control_bounded; assumption.
  - apply (@rebound_control_meaning pred rho origin paths args(wmem w)pc Scope); exact Target.
Qed.

(* Explicit argument evaluation, suitable for call/checkpoint boundaries.
   This wrapper uses Executing eval_arguments. It is NOT silently substituted
   for eval-c inside consume, whose non-extension discipline remains separate. *)
Definition consume_control_arguments pred cert check s origin paths es select n log Q :=
  eval_arguments check s es n log(fun current args next ll=>
    consume_rebound_control pred cert check current origin paths args (select current args next) ll(Q next)).
Lemma consume_control_arguments_keeps_log pred cert check s origin paths es select n log Q :
  (forall next,preserves_log(Q next)) -> forall v, In v log ->
  In v(snd(consume_control_arguments pred cert check s origin paths es select n log Q)).
Proof.
  intros Keep; apply eval_arguments_keeps_log; intros current args next ll v H;
    apply consume_rebound_keeps_log; [apply Keep|exact H].
Qed.
Theorem consume_control_arguments_sound pred nl rho cert check s w origin paths es select n log Q final :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s ->
  below n(flat_map cexpr_vars es) -> Forall(fun p=>expansion_scoped origin(assertion_path p))paths ->
  (forall next,preserves_log(Q next)) ->
  consume_control_arguments pred cert check s origin paths es select n log Q=(true,final) -> log_valid pred nl final ->
  exists rho' args next pc out ll lf,
    agrees_below n rho rho' /\ n<=next /\ below next(terms_vars args) /\ origin=length args /\
    arguments_evaluate rho w es(terms_denote rho' args) /\ subperm pc(wperm w) /\
    control_meaning pred(parameter_valuation rho' args)origin paths(wmem w)pc /\
    symbolic_models pred rho'(freeze out)(transfer w pc) /\ heap_wf(freeze out) /\
    Q next out ll=(true,lf) /\ log_valid pred nl ll /\ log_valid pred nl lf.
Proof.
  intros Sound Policy Model Wf Bs Be Scope Keep Run Valid.
  set(K:=fun current args next ll=>consume_rebound_control pred cert check current origin paths args
    (select current args next) ll(Q next)) in *.
  assert(arguments_keeps_log K) as KK.
  { intros current args next ll v H; apply consume_rebound_keeps_log; [apply Keep|exact H]. }
  destruct(@eval_arguments_sound es pred nl rho check s w n log K final Sound Model Wf Bs Be KK Run Valid)
    as [rho' [current [args [next [al [af [Agree [Le [Bound [Bargs [M [W [Eval [Call [Vl Vf]]]]]]]]]]]]]]].
  destruct(@consume_rebound_sound pred nl rho' cert check current w origin paths args(select current args next)al(Q next)af
    Sound Policy M W Scope(Keep next)Call Vf) as [Arity [pc [out [ll [lf Rest]]]]].
  exists rho',args,next,pc,out,ll,lf; tauto.
Qed.
