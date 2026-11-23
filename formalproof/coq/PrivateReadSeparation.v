From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS PredicateConsume PredicatePrecision
  ResourceProduction QuantifiedSupport ProductionBinders Expand ControlExpansion
  FreshReadGuards AliasLoad AliasControl BoundReadExpressions BoundReadExpansion ReadArguments
  InitializedLoadCoverage ArgumentCoverage MixedAssertions MixedArgumentExpansion.
Import ListNotations.
Set Implicit Arguments.

Definition storage_apart rho rs hs := forall a T v b U u,
  In(Storage(Cell a T v))rs ->In(Storage(Cell b U u))hs ->denote rho a<>denote rho b.
Definition path_private rho s p := storage_apart rho(expanded_delta(path_out p))(h(freeze s)).
Lemma empty_storage_apart rho hs : storage_apart rho [] hs.
Proof. intros a T v b U u F; contradiction. Qed.
Lemma storage_apart_compose rho first second old :
  storage_apart rho first old ->storage_apart rho second(first++old) ->storage_apart rho(second++first)old.
Proof.
  intros First Second a T v b U u Member Old; apply in_app_iff in Member as[S|F].
  - apply(Second a T v b U u S); apply in_or_app; right; exact Old.
  - exact(First a T v b U u F Old).
Qed.
Lemma joined_path_private rho s op head tail :
  path_private rho s head ->path_private rho(expanded_state s(path_out head))tail ->
  path_private rho s(join_path op head tail).
Proof. apply storage_apart_compose. Qed.
Theorem alias_load_private rho check s a T n p :
  In p(expand_alias_load check s a T n) ->path_holds rho p ->path_private rho s p.
Proof.
  unfold expand_alias_load; destruct(expand_lookup check(pi(freeze s))a T(h(freeze s)))as[v|]; intros Member Tests.
  - destruct Member as[<-|[]]; apply empty_storage_apart.
  - apply in_app_iff in Member as[Reuse|[<-|[]]].
    + destruct(@alias_candidate_witness _ a T n p Reuse)as[b[v[In ->]]]; apply empty_storage_apart.
    + change(Forall(fun t=>denote rho t<>0)(fresh_guards(h(freeze s))a))in Tests.
      pose proof(proj1(@fresh_guards_meaning(h(freeze s))rho a)Tests)as Guards.
      intros c U u b V v[Eq|F]Old; [|contradiction]. inversion Eq; subst; eapply Guards; exact Old.
Qed.
Theorem alias_expr_private e : forall rho check s n p,
  In p(expand_alias_expr check s e n) ->path_holds rho p ->path_private rho s p.
Proof.
  induction e as[t|x T|e IH T|op e IH|op a IHa b IHb]; intros rho check s n p Member Tests; cbn in Member.
  - destruct Member as[<-|[]]; apply empty_storage_apart.
  - destruct(get_local x(gamma(freeze s))); [eapply alias_load_private; eassumption|contradiction].
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    apply join_tests in Tests as[Th Tt]; apply joined_path_private.
    + eapply IH; eassumption.
    + eapply alias_load_private; eassumption.
  - apply in_map_iff in Member as[head[<- Head]]; exact(IH rho check s n head Head Tests).
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    apply join_tests in Tests as[Th Tt]; apply joined_path_private; [eapply IHa|eapply IHb]; eassumption.
Qed.
Theorem alias_control_private e : forall rho check s n p,
  In p(expand_alias_control check s e n) ->path_holds rho p ->path_private rho s p.
Proof.
  induction e as[e|g IHg a IHa b IHb|op e IH|op a IHa b IHb|e IH T]; intros rho check s n p Member Tests; cbn in Member.
  - eapply alias_expr_private; eassumption.
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_app_iff in Tail as[A|B].
    + apply in_map_iff in A as[tail[<- Tail]]. destruct(@guard_tests rho true head tail Tests)as[Th[G Tt]].
      apply(@joined_path_private rho s(fun _ v=>v)head tail); [eapply IHg|eapply IHa]; eassumption.
    + apply in_map_iff in B as[tail[<- Tail]]. destruct(@guard_tests rho false head tail Tests)as[Th[G Tt]].
      apply(@joined_path_private rho s(fun _ v=>v)head tail); [eapply IHg|eapply IHb]; eassumption.
  - apply in_map_iff in Member as[head[<- Head]]; exact(IH rho check s n head Head Tests).
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    apply join_tests in Tests as[Th Tt]; apply joined_path_private; [eapply IHa|eapply IHb]; eassumption.
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    apply join_tests in Tests as[Th Tt]; apply joined_path_private; [eapply IH|eapply alias_load_private]; eassumption.
Qed.
Theorem bound_control_private rho check s env e n p :
  In p(expand_bound_control check s env e n) ->path_holds rho p ->path_private rho s p.
Proof.
  unfold expand_bound_control; destruct(resolve_bound_expr env e); intros Member Tests;
    [eapply alias_control_private; eassumption|contradiction].
Qed.
Theorem arguments_private es : forall rho check s env n p,
  In p(expand_arguments check s env es n) ->argument_holds rho p ->
  storage_apart rho(argument_delta p)(h(freeze s)).
Proof.
  induction es as[|e es IH]; intros rho check s env n p Member Tests; cbn in Member.
  - destruct Member as[<-|[]]; apply empty_storage_apart.
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    apply argument_holds_prepend in Tests as[Th Tt]; apply storage_apart_compose.
    + eapply bound_control_private; eassumption.
    + exact(IH rho check(expanded_state s(path_out head))env(expanded_next(path_out head))tail Tail Tt).
Qed.

Lemma arguments_delta_initialized es : forall check s env n p,
  In p(expand_arguments check s env es n) ->initialized_heap(argument_delta p).
Proof.
  induction es as[|e es IH]; intros check s env n p Member; cbn in Member.
  - destruct Member as[<-|[]]; constructor.
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    apply Forall_app; split; [eapply IH|eapply bound_delta_initialized]; eassumption.
Qed.
Lemma initialized_apart_disjoint pred rho first second m pf ps :
  initialized_heap first ->initialized_heap second ->storage_apart rho first second ->
  heap_meaning pred rho first m pf ->heap_meaning pred rho second m ps ->disjoint pf ps.
Proof.
  intros First Second Apart Hf Hs x F S.
  destruct(@initialized_heap_owns_cell pred rho first m pf x First Hf F)as[a[T[v[Member[Equal Value]]]]].
  destruct(@initialized_heap_owns_cell pred rho second m ps x Second Hs S)as[b[U[u[Member'[Equal' Value']]]]].
  apply(Apart a T(Some v)b U(Some u)Member Member'); congruence.
Qed.

(* No solver completeness, private-disjointness hypothesis, or runtime model is
   needed: the frozen formula's guards establish the separation themselves. *)
Theorem compiled_arguments_private pred nl rho check context w env es n id po pc :
  bounded_state n context ->below n(terms_vars env) ->below n(arguments_vars es) ->
  initialized_heap(h(freeze context)) ->heap_meaning pred rho(h(freeze context))(wmem w)po ->
  mixed_meaning pred nl rho [] w(compile_arguments_nl check context env es n id)pc ->disjoint pc po.
Proof.
  intros State Env Expr Shape Heap Meaning.
  apply close_argument_paths_member in Meaning as[p[Member Meaning]].
  destruct(@expand_arguments_bounded es check context env n p State Env Expr Member)as[Le[ExpandedBound PathBound]].
  assert(below(argument_next p)(hformula_vars(open_arguments_nl id p)))as Bound.
  { apply open_arguments_nl_bounded; [|exact PathBound].
    pose proof(bound_h ExpandedBound)as H; change(below(argument_next p)(flat_map resource_vars
      (argument_delta p++h(freeze context))))in H.
    rewrite flat_map_app in H; apply below_app in H; exact(proj1 H). }
  apply(@closed_arguments_nl_meaning pred nl rho w n id p pc Le Bound)in Meaning.
  destruct Meaning as[rho'[Agree[NL[Delta Tests]]]].
  assert(heap_meaning pred rho'(h(freeze context))(wmem w)po)as Old.
  { apply(@heap_agree pred rho rho'(h(freeze context))(bounded_agreement(bound_h State)Agree)); exact Heap. }
  eapply initialized_apart_disjoint; [eapply arguments_delta_initialized; exact Member|exact Shape| |exact Delta|exact Old].
  eapply arguments_private; eassumption.
Qed.

Theorem consume_arguments_private_sound pred nl rho cert check keep loc context env es n id s w po plan log Q final :
  symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
  models pred nl rho context w ->bounded_state n context ->arguments_scoped(length env)es ->
  below n(terms_vars env) ->below n(arguments_vars es) ->initialized_heap(h(freeze context)) ->
  heap_meaning pred rho(h(freeze context))(wmem w)po ->subperm po(wperm w) ->
  preserves_log Q ->consume_arguments_nl pred nl cert check keep loc context env es n id s plan log Q=(true,final) ->
  log_valid pred nl final ->
  exists values pc out ll lf,arguments_evaluate rho(map(denote rho)env)w es values /\nl id values w /\
    subperm pc(wperm w) /\mixed_meaning pred nl rho[]w(compile_arguments_nl check context env es n id)pc /\
    symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
    Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Sound Policy Model Wf Context State Scope Env Vars Shape Heap Subo Keep Run Valid.
  apply(@consume_arguments_nl_sound pred nl rho cert check keep loc context env es n id s w po plan log Q final);
    try assumption.
  intros pc Sub Meaning; eapply compiled_arguments_private; eassumption.
Qed.
