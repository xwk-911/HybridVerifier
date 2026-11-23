From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS
  PredicateConsume ResourceProduction ProductionBounds ProductionBinders QuantifiedSupport Expand
  MixedAssertions MixedProduction MixedReadExpansion MixedArgumentExpansion
  ReadArguments ArgumentCoverage InitializedLoadCoverage SourceArgumentCompilation.
Import ListNotations.
Set Implicit Arguments.

Lemma add_resources_bounded n s rs : bounded_state n s ->
  below n(flat_map resource_vars rs) ->bounded_state n(add_resources s rs).
Proof.
  revert s; induction rs as[|r rs IH]; intros s State Resources.
  - rewrite add_resources_nil; exact State.
  - cbn in Resources; apply below_app in Resources as[R Rs].
    change(bounded_state n(produce_chunk(add_resources s rs)r)).
    apply produce_chunk_bounded; [apply IH; assumption|exact R].
Qed.

(* Explicit resource atoms are available while expanding subsequent reads.
   Only new read chunks are then added, so shared cells are transferred once. *)
Definition compile_resource_arguments check context rs env es n id :=
  HSep(HPhi(quote_read_body rs []))
    (compile_arguments_nl check(add_resources context rs)env es n id).
Lemma compile_resource_arguments_bounded check context rs env es n id :
  below n(flat_map resource_vars rs) ->
  below n(hformula_vars(compile_resource_arguments check context rs env es n id)).
Proof.
  intro Bound; unfold compile_resource_arguments; cbn[hformula_vars].
  apply below_app; split.
  - rewrite quote_read_body_vars,app_nil_r; exact Bound.
  - apply close_argument_paths_bounded.
Qed.

Theorem source_resource_arguments_compile pred nl rho check context w rs env es n id :
  symcheck_sound check ->models pred nl rho context w ->bounded_state n context ->
  below n(flat_map resource_vars rs) ->below n(terms_vars env) ->below n(arguments_vars es) ->
  arguments_scoped(length env)es ->initialized_heap(h(freeze context)) ->initialized_heap rs ->
  argument_locals_covered(gamma(freeze context))env es ->
  production_frame pred rho context w rs ->source_argument_nl nl rho env w es id ->
  exists pc po,mixed_meaning pred nl rho [] w(compile_resource_arguments check context rs env es n id)pc /\
    subperm pc(wperm w) /\heap_meaning pred rho(h(freeze context))(wmem w)po /\
    subperm po(wperm w) /\disjoint pc po.
Proof.
  intros Sound Model State Resources Env Vars Scope Shape Explicit Locals Frame Source.
  assert(models pred nl rho(add_resources context rs)w)as Augmented.
  { apply produce_resources_sound; assumption. }
  assert(bounded_state n(add_resources context rs))as Bound by(apply add_resources_bounded; assumption).
  assert(initialized_heap(h(freeze(add_resources context rs))))as Initialized.
  { apply Forall_app; auto. }
  destruct(@source_arguments_compile pred nl rho check(add_resources context rs)w env es n id
    Sound Augmented Bound Env Vars Scope Initialized Locals Source)
    as[pd[pq[Formula[Subd[Heap[Subq Separate]]]]]].
  destruct(@heap_append_split pred rho rs(h(freeze context))(wmem w)pq Heap)
    as[pe[po[Extra[Old[Disj Join]]]]].
  exists(union_perm pe pd),po; split.
  - unfold compile_resource_arguments; cbn[mixed_meaning]; exists pe,pd; split.
    + intros x E D; apply(Separate x D); apply Join; left; exact E.
    + split; [intro x; reflexivity|]. split; [|exact Formula].
      apply quote_read_body_meaning; split; [exact Extra|constructor].
  - split.
    + intros x[E|D]; [apply Subq,Join; left; exact E|exact(Subd x D)].
    + split; [exact Old|]. split.
      * intros x O; apply Subq,Join; right; exact O.
      * intros x[E|D]O; [exact(Disj x E O)|apply(Separate x D); apply Join; right; exact O].
Qed.

Theorem produce_source_resource_arguments_sound pred nl rho check context w rs env es n id log Q final :
  symcheck_sound check ->models pred nl rho context w ->heap_wf(freeze context) ->bounded_state n context ->
  below n(flat_map resource_vars rs) ->below n(terms_vars env) ->below n(arguments_vars es) ->
  arguments_scoped(length env)es ->initialized_heap(h(freeze context)) ->initialized_heap rs ->
  argument_locals_covered(gamma(freeze context))env es ->
  production_frame pred rho context w rs ->source_argument_nl nl rho env w es id ->
  (forall next,preserves_log(Q next)) ->
  produce_mixed check context(compile_resource_arguments check context rs env es n id)n log Q=(true,final) ->
  log_valid pred nl final ->
  exists rho' next out pout po pc ll lf,
    agrees_below n rho rho' /\n<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out) /\
    heap_meaning pred rho'(h(freeze out))(wmem w)pout /\joins po pc pout /\
    Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Sound Model Wf State Resources Env Vars Scope Shape Explicit Locals Frame Source Keep Run Valid.
  destruct(@source_resource_arguments_compile pred nl rho check context w rs env es n id
    Sound Model State Resources Env Vars Scope Shape Explicit Locals Frame Source)
    as[pc[po[Meaning[Sub[Heap[Subo Separate]]]]]].
  destruct(@produce_mixed_sound pred nl rho check context w
    (compile_resource_arguments check context rs env es n id)n po pc log Q final
    Sound Model Wf State(@compile_resource_arguments_bounded check context rs env es n id Resources)
    Heap Subo Meaning Sub Separate Keep Run Valid)
    as[rho'[next[out[pout[ll[lf Facts]]]]]].
  exists rho',next,out,pout,po,pc,ll,lf; exact Facts.
Qed.

Theorem compiled_resource_arguments_source pred nl rho check context w rs env es n id pc po :
  symcheck_sound check ->models pred nl rho context w ->bounded_state n context ->
  below n(flat_map resource_vars rs) ->below n(terms_vars env) ->below n(arguments_vars es) ->
  arguments_scoped(length env)es ->
  heap_meaning pred rho(h(freeze context))(wmem w)po ->subperm po(wperm w) ->
  mixed_meaning pred nl rho [] w(compile_resource_arguments check context rs env es n id)pc ->
  subperm pc(wperm w) ->disjoint pc po ->
  production_frame pred rho context w rs /\source_argument_nl nl rho env w es id.
Proof.
  intros Sound Model State Resources Env Vars Scope Old Subo Meaning Subc Separate.
  destruct Meaning as[pe[pd[Disj[Join[Extra Formula]]]]].
  apply quote_read_body_meaning in Extra as[Extra Tests].
  assert(subperm pe(wperm w))as Sube by(intros x E; apply Subc,Join; left; exact E).
  assert(subperm pd(wperm w))as Subd by(intros x D; apply Subc,Join; right; exact D).
  assert(disjoint pe po)as Sepo by(intros x E O; apply(Separate x); [apply Join; left; exact E|exact O]).
  assert(production_frame pred rho context w rs)as Frame by(exists po,pe; auto).
  split; [exact Frame|].
  destruct(@heap_join pred rho rs(h(freeze context))(wmem w)pe po Extra Old Sepo)as[pq[Heap Jq]].
  apply(@compiled_arguments_nl_evaluate pred nl rho check(add_resources context rs)w env es n id pq pd).
  - exact Sound.
  - apply produce_resources_sound; assumption.
  - apply add_resources_bounded; assumption.
  - exact Scope.
  - exact Env.
  - exact Vars.
  - exact Heap.
  - intros x H; apply Jq in H as[E|O]; [exact(Sube x E)|exact(Subo x O)].
  - exact Formula.
  - exact Subd.
  - intros x D H; apply Jq in H as[E|O]; [exact(Disj x E D)|].
    apply(Separate x); [apply Join; right; exact D|exact O].
Qed.

Theorem shared_resource_compilation_equivalent pred nl rho check context w rs env es n id :
  symcheck_sound check ->models pred nl rho context w ->bounded_state n context ->
  below n(flat_map resource_vars rs) ->below n(terms_vars env) ->below n(arguments_vars es) ->
  arguments_scoped(length env)es ->initialized_heap(h(freeze context)) ->initialized_heap rs ->
  argument_locals_covered(gamma(freeze context))env es ->
  (production_frame pred rho context w rs /\source_argument_nl nl rho env w es id <->
   exists pc po,mixed_meaning pred nl rho [] w(compile_resource_arguments check context rs env es n id)pc /\
     subperm pc(wperm w) /\heap_meaning pred rho(h(freeze context))(wmem w)po /\
     subperm po(wperm w) /\disjoint pc po).
Proof.
  intros Sound Model State Resources Env Vars Scope Shape Explicit Locals; split.
  - intros[Frame Source]; apply source_resource_arguments_compile; assumption.
  - intros[pc[po[Meaning[Sub[Heap[Subo Separate]]]]]].
    eapply compiled_resource_arguments_source; eassumption.
Qed.
