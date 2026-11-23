From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision ResourceFilter StorageConsume ConsumeSplit ConsumeFrame ConditionalConsume
  QuantifiedAssertions MixedAssertions MixedMatching MixedConsumeCPS SourceExamples StorageExamples PrecisionExample.
Import ListNotations.
Set Implicit Arguments.

(* A precise prefix consumes p=A or B from p*B. Its concrete footprint is A.
   Turning on hybrid fallback inside the SAME assertion can then consume A
   again, while the whole target p*A chooses p=B and needs the retained B. *)
Definition transition_formula := MCSequence
  (MCNL(NLAtom 0[])(FSpine(CResource(Predicate 0[]))))
  (MCFormal(FSpine(CResource(Storage first_cell)))).
Definition transition_entry := with_mode checked_entry false.
Definition transition_nl : nl_interpretation := fun _ _ _=>True.
Definition fragmentwise_transition check (K:consume_cont) :=
  consume_control choice_pred conservative_policy check transition_entry
    [Predicate 0[];Storage choice_cell][](FSpine(CResource(Predicate 0[])))[choice_top_vc]
    (fun first=>let promoted:=mixed_finish_nl(fun _=>true)first in
      consume_control choice_pred conservative_policy check(eval_state promoted)
        (remaining_h promoted)(remaining_opt promoted)(FSpine(CResource(Storage first_cell)))
        (consume_log promoted)K).
Lemma transition_initial_model : models choice_pred transition_nl rho_entry transition_entry choice_world.
Proof. destruct choice_entry_models as[H[O[E[P N]]]]; split; [exact H|]. split; [exact O|]. split; [exact E|]. split; [exact P|constructor]. Qed.
Lemma transition_precise_wf : heap_wf(freeze transition_entry).
Proof. split; [constructor|reflexivity]. Qed.
Lemma transition_target_meaning rho w p :
  mixed_control_meaning choice_pred transition_nl rho w transition_formula p <->sep ambiguous A(wmem w)p.
Proof.
  cbn; split.
  - intros[pa[pb[D[J[[NL P]C]]]]]; exists pa,pb; split; [exact D|]. split; [exact J|]. split; assumption.
  - intros[pa[pb[D[J[P C]]]]]; exists pa,pb; split; [exact D|]. split; [exact J|]. split; [split; [exact I|exact P]|exact C].
Qed.
Lemma transition_target_is_satisfiable :
  mixed_control_meaning choice_pred transition_nl rho_entry choice_world transition_formula(union_perm one two).
Proof. apply transition_target_meaning,target_holds. Qed.
Theorem fragmentwise_promotion_retains_wrong_frame check K :
  symcheck_sound check ->check[](sprop_terms_eq[][])=true ->
  check[](sprop_not(sprop_eq(Lit 2)(Lit 1)))=true ->
  fragmentwise_transition check K=K(ConsumeAnswer checked_exit[Storage choice_cell][][choice_cell_vc;choice_top_vc]).
Proof.
  intros Sound Match Neq.
  assert(check[](sprop_and(sprop_eq(Lit 1)(Lit 2))(sprop_eq(Lit 7)(Lit 9)))=false)as NoMatch.
  { eapply impossible_check_false with(rho:=rho_entry); [exact Sound|constructor|cbn; intros[E _]; discriminate]. }
  unfold fragmentwise_transition; cbn[consume_control consume_split].
  unfold split_predicate,heap_rem_pred; cbn; rewrite Match; cbn.
  unfold split_storage,rem_access; cbn; rewrite NoMatch; cbn.
  unfold keep_access,keep_access_original; cbn; rewrite Neq; reflexivity.
Qed.
Lemma fragmentwise_generated_checks_are_valid : log_valid choice_pred transition_nl[choice_cell_vc;choice_top_vc].
Proof.
  assert(forall rho w,snapshot_models choice_pred transition_nl rho(freeze choice_entry)w ->
    snapshot_models choice_pred read_nl rho(freeze choice_entry)w)as Convert.
  { intros rho w[H[O[E[P N]]]]; split; [exact H|]. split; [exact O|]. split; [exact E|]. split; [exact P|constructor]. }
  constructor; [intros rho w M; apply choice_cell_vc_valid,Convert,M|].
  constructor; [intros rho w M; apply choice_top_vc_valid,Convert,M|constructor].
Qed.
Theorem retained_cell_is_not_a_valid_residual pc :
  mixed_control_meaning choice_pred transition_nl rho_entry choice_world transition_formula pc ->
  ~symbolic_models choice_pred rho_entry(freeze(with_heaps checked_exit[Storage choice_cell][]))(transfer choice_world pc).
Proof.
  intro Target; apply transition_target_meaning in Target.
  pose proof(callee_owns_two Target)as Consumed.
  intros[[pr[Sub[pa[pe[D[J[Cell Empty]]]]]]]Rest].
  destruct Cell as[Nonzero[Value Own]].
  assert(pr 2)as Here by(apply J; left; apply Own; reflexivity).
  exact(proj2(Sub 2 Here)Consumed).
Qed.
Theorem whole_boundary_rejects_repeated_consumption check K :
  symcheck_sound check ->check[](sprop_terms_eq[][])=true ->
  consume_mixed_control choice_pred conservative_policy check(fun _=>true)transition_entry
    [Predicate 0[];Storage choice_cell][]transition_formula[choice_top_vc]K=(false,[choice_top_vc]).
Proof.
  intros Sound Match.
  assert(check[](sprop_and(sprop_eq(Lit 1)(Lit 2))(sprop_eq(Lit 7)(Lit 9)))=false)as NoMatch.
  { eapply impossible_check_false with(rho:=rho_entry); [exact Sound|constructor|cbn; intros[E _]; discriminate]. }
  unfold consume_mixed_control; cbn[transition_formula consume_mixed_pending consume_control consume_split].
  unfold split_predicate,heap_rem_pred; cbn; rewrite Match; cbn.
  unfold split_storage,rem_access; cbn; rewrite NoMatch; reflexivity.
Qed.
