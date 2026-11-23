From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision StorageConsume ConsumeSplit ConditionalConsume QuantifiedAssertions QuantifiedControl
  ResourceProduction ProductionBinders MemoryFrame WriteCPS ReturnCall AssignmentCPS ProgramExec HybridContracts HybridProgram
  GuardedInvariant LoopBackedge LoopEntry LocalFrame SourceExamples SourceCallExamples HybridTemplateExamples
  HybridProgramExamples LoopBackedgeExamples LoopEntryExamples LoopPrefixes LoopControl Havoc SourceLoop SourceLoopExamples.
Import ListNotations.
Definition retained_base := State(Snapshot false [] [Storage(Cell(Lit 1)0(Some(Lit 7)))] [] [(3,Lit 1)] [])[].
Definition duplicate_entry := State(Snapshot true [NLAtom 0[Lit 1]]
  [Storage(Cell(Lit 1)0(Some(Sym 2)));Storage(Cell(Lit 1)0(Some(Lit 7)))]
  [Storage(Cell(Lit 1)0(Some(Sym 3)))] [(3,Lit 1)]old_guards)[].
Example duplicate_body_entry(Q:nat->continuation) :
  well_formed_guarded no_solver retained_base storage_invariant loop_guard 0 [] Q=Q 4 duplicate_entry[].
Proof. reflexivity. Qed.
Definition invalid_body := PAssign 91(DerefLvalue(CAtom(EValue(Lit 0))))(CAtom(EValue(Lit 9)))0.
Definition raw_body := check_guarded_body no_pred parameter_nl(fun _ _=>false)no_solver empty_write_updater empty_call_updater
  hybrid_bit_specs 0(fun _=>false)current_cell_plan retained_base storage_invariant loop_guard invalid_body 0[].
Example invalid_body_symbolically_succeeds : fst raw_body=true.
Proof. reflexivity. Qed.

Definition bad_heap_headers hs := match hs with
  | Storage(Cell(Lit 0)_ _)::_=>true
  | Storage(Cell(Lit a)_ _)::Storage(Cell(Lit b)_ _)::_=>Nat.eqb a b
  | _=>false end.
Lemma storage_address_owned pred rho a T v m p : resource_meaning pred rho(Storage(Cell a T v))m p ->
  denote rho a<>0 /\ p(denote rho a).
Proof. destruct v; cbn; intros [N [_ Own]]; (split; [exact N|apply Own; reflexivity]). Qed.
Lemma bad_heap_has_no_model pred rho hs m p : bad_heap_headers hs=true -> ~heap_meaning pred rho hs m p.
Proof.
  destruct hs as [|r hs]; [discriminate|]. destruct r as [[a T v]|]; [|discriminate].
  destruct a as [a| | |]; try discriminate; destruct a as [|a].
  - intros Bad [p1 [pr [D [J [R Rest]]]]].
    pose proof(@storage_address_owned pred rho(Lit 0)T v m p1 R)as[N Own]; apply N; reflexivity.
  - destruct hs as [|r hs]; [discriminate|]. destruct r as [[b U u]|]; [|discriminate].
    destruct b as [b| | |]; try discriminate; intro Bad; apply Nat.eqb_eq in Bad; subst b.
    intros [p1 [pr [D [J [R [p2 [prest [D2 [J2 [R2 Rest]]]]]]]]]].
    pose proof(@storage_address_owned pred rho(Lit(S a))T v m p1 R)as[N Own].
    pose proof(@storage_address_owned pred rho(Lit(S a))U u m p2 R2)as[N2 Own2].
    apply(D(S a)Own); apply J2; left; exact Own2.
Qed.
Lemma bad_log_check_sound log : forallb(fun v=>bad_heap_headers(h(antecedent v)))log=true ->
  Forall(fun v=>bad_heap_headers(h(antecedent v))=true)log.
Proof. induction log; cbn; intro H; [constructor|apply andb_true_iff in H as [Bad Rest]; constructor; auto]. Qed.
Lemma raw_bad_check : forallb(fun v=>bad_heap_headers(h(antecedent v)))(snd raw_body)=true.
Proof. reflexivity. Qed.
Lemma raw_log_has_bad_heaps : Forall(fun v=>bad_heap_headers(h(antecedent v))=true)(snd raw_body).
Proof. exact(@bad_log_check_sound(snd raw_body)raw_bad_check). Qed.
Theorem raw_body_log_is_vacuously_valid : log_valid no_pred parameter_nl(snd raw_body).
Proof.
  apply (@Forall_impl hybrid_vc(fun v=>bad_heap_headers(h(antecedent v))=true)(vc_valid no_pred parameter_nl)).
  - intros v Bad rho w Model; destruct Model as [[p [Sub Heap]] Rest]; exfalso; exact(@bad_heap_has_no_model no_pred rho(h(antecedent v))(wmem w)p Bad Heap).
  - exact raw_log_has_bad_heaps.
Qed.
Lemma retained_base_model : models no_pred parameter_nl(fun _=>0)retained_base caller_world.
Proof.
  pose proof hybrid_caller_model as [Heap [Opt [Env [Path NL]]]].
  split; [exact Heap|]. split; [constructor|]. split; [exact Env|]. split; constructor.
Qed.
Lemma retained_heap : heap_meaning no_pred(fun _=>0)(h(freeze retained_base))(wmem caller_world)(fun a=>a=1).
Proof.
  exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
  split; [intro a; tauto|]. split.
  - split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
  - intros a F; contradiction.
Qed.
Lemma retained_invariant : hybrid_meaning no_pred parameter_nl(fun _=>0)caller_world storage_invariant(fun a=>a=1).
Proof.
  split.
  - split; [reflexivity|]. split; [discriminate|exists 7; reflexivity].
  - exists 7; split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
Qed.
Lemma retained_guard_true : cevaluates(fun _=>0)caller_world loop_guard 7.
Proof. constructor; econstructor; [reflexivity|reflexivity|discriminate|reflexivity]. Qed.
Theorem invalid_body_not_concretely_safe : ~program_safe hybrid_bit_impl(fun _=>0)caller_world invalid_body.
Proof.
  intros [after [a [v [Addr [Eval Write]]]]].
  inversion Addr; subst; match goal with H:cevaluates _ _ (CAtom(EValue(Lit 0))) _ |- _ => inversion H; subst end.
  match goal with H:evaluates _ _ (EValue(Lit 0)) _ |- _ => inversion H; subst end.
  inversion Write; subst; contradiction.
Qed.
Definition local_vc := HVC 0(freeze retained_base)(local_frame_goal no_pred parameter_nl retained_base storage_invariant).
Theorem overlap_frame_check_invalid : ~vc_valid no_pred parameter_nl local_vc.
Proof.
  intro Valid; pose proof(Valid(fun _=>0)caller_world retained_base_model (fun a=>a=1)(fun a=>a=1)
    ltac:(intros a H; exact H)retained_invariant retained_heap)as D.
  exact(D 1 eq_refl eq_refl).
Qed.
Definition repaired_body := check_framed_body no_pred parameter_nl(fun _ _=>false)no_solver empty_write_updater empty_call_updater
  hybrid_bit_specs 0(fun _=>false)current_cell_plan retained_base storage_invariant loop_guard invalid_body 0[].
Lemma repaired_log_contains_frame_check : In local_vc(snd repaired_body).
Proof.
  unfold repaired_body,check_framed_body,check_local_frame; cbn [addcheck].
  apply check_guarded_body_keeps_log; left; reflexivity.
Qed.
Theorem repaired_body_cannot_validate : ~log_valid no_pred parameter_nl(snd repaired_body).
Proof.
  intro Valid; apply overlap_frame_check_invalid.
  apply Forall_forall with(x:=local_vc)in Valid; [exact Valid|exact repaired_log_contains_frame_check].
Qed.


(* Original two-attempt source loop, before adding the local-frame VC. *)
Definition unframed_loop :=
  let '(rb,lb):=raw_body in
  let '(ra,la):=source_loop_after no_pred parameter_nl(fun _ _=>false)no_solver(fun _=>false)(fun _=>false)current_cell_plan
    hybrid_caller_state storage_invariant loop_guard 0 lb(fun _=>pass_arm) in
  combine_loop hybrid_caller_state 9 loop_guard rb ra la.
Lemma after_attempt_pass log :
  source_loop_after no_pred parameter_nl(fun _ _=>false)no_solver(fun _=>false)(fun _=>false)current_cell_plan
    hybrid_caller_state storage_invariant loop_guard 0 log(fun _=>pass_arm)=(true,SourceLoopExamples.entry_log++log).
Proof. reflexivity. Qed.
Example actual_unframed_loop_log : unframed_loop=(true,SourceLoopExamples.entry_log++snd raw_body).
Proof.
  unfold unframed_loop.
  destruct raw_body as[rb lb]eqn:E.
  pose proof invalid_body_symbolically_succeeds as B; rewrite E in B; cbn in B; subst rb.
  rewrite after_attempt_pass; reflexivity.
Qed.
Theorem unframed_loop_accepted_but_unsafe : fst unframed_loop=true /\ log_valid no_pred parameter_nl(snd unframed_loop) /\
  ~while_prefix_safe hybrid_bit_impl(fun _=>0)loop_guard invalid_body caller_world.
Proof.
  rewrite actual_unframed_loop_log; split; [reflexivity|]. split.
  - apply Forall_app; split; [exact SourceLoopExamples.entry_log_valid|exact raw_body_log_is_vacuously_valid].
  - intro Safe; destruct(Safe 0 caller_world(WP_zero hybrid_bit_impl(fun _=>0)loop_guard invalid_body caller_world))as[v [Guard Body]].
    assert(v=7)as Value by (eapply cevaluates_deterministic; [exact Guard|exact retained_guard_true]); subst v.
    apply invalid_body_not_concretely_safe,Body; discriminate.
Qed.
Definition framed_loop := exec_source_loop no_pred parameter_nl(fun _ _=>false)no_solver empty_write_updater empty_call_updater
  hybrid_bit_specs 0 9(fun _=>true)(fun _=>false)(fun _=>false)current_cell_plan hybrid_caller_state
  storage_invariant loop_guard invalid_body 0[](fun _=>pass_arm).
Example repaired_body_symbolically_succeeds : fst repaired_body=true.
Proof. reflexivity. Qed.
Local Opaque check_framed_body source_loop_after.
Example actual_framed_loop_log : framed_loop=(true,SourceLoopExamples.entry_log++snd repaired_body).
Proof.
  assert (loop_seed(fun _=>true)(fun _=>false)hybrid_caller_state 0=(retained_base,0))as Seed by reflexivity.
  unfold framed_loop,exec_source_loop; rewrite Seed.
  unfold loop_checks; cbv beta iota zeta.
  set (attempt:=check_framed_body no_pred parameter_nl(fun _ _=>false)no_solver empty_write_updater empty_call_updater
    hybrid_bit_specs 0(fun _=>false)current_cell_plan retained_base storage_invariant loop_guard invalid_body 0[]).
  assert(attempt=repaired_body)as Attempt by reflexivity.
  rewrite Attempt; clear Attempt; clearbody attempt.
  destruct repaired_body as[rb lb]eqn:E.
  pose proof repaired_body_symbolically_succeeds as B; rewrite E in B; cbn in B; subst rb.
  rewrite after_attempt_pass; reflexivity.
Qed.
Theorem source_loop_repair_rejects_the_counterexample : ~log_valid no_pred parameter_nl(snd framed_loop).
Proof.
  rewrite actual_framed_loop_log; intro Valid; apply repaired_body_cannot_validate.
  apply Forall_app in Valid; exact(proj2 Valid).
Qed.
