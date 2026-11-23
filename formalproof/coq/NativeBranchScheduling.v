From Coq Require Import List Arith Bool Lia Sorting.Permutation.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS
  EvalModes PredicateConsume HeapWellFormed ProductionBinders MemoryFrame WriteCPS
  WriteBounds SourceExec PointResultReuse ContinuationReuse.
Import ListNotations.
Set Implicit Arguments.

(* Forking changes ledger transport: both workers receive the frozen prefix,
   whereas BranchCPS.branch threads the first ledger into the second. We prove
   the independent-ledger rule directly. No arbitrary continuation is assumed
   insensitive to its incoming ledger, nor are alternative heaps starred.
   C-stack/COW, pending registry, AST frontier, descriptor isolation and atomic
   allocator correspondence remain explicit native representation obligations. *)
Definition fork_branch (check : symcheck) s P (Qt Qf : continuation) log :=
  let skipped := negb (isHybrid (freeze s)) in
  let '(rt,lt) := if check (pi (freeze s)) (sprop_not P)
    then (skipped,log) else Qt (assume s P) log in
  let '(rf,lf) := if check (pi (freeze s)) P
    then (skipped,log) else Qf (assume s (sprop_not P)) log in
  combine s P rt rf (lt ++ lf).

Lemma fork_branch_keeps_prefix check s P Qt Qf log :
  preserves_log Qt -> preserves_log Qf ->
  forall vc, In vc log -> In vc (snd (fork_branch check s P Qt Qf log)).
Proof.
  intros KeepT KeepF vc Member; unfold fork_branch.
  destruct (check (pi (freeze s)) (sprop_not P)) eqn:SkipT;
    destruct (check (pi (freeze s)) P) eqn:SkipF;
    try destruct (Qt (assume s P) log) as [rt lt] eqn:TrueRun;
    try destruct (Qf (assume s (sprop_not P)) log) as [rf lf] eqn:FalseRun;
    apply combine_keeps_log; apply in_or_app; left; try exact Member.
  all: specialize (KeepT (assume s P) log vc Member); rewrite TrueRun in KeepT; exact KeepT.
Qed.

Theorem fork_branch_true_sound pred nl rho s w check P Qt Qf log final :
  symcheck_sound check -> models pred nl rho s w -> prop_meaning P rho ->
  fork_branch check s P Qt Qf log = (true,final) -> log_valid pred nl final ->
  exists lt, Qt (assume s P) log = (true,lt) /\
    log_valid pred nl lt /\ models pred nl rho (assume s P) w.
Proof.
  intros Sound Model Truth Run Valid.
  assert (check (pi (freeze s)) (sprop_not P)=false) as Feasible.
  { destruct (check (pi (freeze s)) (sprop_not P)) eqn:C; [|reflexivity].
    destruct Model as [_ [_ [_ [Path _]]]].
    pose proof (Sound _ _ C rho Path) as Contra; simpl in Contra; contradiction. }
  unfold fork_branch in Run; rewrite Feasible in Run.
  destruct (Qt (assume s P) log) as [rt lt] eqn:TrueRun.
  destruct (if check (pi (freeze s)) P then (negb (isHybrid (freeze s)),log)
            else Qf (assume s (sprop_not P)) log) as [rf lf] eqn:FalseRun.
  destruct (@combine_sound pred nl rho s w P rt rf (lt++lf) final Model Run Valid) as [T _].
  specialize (T Truth); subst rt.
  exists lt; split; [reflexivity|]; split.
  - eapply valid_sublog; [|exact Valid]. intros vc Member.
    assert (In vc (snd (combine s P true rf (lt++lf)))) as InFinal.
    { apply combine_keeps_log,in_or_app; auto. }
    now rewrite Run in InFinal.
  - apply assume_models; auto.
Qed.

Theorem fork_branch_false_sound pred nl rho s w check P Qt Qf log final :
  symcheck_sound check -> models pred nl rho s w -> ~ prop_meaning P rho ->
  fork_branch check s P Qt Qf log = (true,final) -> log_valid pred nl final ->
  exists lf, Qf (assume s (sprop_not P)) log = (true,lf) /\
    log_valid pred nl lf /\ models pred nl rho (assume s (sprop_not P)) w.
Proof.
  intros Sound Model Falsity Run Valid.
  assert (check (pi (freeze s)) P=false) as Feasible.
  { destruct (check (pi (freeze s)) P) eqn:C; [|reflexivity].
    destruct Model as [_ [_ [_ [Path _]]]].
    pose proof (Sound _ _ C rho Path) as Contra; contradiction. }
  unfold fork_branch in Run; rewrite Feasible in Run.
  destruct (if check (pi (freeze s)) (sprop_not P) then (negb (isHybrid (freeze s)),log)
            else Qt (assume s P) log) as [rt lt] eqn:TrueRun.
  destruct (Qf (assume s (sprop_not P)) log) as [rf lf] eqn:FalseRun.
  destruct (@combine_sound pred nl rho s w P rt rf (lt++lf) final Model Run Valid) as [_ F].
  specialize (F Falsity); subst rf.
  exists lf; split; [reflexivity|]; split.
  - eapply valid_sublog; [|exact Valid]. intros vc Member.
    assert (In vc (snd (combine s P rt true (lt++lf)))) as InFinal.
    { apply combine_keeps_log,in_or_app; auto. }
    now rewrite Run in InFinal.
  - apply assume_models; auto.
Qed.

(* Every task owns its full source-CPS continuation, state, supply and ledger.
   A schedule is a permutation, so it cannot drop an alternative. *)
Definition scheduled_source_results pred check upd tasks :=
  map (resume_source pred check upd) tasks.
Definition scheduled_source_ledger pred check upd tasks :=
  concat (map (@snd bool (list hybrid_vc)) (scheduled_source_results pred check upd tasks)).

Theorem schedule_retains_all_results pred check upd tasks schedule :
  Permutation tasks schedule ->
  Permutation (scheduled_source_results pred check upd tasks)
              (scheduled_source_results pred check upd schedule).
Proof. apply Permutation_map. Qed.

Theorem schedule_keeps_every_worker_vc pred check upd tasks task vc :
  In task tasks -> In vc (snd (resume_source pred check upd task)) ->
  In vc (scheduled_source_ledger pred check upd tasks).
Proof.
  intros Member VC; unfold scheduled_source_ledger,scheduled_source_results.
  apply in_concat; exists (snd (resume_source pred check upd task)); split; [|exact VC].
  apply in_map_iff; exists (resume_source pred check upd task); split; [reflexivity|].
  now apply in_map.
Qed.

Theorem schedule_keeps_every_entry_vc pred check upd tasks task vc :
  In task tasks ->
  (forall next, preserves_log (resume_return task next)) ->
  In vc (cache_log (resume_context task)) ->
  In vc (scheduled_source_ledger pred check upd tasks).
Proof.
  intros Member Keep VC; eapply schedule_keeps_every_worker_vc; [exact Member|].
  eapply source_resume_keeps_log; eauto.
Qed.

Theorem invalid_worker_vc_cannot_be_hidden pred nl check upd tasks task vc :
  In task tasks -> In vc (snd (resume_source pred check upd task)) ->
  ~ vc_valid pred nl vc -> ~ log_valid pred nl (scheduled_source_ledger pred check upd tasks).
Proof.
  intros Member VC Invalid Valid; apply Invalid.
  unfold log_valid in Valid; apply Forall_forall with (x:=vc) in Valid; [exact Valid|].
  eapply schedule_keeps_every_worker_vc; eauto.
Qed.

Theorem scheduled_worker_source_sound pred nl rho check upd tasks task w final :
  In task tasks ->
  symcheck_sound check -> predicates_local pred ->
  write_updater_sound pred nl upd -> write_updater_scoped upd ->
  models pred nl rho (cache_input (resume_context task)) w ->
  heap_wf (freeze (cache_input (resume_context task))) ->
  bounded_state (cache_next (resume_context task)) (cache_input (resume_context task)) ->
  below (cache_next (resume_context task)) (statement_vars (cache_statement (resume_context task))) ->
  (forall next, preserves_log (resume_return task next)) ->
  resume_source pred check upd task = (true,final) ->
  log_valid pred nl (scheduled_source_ledger pred check upd tasks) ->
  execution_result pred nl rho w (cache_next (resume_context task))
    (cache_statement (resume_context task)) (resume_return task).
Proof.
  intros Member Sound Local Update Scope Model Wf Bound Vars Keep Run Valid.
  eapply source_resume_sound; eauto.
  eapply valid_sublog; [|exact Valid]. intros vc VC.
  eapply schedule_keeps_every_worker_vc; [exact Member|]; now rewrite Run.
Qed.

Definition shared_fresh_step (supply minimum : nat) :=
  let issued := Nat.max supply minimum in (issued,S issued).
Theorem shared_fresh_respects_local_and_global supply minimum :
  supply <= fst (shared_fresh_step supply minimum) /\
  minimum <= fst (shared_fresh_step supply minimum) /\
  fst (shared_fresh_step supply minimum) < snd (shared_fresh_step supply minimum).
Proof. unfold shared_fresh_step; cbn; pose proof (Nat.le_max_l supply minimum); pose proof (Nat.le_max_r supply minimum); lia. Qed.
Theorem successive_workers_have_distinct_fresh supply first second :
  fst (shared_fresh_step supply first) <
  fst (shared_fresh_step (snd (shared_fresh_step supply first)) second).
Proof.
  change (Nat.max supply first < Nat.max (S (Nat.max supply first)) second).
  pose proof (Nat.le_max_l (S (Nat.max supply first)) second); lia.
Qed.

Print Assumptions fork_branch_keeps_prefix.
Print Assumptions fork_branch_true_sound.
Print Assumptions fork_branch_false_sound.
Print Assumptions schedule_retains_all_results.
Print Assumptions schedule_keeps_every_worker_vc.
Print Assumptions schedule_keeps_every_entry_vc.
Print Assumptions invalid_worker_vc_cannot_be_hidden.
Print Assumptions scheduled_worker_source_sound.
Print Assumptions shared_fresh_respects_local_and_global.
Print Assumptions successive_workers_have_distinct_fresh.

(* Provider-only scheduling. Native C transitions have already run. Receipts
   retain their complete semantic request; transport/hash/environment fidelity
   and independence of native path objects remain representation interfaces.
   Completion order can vary, while collection/application follows input order.
   A fixed, sound updater is still required; binding is not oracle soundness. *)
Record path_update_request := PathUpdateRequest {
  path_request_ticket : nat;
  path_request_code : nat;
  path_request_before : state;
  path_request_event : write_event;
  path_request_after : state
}.
Record path_update_reply := PathUpdateReply {
  path_reply_request : path_update_request;
  path_reply_facts : list nl_atom
}.
Definition path_reply_ticket r := path_request_ticket (path_reply_request r).
Definition find_path_reply ticket replies :=
  find (fun r => Nat.eqb ticket (path_reply_ticket r)) replies.

Lemma unique_reply_ticket replies left right :
  NoDup (map path_reply_ticket replies) ->
  In left replies -> In right replies ->
  path_reply_ticket left = path_reply_ticket right -> left = right.
Proof.
  induction replies as [|head tail IH]; cbn; [tauto|].
  intros Unique L R Same; inversion Unique as [|? ? Fresh Rest]; subst.
  destruct L as [<-|L]; destruct R as [<-|R]; auto.
  - exfalso; apply Fresh; rewrite Same; now apply in_map.
  - exfalso; apply Fresh; rewrite <- Same; now apply in_map.
Qed.

Theorem completion_order_preserves_bound_lookup replies schedule ticket :
  NoDup (map path_reply_ticket replies) -> Permutation replies schedule ->
  find_path_reply ticket replies = find_path_reply ticket schedule.
Proof.
  intros Unique Order; unfold find_path_reply.
  destruct (find (fun r => Nat.eqb ticket (path_reply_ticket r)) replies)
    as [left|] eqn:L;
  destruct (find (fun r => Nat.eqb ticket (path_reply_ticket r)) schedule)
    as [right|] eqn:R; auto.
  - apply find_some in L; apply find_some in R; destruct L as [LM LK]; destruct R as [RM RK].
    apply Nat.eqb_eq in LK; apply Nat.eqb_eq in RK.
    f_equal; eapply unique_reply_ticket; eauto.
    + eapply Permutation_in; [apply Permutation_sym; exact Order|exact RM].
    + congruence.
  - apply find_some in L; destruct L as [Member Key].
    apply find_none with (x:=left) in R.
    + congruence.
    + eapply Permutation_in; eauto.
  - apply find_some in R; destruct R as [Member Key].
    apply find_none with (x:=right) in L.
    + congruence.
    + eapply Permutation_in; [apply Permutation_sym; exact Order|exact Member].
Qed.

Definition collect_path_reply
    (matches : path_update_request -> path_update_request -> bool) request replies :=
  match find_path_reply (path_request_ticket request) replies with
  | Some reply => if matches request (path_reply_request reply)
      then Some (path_reply_facts reply) else None
  | None => None
  end.
Definition collect_path_updates matches requests replies :=
  map (fun request => collect_path_reply matches request replies) requests.

Theorem completion_order_preserves_all_ordered_updates matches requests replies schedule :
  NoDup (map path_reply_ticket replies) -> Permutation replies schedule ->
  collect_path_updates matches requests replies = collect_path_updates matches requests schedule.
Proof.
  intros Unique Order; unfold collect_path_updates; apply map_ext; intro request.
  unfold collect_path_reply; now rewrite (completion_order_preserves_bound_lookup
    (path_request_ticket request) Unique Order).
Qed.

Theorem collection_keeps_every_path_slot matches requests replies :
  length (collect_path_updates matches requests replies) = length requests.
Proof. apply map_length. Qed.

Theorem missing_reply_is_not_a_sibling_result matches request replies :
  find_path_reply (path_request_ticket request) replies = None ->
  collect_path_reply matches request replies = None.
Proof. intro Missing; unfold collect_path_reply; now rewrite Missing. Qed.

Theorem accepted_reply_has_exact_request matches request replies facts :
  (forall a b, matches a b = true -> a = b) ->
  collect_path_reply matches request replies = Some facts ->
  exists reply, In reply replies /\ path_reply_request reply = request /\
    path_reply_facts reply = facts.
Proof.
  intros Match Accepted; unfold collect_path_reply in Accepted.
  destruct (find_path_reply (path_request_ticket request) replies) as [reply|] eqn:Found;
    [|discriminate].
  destruct (matches request (path_reply_request reply)) eqn:Bound; [|discriminate].
  inversion Accepted; subst facts; exists reply; split.
  - unfold find_path_reply in Found; now apply find_some in Found as [Member _].
  - split; [symmetry; now apply Match|reflexivity].
Qed.

Definition path_reply_computed upd reply :=
  let request := path_reply_request reply in
  path_reply_facts reply = upd (path_request_code request) (path_request_before request)
    (path_request_event request) (path_request_after request).

Theorem collected_facts_are_current_oracle matches upd request replies facts :
  (forall a b, matches a b = true -> a = b) ->
  Forall (path_reply_computed upd) replies ->
  collect_path_reply matches request replies = Some facts ->
  facts = upd (path_request_code request) (path_request_before request)
    (path_request_event request) (path_request_after request).
Proof.
  intros Match Computed Accepted.
  destruct (@accepted_reply_has_exact_request matches request replies facts Match Accepted)
    as [reply [Member [Bound Facts]]].
  apply Forall_forall with (x:=reply) in Computed; [|exact Member].
  unfold path_reply_computed in Computed; now rewrite Bound,Facts in Computed.
Qed.

Theorem collected_path_facts_sound pred nl matches upd request replies facts rho w w' :
  (forall a b, matches a b = true -> a = b) ->
  Forall (path_reply_computed upd) replies ->
  collect_path_reply matches request replies = Some facts ->
  write_updater_sound pred nl upd ->
  models pred nl rho (path_request_before request) w ->
  concrete_write w (denote rho (write_address (path_request_event request)))
    (write_type (path_request_event request))
    (denote rho (write_value (path_request_event request))) w' ->
  symbolic_models pred rho (freeze (path_request_after request)) w' ->
  Forall (fun fact => nl_holds nl rho fact w') facts.
Proof.
  intros Match Computed Accepted Sound Before Write After.
  rewrite (@collected_facts_are_current_oracle matches upd request replies facts Match Computed Accepted).
  eapply Sound; eauto.
Qed.

Print Assumptions unique_reply_ticket.
Print Assumptions completion_order_preserves_bound_lookup.
Print Assumptions completion_order_preserves_all_ordered_updates.
Print Assumptions collection_keeps_every_path_slot.
Print Assumptions missing_reply_is_not_a_sibling_result.
Print Assumptions accepted_reply_has_exact_request.
Print Assumptions collected_facts_are_current_oracle.
Print Assumptions collected_path_facts_sound.

Theorem collected_update_is_serial_transition matches upd request replies facts :
  (forall a b, matches a b = true -> a = b) ->
  Forall (path_reply_computed upd) replies ->
  collect_path_reply matches request replies = Some facts ->
  with_eta (path_request_after request) facts =
    update_write upd (path_request_code request) (path_request_before request)
      (path_request_event request) (path_request_after request).
Proof.
  intros Match Computed Accepted.
  rewrite (@collected_facts_are_current_oracle matches upd request replies facts Match Computed Accepted).
  reflexivity.
Qed.

Theorem collected_nl_keeps_resources_and_obligations request facts :
  let out := with_eta (path_request_after request) facts in
  h (freeze out) = h (freeze (path_request_after request)) /\
  hopt (freeze out) = hopt (freeze (path_request_after request)) /\
  gamma (freeze out) = gamma (freeze (path_request_after request)) /\
  pi (freeze out) = pi (freeze (path_request_after request)) /\
  vcs out = vcs (path_request_after request).
Proof. repeat split; reflexivity. Qed.

Print Assumptions collected_update_is_serial_transition.
Print Assumptions collected_nl_keeps_resources_and_obligations.
