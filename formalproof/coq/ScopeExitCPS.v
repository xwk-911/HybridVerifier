From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume Consolidate
  StorageConsume ConsumeStorageCPS ResourceProduction ProductionBounds MemoryFrame WriteCPS WriteBounds ProgramExec DeclarationCPS.
Import ListNotations.
Set Implicit Arguments.

Definition released_memory (m : memory) a := fun b=>if Nat.eq_dec b a then None else m b.
Definition released_world w a saved := World(released_memory(wmem w)a)(without(wperm w)a)saved.
Inductive concrete_leave : world ->nat ->nat ->cenv ->world ->Prop :=
  | Concrete_leave w a T saved old : wperm w a ->a<>0 ->wmem w a=Some(T,old) ->
      concrete_leave w a T saved(released_world w a saved).
Lemma released_frame F w a saved : assertion_local F ->
  holds_in F(World(wmem w)(without(wperm w)a)(wenv w)) ->holds_in F(released_world w a saved).
Proof.
  intros Local[p[Sub Meaning]]; exists p; split; [exact Sub|].
  eapply Local; [|exact Meaning]. intros b Own; cbn; unfold released_memory; destruct(Nat.eq_dec b a); [|reflexivity].
  subst b; exfalso; exact(proj2(Sub a Own)eq_refl).
Qed.
Lemma release_symbolic_sound pred rho s w a saved gs :
  predicates_local pred ->symbolic_models pred rho(freeze s)(World(wmem w)(without(wperm w)a)(wenv w)) ->
  env_matches rho gs saved ->symbolic_models pred rho(freeze(with_gamma s gs))(released_world w a saved).
Proof.
  intros Local[Heap[Opt[Env Path]]]Restored; split.
  - apply released_frame; [apply heap_local,Local|exact Heap].
  - split.
    + apply Forall_forall; intros r Member; apply Forall_forall with(x:=r)in Opt; [|exact Member].
      apply released_frame; [apply resource_local,Local|exact Opt].
    + split; assumption.
Qed.
Lemma leave_keeps_finiteness w a saved : finite_world w ->finite_world(released_world w a saved).
Proof.
  intros[b Fin]; exists b; intros z Big; destruct(Fin z Big)as[Mem Own]; split.
  - cbn; unfold released_memory; destruct(Nat.eq_dec z a); auto.
  - intros[O _]; exact(Own O).
Qed.

Record leave_event := LeaveEvent { leave_location : nat; leave_address : term; leave_type : nat;
  leave_bindings : list(nat*term) }.
Definition leave_updater := nat ->state ->leave_event ->state ->list nl_atom.
Definition update_leave (upd : leave_updater) code before event after := with_eta after(upd code before event after).
Definition leave_updater_sound pred nl (upd : leave_updater) := forall code before event after rho w saved w',
  models pred nl rho before w ->concrete_leave w(denote rho(leave_address event))(leave_type event)saved w' ->
  env_matches rho(leave_bindings event)saved ->symbolic_models pred rho(freeze after)w' ->
  Forall(fun atom=>nl_holds nl rho atom w')(upd code before event after).
Definition leave_updater_scoped (upd : leave_updater) := forall code before event after n,
  bounded_state n before ->bounded_state n after ->below n(term_vars(leave_address event)) ->
  below n(flat_map(fun xt=>term_vars(snd xt))(leave_bindings event)) ->
  below n(flat_map(fun atom=>terms_vars(nl_args atom))(upd code before event after)).

(* One slot of lexical cleanup. Recursive block integration must capture
   the declared addresses and the outer bindings, then unwind those slots.
   Ordinary/optimistic aliases are removed by the already proved consume;
   no disjointness between the two heaps is silently assumed. *)
Definition leave_one_cps pred check upd code s event log (Q : continuation) :=
  consume_storage pred check s(Cell(leave_address event)(leave_type event)None)log
    (fun residual ll=>Q(update_leave upd code s event(with_gamma residual(leave_bindings event)))ll).
Lemma leave_one_keeps_log pred check upd code s event log Q : preserves_log Q ->forall v,In v log ->
  In v(snd(leave_one_cps pred check upd code s event log Q)).
Proof. intros Keep; apply consume_storage_cps_keeps_log; intros out ll v Member; apply Keep,Member. Qed.

Lemma consume_storage_bounded_guard pred check s d log Q n : bounded_state n s ->
  consume_storage pred check s d log Q=consume_storage pred check s d log(bounded_continuation n Q).
Proof.
  intro Bound; unfold consume_storage; cbn[addcheck].
  destruct(consume_storage_step pred check(consolidate(State(freeze s)(HVC 0(freeze s)(cell_goal pred d)::vcs s)))d
    (HVC 0(freeze s)(cell_goal pred d)::log))as[[residual ll]|]eqn:Step; [|reflexivity].
  assert(bounded_state n residual)as Br.
  { eapply consume_storage_step_bounded; [|exact Step]. apply consolidate_bounded; exact Bound. }
  unfold bounded_continuation; apply state_boundb_spec in Br; rewrite Br; reflexivity.
Qed.
Lemma update_leave_bounded upd code before event after n : leave_updater_scoped upd ->
  bounded_state n before ->bounded_state n after ->below n(term_vars(leave_address event)) ->
  below n(flat_map(fun xt=>term_vars(snd xt))(leave_bindings event)) ->
  bounded_state n(update_leave upd code before event after).
Proof.
  intros Scoped Before After Address Bindings; pose proof(Scoped code before event after n Before After Address Bindings)as NL.
  destruct after as[[b ns hs os gs ps]vs]; unfold bounded_state,snapshot_vars,update_leave,with_eta in *; cbn in *.
  intros z Member; repeat rewrite in_app_iff in Member.
  unfold below in After,NL; repeat setoid_rewrite in_app_iff in After; firstorder.
Qed.
Theorem leave_one_cps_sound pred nl rho check upd code s w event saved n log Q final :
  symcheck_sound check ->predicates_local pred ->leave_updater_sound pred nl upd ->leave_updater_scoped upd ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
  below n(term_vars(leave_address event)) ->below n(flat_map(fun xt=>term_vars(snd xt))(leave_bindings event)) ->
  env_matches rho(leave_bindings event)saved ->preserves_log Q ->
  leave_one_cps pred check upd code s event log Q=(true,final) ->log_valid pred nl final ->
  exists after out ll,concrete_leave w(denote rho(leave_address event))(leave_type event)saved after /\
    models pred nl rho out after /\heap_wf(freeze out) /\bounded_state n out /\
    Q out ll=(true,final) /\log_valid pred nl ll.
Proof.
  intros Sound Local Update Scoped Model Wf Bound Ba Bg Env Keep Run Valid.
  unfold leave_one_cps in Run.
  rewrite(@consume_storage_bounded_guard pred check s(Cell(leave_address event)(leave_type event)None)log _ n Bound)in Run.
  destruct(@consume_storage_sound_wf pred nl rho check s w(Cell(leave_address event)(leave_type event)None)log _ final
    Sound Model Wf ltac:(apply bounded_continuation_keeps; intros out ll v Member; apply Keep,Member)Run Valid)
    as[Goal[residual[ll[Frame[Wr[End Vl]]]]]].
  unfold bounded_continuation in End; destruct(state_boundb n residual)eqn:Br; [|discriminate].
  apply state_boundb_spec in Br.
  destruct(@storage_holds_cell pred rho w _ Goal)as[Own[N[old Value]]].
  set(after:=released_world w(denote rho(leave_address event))saved).
  assert(concrete_leave w(denote rho(leave_address event))(leave_type event)saved after)as Actual by(econstructor; eauto).
  assert(symbolic_models pred rho(freeze(with_gamma residual(leave_bindings event)))after)as Clean.
  { eapply release_symbolic_sound; [exact Local|exact Frame|exact Env]. }
  exists after,(update_leave upd code s event(with_gamma residual(leave_bindings event))),ll.
  split; [exact Actual|]. split.
  - apply reattach_updated_nl; [exact Clean|]. eapply Update; eauto.
  - split; [exact Wr|]. split.
    + apply update_leave_bounded; [exact Scoped|exact Bound|apply with_gamma_bounded; assumption|exact Ba|exact Bg].
    + split; assumption.
Qed.
Definition empty_leave_updater : leave_updater := fun _ _ _ _=>[].
Lemma empty_leave_updater_sound pred nl : leave_updater_sound pred nl empty_leave_updater.
Proof. intros code before event after rho w saved w' Model Actual Env Symbolic; constructor. Qed.
Lemma empty_leave_updater_scoped : leave_updater_scoped empty_leave_updater.
Proof. intros code before event after n Before After Address Bindings z Member; contradiction. Qed.

(* Stack addresses introduced by declarations are atomic symbols. This
   decidable syntactic match is sound even when two OTHER symbols alias;
   no inequality is inferred merely from different symbol names. *)
Definition stack_address_eq a b := match a,b with
  | Lit i,Lit j | Sym i,Sym j=>Nat.eqb i j | _,_=>false end.
Lemma stack_address_eq_sound rho a b : stack_address_eq a b=true ->denote rho a=denote rho b.
Proof. destruct a,b; cbn; try discriminate; intro Eq; apply Nat.eqb_eq in Eq; subst; reflexivity. Qed.
Definition slot_matches a T r := match r with
  | Storage c=>Nat.eqb T(ctype c) && stack_address_eq a(address c) | _=>false end.
Lemma slot_matches_sound pred rho a T r m p : slot_matches a T r=true ->resource_meaning pred rho r m p ->
  resource_meaning pred rho(Storage(Cell a T None))m p.
Proof.
  destruct r as[[b U[v|]]|id args]; cbn; try discriminate;
    intros Match Meaning; apply andb_true_iff in Match as[Types Addr]; apply Nat.eqb_eq in Types; subst U;
    rewrite(stack_address_eq_sound rho a b Addr); try exact Meaning.
  eapply initialized_implies_permission; exact Meaning.
Qed.
Definition extract_scope_slot check s a T :=
  match ResourceFilter.select_resource(slot_matches a T)(h(freeze s))with
  | Some(_,rest)=>Some(with_heaps s rest
      (fst(rem_access true check(pi(freeze s))(Cell a T None)(hopt(freeze s)))))
  | None=>None end.
Lemma selected_rest_subset matches hs hit rest : ResourceFilter.select_resource matches hs=Some(hit,rest) ->
  forall r,In r rest ->In r hs.
Proof.
  revert rest; induction hs as[|r hs IH]; intros rest Eq; [discriminate|].
  cbn in Eq; destruct(matches r).
  - inversion Eq; subst; intros c Member; right; exact Member.
  - destruct(ResourceFilter.select_resource matches hs)as[[r' tail]|]eqn:Tail; [|discriminate].
    inversion Eq; subst; intros c[<-|Member]; [left; reflexivity|right; eapply IH; eauto].
Qed.
Theorem extract_scope_slot_sound pred nl rho check s w a T out n :
  symcheck_sound check ->models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
  extract_scope_slot check s a T=Some out ->
  cell_goal pred(Cell a T None)rho w /\symbolic_models pred rho(freeze out)(transfer_cell w rho(Cell a T None)) /\
  heap_wf(freeze out) /\bounded_state n out.
Proof.
  intros Sound[[p[Sub Heap]][Opt[Env[Path NL]]]][Only Precise]Bound Step.
  unfold extract_scope_slot in Step; destruct(ResourceFilter.select_resource(slot_matches a T)(h(freeze s)))as[[hit rest]|]eqn:Found;
    [|discriminate]; inversion Step; subst out.
  destruct(@ResourceFilter.select_resource_frame pred rho(slot_matches a T)(h(freeze s))hit rest(wmem w)p Heap Found)
    as[pc[pr[Hit[Rest[D J]]]]].
  pose proof(@slot_matches_sound pred rho a T hit(wmem w)pc(@ResourceFilter.select_resource_matches(slot_matches a T)(h(freeze s))hit rest Found)Hit)as Stored.
  assert(subperm pc(wperm w))as Sc by(intros b Own; apply Sub,J; left; exact Own).
  assert(subperm pr(without(wperm w)(denote rho a)))as Sr.
  { intros b Own; split; [apply Sub,J; right; exact Own|]. intro Eq; subst b; apply(D(denote rho a)); [|exact Own].
    destruct Stored as[_[_ Foot]]; apply Foot; reflexivity. }
  split; [exists pc; auto|]. split.
  - split; [exists pr; auto|]. split; [eapply rem_access_optimistic_sound; eauto|]. split; assumption.
  - split.
    + split.
      * apply Forall_forall; intros r Member; apply Forall_forall with(x:=r)in Only; [exact Only|].
        exact(proj1(@rem_access_retained true check(pi(freeze s))(Cell a T None)(hopt(freeze s))r Member)).
      * intro Mode; cbn; rewrite(Precise Mode); reflexivity.
    + apply with_heaps_bounded; [exact Bound| |apply rem_access_bounded,bound_hopt,Bound].
      intros z Member; apply in_flat_map in Member as[r[Member Z]]. apply(bound_h Bound),in_flat_map.
      exists r; split; [eapply selected_rest_subset; eauto|exact Z].
Qed.

(* Prefer exact removal from the ordinary separating heap. Its remaining
   resources are already disjoint from the slot; no solver query is needed
   to retain them. If it is absent, use the checked consume obligation. *)
Definition scope_leave_cps pred check upd code s event log Q :=
  match extract_scope_slot check s(leave_address event)(leave_type event)with
  | Some residual=>Q(update_leave upd code s event(with_gamma residual(leave_bindings event)))log
  | None=>leave_one_cps pred check upd code s event log Q end.
Lemma scope_leave_keeps_log pred check upd code s event log Q : preserves_log Q ->forall v,In v log ->
  In v(snd(scope_leave_cps pred check upd code s event log Q)).
Proof.
  intros Keep; unfold scope_leave_cps; destruct(extract_scope_slot check s(leave_address event)(leave_type event));
    [apply Keep|apply leave_one_keeps_log,Keep].
Qed.
Theorem scope_leave_cps_sound pred nl rho check upd code s w event saved n log Q final :
  symcheck_sound check ->predicates_local pred ->leave_updater_sound pred nl upd ->leave_updater_scoped upd ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
  below n(term_vars(leave_address event)) ->below n(flat_map(fun xt=>term_vars(snd xt))(leave_bindings event)) ->
  env_matches rho(leave_bindings event)saved ->preserves_log Q ->
  scope_leave_cps pred check upd code s event log Q=(true,final) ->log_valid pred nl final ->
  exists after out ll,concrete_leave w(denote rho(leave_address event))(leave_type event)saved after /\
    models pred nl rho out after /\heap_wf(freeze out) /\bounded_state n out /\
    Q out ll=(true,final) /\log_valid pred nl ll.
Proof.
  intros Sound Local Update Scoped Model Wf Bound Ba Bg Env Keep Run Valid.
  unfold scope_leave_cps in Run; destruct(extract_scope_slot check s(leave_address event)(leave_type event))as[residual|]eqn:Found.
  - destruct(@extract_scope_slot_sound pred nl rho check s w(leave_address event)(leave_type event)residual n
      Sound Model Wf Bound Found)as[Goal[Frame[Wr Br]]].
    destruct(@storage_holds_cell pred rho w _ Goal)as[Own[N[old Value]]].
    set(after:=released_world w(denote rho(leave_address event))saved).
    assert(concrete_leave w(denote rho(leave_address event))(leave_type event)saved after)as Actual by(econstructor; eauto).
    assert(symbolic_models pred rho(freeze(with_gamma residual(leave_bindings event)))after)as Clean.
    { eapply release_symbolic_sound; [exact Local|exact Frame|exact Env]. }
    exists after,(update_leave upd code s event(with_gamma residual(leave_bindings event))),log; split; [exact Actual|]. split.
    + apply reattach_updated_nl; [exact Clean|]. eapply Update; eauto.
    + split; [exact Wr|]. split.
      * apply update_leave_bounded; [exact Scoped|exact Bound|apply with_gamma_bounded; assumption|exact Ba|exact Bg].
      * split; [exact Run|]. eapply valid_sublog; [|exact Valid]. intros v Member.
        pose proof(Keep(update_leave upd code s event(with_gamma residual(leave_bindings event)))log v Member)as Kept.
        rewrite Run in Kept; exact Kept.
  - eapply leave_one_cps_sound; eauto.
Qed.
