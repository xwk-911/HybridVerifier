From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume MemoryFrame
  DeclarationCPS ScopeExitCPS FreshCall.
Import ListNotations.
Set Implicit Arguments.

(* Each declaration saves the bindings that existed immediately before it.
   Tokens are pushed at declaration time and unwound in reverse order. *)
Record concrete_scope_token := ScopeToken { slot_address : nat; slot_type : nat; slot_saved_env : cenv }.
Definition capture_scope loc s T n := LeaveEvent loc(Sym n)T(gamma(freeze s)).
Definition token_vars event := term_vars(leave_address event) ++
  flat_map(fun xt=>term_vars(snd xt))(leave_bindings event).
Definition scope_token_matches rho event token :=
  denote rho(leave_address event)=slot_address token /\leave_type event=slot_type token /\
  env_matches rho(leave_bindings event)(slot_saved_env token).
Definition scope_stack_matches rho events tokens := Forall2(scope_token_matches rho)events tokens.
Definition scope_stack_bounded n events := below n(flat_map token_vars events).
Lemma capture_scope_matches pred nl rho s w loc T n a :
  models pred nl rho s w ->bounded_state n s ->
  scope_token_matches(assign_symbol rho n a)(capture_scope loc s T n)(ScopeToken a T(wenv w)).
Proof.
  intros Model Bound; split; [apply fresh_return_value|]. split; [reflexivity|].
  pose proof(@fresh_preserves_full_snapshot pred nl rho(freeze s)w n a(below_no_self Bound)Model)as Fresh.
  exact(proj1(proj2(proj2 Fresh))).
Qed.
Lemma capture_scope_bounded s loc T n : bounded_state n s ->below(S n)(token_vars(capture_scope loc s T n)).
Proof.
  intros Bound z[<-|Member]; [lia|]. assert(z<n)by(apply(bound_gamma Bound); exact Member); lia.
Qed.
Lemma token_matches_rebase rho rho' event token : agree_on(token_vars event)rho rho' ->
  scope_token_matches rho event token ->scope_token_matches rho' event token.
Proof.
  intros Agree[Address[Ty Env]]; split.
  - rewrite <-(@term_agree rho rho'(leave_address event)); [exact Address|].
    intros z Member; apply Agree,in_or_app; left; exact Member.
  - split; [exact Ty|]. apply Forall_forall; intros[x t]Member.
    apply Forall_forall with(x:=(x,t))in Env; [|exact Member]. cbn in Env|-*.
    rewrite <-(@term_agree rho rho' t); [exact Env|].
    intros z Z; apply Agree,in_or_app; right; apply in_flat_map; exists(x,t); auto.
Qed.
Theorem captured_stack_rebases n rho rho' events tokens : scope_stack_bounded n events ->agrees_below n rho rho' ->
  scope_stack_matches rho events tokens ->scope_stack_matches rho' events tokens.
Proof.
  intros Bound Agree Matches; induction Matches; [constructor|]. constructor.
  - eapply token_matches_rebase; [|exact H]. intros z Member; symmetry; apply Agree,Bound; cbn; apply in_or_app; auto.
  - apply IHMatches; intros z Member; apply Bound; cbn; apply in_or_app; auto.
Qed.

Fixpoint leave_stack_cps pred check upd code s events log Q := match events with
  | []=>Q s log
  | event::rest=>scope_leave_cps pred check upd code s event log
      (fun out ll=>leave_stack_cps pred check upd code out rest ll Q) end.
Lemma leave_stack_keeps_log events : forall pred check upd code s log Q,
  preserves_log Q ->forall v,In v log ->In v(snd(leave_stack_cps pred check upd code s events log Q)).
Proof.
  induction events as[|event rest IH]; intros pred check upd code s log Q Keep; [apply Keep|].
  apply scope_leave_keeps_log; intros out ll v Member; apply IH; assumption.
Qed.
Inductive concrete_leave_stack : world ->list concrete_scope_token ->world ->Prop :=
  | Leave_stack_nil w : concrete_leave_stack w[]w
  | Leave_stack_cons w middle after token rest :
      concrete_leave w(slot_address token)(slot_type token)(slot_saved_env token)middle ->
      concrete_leave_stack middle rest after ->concrete_leave_stack w(token::rest)after.
Lemma concrete_leave_deterministic w a T saved w1 w2 : concrete_leave w a T saved w1 ->
  concrete_leave w a T saved w2 ->w1=w2.
Proof. intros A B; inversion A; inversion B; reflexivity. Qed.
Lemma concrete_stack_deterministic w tokens w1 w2 : concrete_leave_stack w tokens w1 ->
  concrete_leave_stack w tokens w2 ->w1=w2.
Proof.
  intro Run; revert w2; induction Run; intros w2 Other; inversion Other; subst; [reflexivity|].
  assert(middle=middle0)by(eapply concrete_leave_deterministic; eauto); subst middle0; eauto.
Qed.
Theorem leave_stack_cps_sound events : forall pred nl rho check upd code s w tokens n log Q final,
  symcheck_sound check ->predicates_local pred ->leave_updater_sound pred nl upd ->leave_updater_scoped upd ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
  scope_stack_bounded n events ->scope_stack_matches rho events tokens ->preserves_log Q ->
  leave_stack_cps pred check upd code s events log Q=(true,final) ->log_valid pred nl final ->
  exists after out ll,concrete_leave_stack w tokens after /\models pred nl rho out after /\
    heap_wf(freeze out) /\bounded_state n out /\Q out ll=(true,final) /\log_valid pred nl ll.
Proof.
  induction events as[|event rest IH]; intros pred nl rho check upd code s w tokens n log Q final
    Sound Local Update Scoped Model Wf Bound StackBound Matches Keep Run Valid.
  - cbn in Run; inversion Matches; subst tokens. exists w,s,log; split; [constructor|]. split; [exact Model|]. split; [exact Wf|]. split; [exact Bound|]. split; [exact Run|].
    eapply valid_sublog; [|exact Valid]. intros v Member; pose proof(Keep s log v Member)as Kept; rewrite Run in Kept; exact Kept.
  - inversion Matches as[|event' token rest' tail Match RestMatch]; subst.
    destruct Match as[Address[Ty Env]].
    apply below_app in StackBound as[HeadBound RestBound]; apply below_app in HeadBound as[Ba Bg].
    destruct(@scope_leave_cps_sound pred nl rho check upd code s w event(slot_saved_env token)n log
      (fun out ll=>leave_stack_cps pred check upd code out rest ll Q)final
      Sound Local Update Scoped Model Wf Bound Ba Bg Env
      ltac:(intros st ll v Member; apply leave_stack_keeps_log; assumption)Run Valid)
      as[middle[st[ll[Actual[Model1[Wf1[Bound1[Next Vl]]]]]]]].
    destruct(IH pred nl rho check upd code st middle tail n ll Q final Sound Local Update Scoped Model1 Wf1 Bound1
      RestBound RestMatch Keep Next Valid)as[after[out[ll'[RestActual[Model2[Wf2[Bound2[End Vl']]]]]]]].
    exists after,out,ll'; split; [|auto]. econstructor; [rewrite <-Address,<-Ty; exact Actual|exact RestActual].
Qed.

(* A successful checked unwind supplies every concrete intermediate step.
   Determinism rules out a second, faulting cleanup outcome. *)
Theorem all_stack_exits_are_modeled events pred nl rho check upd code s w tokens n log Q final :
  symcheck_sound check ->predicates_local pred ->leave_updater_sound pred nl upd ->leave_updater_scoped upd ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
  scope_stack_bounded n events ->scope_stack_matches rho events tokens ->preserves_log Q ->
  leave_stack_cps pred check upd code s events log Q=(true,final) ->log_valid pred nl final ->
  (exists after,concrete_leave_stack w tokens after) /\
  forall after,concrete_leave_stack w tokens after ->exists out ll,models pred nl rho out after /\
    heap_wf(freeze out) /\bounded_state n out /\Q out ll=(true,final) /\log_valid pred nl ll.
Proof.
  intros Sound Local Update Scoped Model Wf Bound StackBound Matches Keep Run Valid.
  destruct(@leave_stack_cps_sound events pred nl rho check upd code s w tokens n log Q final
    Sound Local Update Scoped Model Wf Bound StackBound Matches Keep Run Valid)as[after[out[ll[Actual Rest]]]].
  split; [eauto|]. intros after' Other; assert(after'=after)by(eapply concrete_stack_deterministic; eauto); subst; eauto.
Qed.
Lemma stack_exit_keeps_finiteness w tokens after : concrete_leave_stack w tokens after ->finite_world w ->finite_world after.
Proof. intro Run; induction Run; intro Fin; [exact Fin|]. apply IHRun; inversion H; subst; apply leave_keeps_finiteness,Fin. Qed.
Theorem stack_exit_preserves_outside_memory w tokens after a : concrete_leave_stack w tokens after ->
  ~In a(map slot_address tokens) ->wmem after a=wmem w a /\(wperm after a <->wperm w a).
Proof.
  intro Run; induction Run; intro Away; [tauto|].
  destruct(IHRun ltac:(intro Member; apply Away; right; exact Member))as[Mem Perm].
  rewrite Mem,Perm; inversion H; subst; cbn; unfold released_memory.
  destruct(Nat.eq_dec a(slot_address token))as[Eq|Ne].
  - exfalso; apply Away; left; symmetry; exact Eq.
  - split; [reflexivity|unfold without; tauto].
Qed.

(* Flattening two nested unwinds preserves the actual CPS continuation and
   global VC log, not merely their final heaps. *)
Lemma scope_leave_pointwise pred check upd code s event log (Q Q' : continuation) :
  (forall out ll,Q out ll=Q' out ll) ->
  scope_leave_cps pred check upd code s event log Q=scope_leave_cps pred check upd code s event log Q'.
Proof.
  intro Eq; unfold scope_leave_cps; destruct(extract_scope_slot check s(leave_address event)(leave_type event)); [apply Eq|].
  unfold leave_one_cps,ConsumeStorageCPS.consume_storage; cbn[addcheck].
  destruct(StorageConsume.consume_storage_step pred check
    (Consolidate.consolidate(State(freeze s)(HVC 0(freeze s)(StorageConsume.cell_goal pred(Cell(leave_address event)(leave_type event)None))::vcs s)))
    (Cell(leave_address event)(leave_type event)None)
    (HVC 0(freeze s)(StorageConsume.cell_goal pred(Cell(leave_address event)(leave_type event)None))::log))
    as[[residual ll]|]; [apply Eq|reflexivity].
Qed.
Theorem leave_stack_append first : forall rest pred check upd code s log Q,
  leave_stack_cps pred check upd code s(first++rest)log Q=
  leave_stack_cps pred check upd code s first log(fun out ll=>leave_stack_cps pred check upd code out rest ll Q).
Proof.
  induction first as[|event first IH]; intros rest pred check upd code s log Q; [reflexivity|].
  cbn[app leave_stack_cps]; apply scope_leave_pointwise; intros out ll; apply IH.
Qed.
Lemma concrete_stack_append w first middle rest after : concrete_leave_stack w first middle ->
  concrete_leave_stack middle rest after ->concrete_leave_stack w(first++rest)after.
Proof. intros First; induction First; intro Rest; [exact Rest|cbn; econstructor; eauto]. Qed.
Theorem concrete_stack_split first : forall rest w after,
  concrete_leave_stack w(first++rest)after <->exists middle,concrete_leave_stack w first middle /\concrete_leave_stack middle rest after.
Proof.
  induction first as[|token first IH]; intros rest w after; split.
  - intro Run; exists w; split; [constructor|exact Run].
  - intros[middle[First Rest]]; inversion First; subst; exact Rest.
  - intro Run; inversion Run; subst.
    destruct(proj1(IH rest middle after)H4)as[mid[First Rest]].
    exists mid; split; [econstructor; eauto|exact Rest].
  - intros[middle[First Rest]]; eapply concrete_stack_append; eauto.
Qed.
Fixpoint unwound_environment env tokens := match tokens with
  | []=>env | token::rest=>unwound_environment(slot_saved_env token)rest end.
Theorem stack_final_environment w tokens after : concrete_leave_stack w tokens after ->
  wenv after=unwound_environment(wenv w)tokens.
Proof. intro Run; induction Run; [reflexivity|]. rewrite IHRun; inversion H; subst; reflexivity. Qed.
