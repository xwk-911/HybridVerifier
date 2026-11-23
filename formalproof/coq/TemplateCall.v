From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds
  MemoryFrame WriteCPS WriteBounds CallBoundary ReturnCall FreshCall ConsumeBounds CallBounds
  Instantiation ContractInstantiation.
Import ListNotations.
Set Implicit Arguments.
Definition function_semantics := nat -> list nat -> world -> nat -> world -> Prop.
Definition interpreted_call (impl : function_semantics) rho event w middle :=
  impl (call_function event) (terms_denote rho (call_arguments event)) w (denote rho (call_result event)) middle.
Definition declared_contract pred (impl : function_semantics) fn pre post :=
  forall rho values w pc, subperm pc (wperm w) -> formula_meaning pred rho values pre (wmem w) pc ->
    (exists v middle, impl fn values w v middle) /\
    (forall v middle, impl fn values w v middle -> exists pp,
      call_frame_effect w pc middle /\ formula_meaning pred rho (v::values) post (wmem middle) pp /\
      subperm pp (wperm middle) /\ disjoint pp (subtract_perm (wperm w) pc)).
Definition template_return_cps pred check upd code before event (next : nat) returned log Q :=
  write_cps pred check empty_write_updater code returned returned (return_write event) log
    (fun written ll => Q next (update_call upd code before event written) ll).
Lemma template_return_keeps_log pred check upd code before event next returned log Q :
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd (template_return_cps pred check upd code before event next returned log Q)).
Proof. intros Keep; apply write_cps_keeps_log; intros st lt v H; apply Keep; exact H. Qed.
Theorem template_return_sound pred nl rho check upd code before event next returned w middle impl log Q final :
  symcheck_sound check -> predicates_local pred -> call_updater_sound pred nl (interpreted_call impl) upd ->
  call_updater_scoped upd -> models pred nl rho before w -> models pred nl rho returned middle ->
  interpreted_call impl rho event w middle -> heap_wf (freeze returned) ->
  bounded_state next before -> bounded_state next returned -> below next (terms_vars (call_arguments event)) ->
  below next (term_vars (call_destination event)) -> below next (term_vars (call_result event)) ->
  (forall next, preserves_log (Q next)) ->
  template_return_cps pred check upd code before event next returned log Q = (true,final) -> log_valid pred nl final ->
  exists out w' local_log,
    concrete_write middle (denote rho (call_destination event)) (call_destination_type event) (denote rho (call_result event)) w' /\
    models pred nl rho out w' /\ heap_wf (freeze out) /\ bounded_state next out /\
    Q next out local_log = (true,final) /\ log_valid pred nl local_log.
Proof.
  intros Sound Local Update Scope Before Returned Step Wf Bb Br Bargs Bd Bv Keep Run Valid.
  set (K := fun written ll => Q next (update_call upd code before event written) ll).
  assert (preserves_log K) as KeepK by (intros st lt v H; apply Keep; exact H).
  destruct (@write_cps_sound_bounded pred nl rho check empty_write_updater code returned returned middle (return_write event)
    next log K final Sound Local (@empty_write_updater_sound pred nl) empty_write_updater_scoped Returned Returned Wf
    Br Br Bd Bv KeepK Run Valid) as [written [w' [ll [Write [M [W [B [Cell [End Vl]]]]]]]]].
  assert (symbolic_models pred rho (freeze written) w') as Symbolic.
  { destruct M as [H [O [G [P N]]]]; unfold symbolic_models; tauto. }
  assert (models pred nl rho (update_call upd code before event written) w') as Updated.
  { apply reattach_updated_nl; [exact Symbolic|]. eapply Update; eauto. }
  exists (update_call upd code before event written),w',ll.
  split; [exact Write|]. split; [exact Updated|]. split; [exact W|]. split.
  - apply update_call_bounded; assumption.
  - tauto.
Qed.
Definition template_call_cps pred cert check upd code before s loc fn args destination T n pre plan post log Q :=
  consume_instantiated pred cert check s pre args plan log
    (fun residual ll => produce_call_template check residual post (Sym n::args) (S n) ll
      (fun next returned lp => template_return_cps pred check upd code before
        (fresh_call_event loc fn args destination T n) next returned lp Q)).
Theorem template_call_keeps_log pred cert check upd code before s loc fn args destination T n pre plan post log Q :
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd (template_call_cps pred cert check upd code before s loc fn args destination T n pre plan post log Q)).
Proof.
  intros Keep; apply consume_instantiated_keeps_log.
  intros residual ll; apply produce_instantiated_keeps_log.
  intros next returned lp; apply template_return_keeps_log; exact Keep.
Qed.

Theorem template_call_sound pred nl rho cert check upd code before s loc fn args destination T n
    pre plan post impl w v middle log Q final :
  symcheck_sound check -> policy_sound pred cert -> predicates_local pred -> declared_contract pred impl fn pre post ->
  call_updater_sound pred nl (interpreted_call impl) upd -> call_updater_scoped upd ->
  models pred nl rho before w -> models pred nl rho s w -> heap_wf (freeze s) -> bounded_state n before -> bounded_state n s ->
  below n (terms_vars args) -> below n (term_vars destination) -> below n (qformula_vars pre) ->
  below n (qformula_vars post) -> below n (plan_vars plan) -> (forall next, preserves_log (Q next)) ->
  template_call_cps pred cert check upd code before s loc fn args destination T n pre plan post log Q = (true,final) ->
  log_valid pred nl final -> impl fn (terms_denote rho args) w v middle ->
  exists rho' next out w' local_log after_log,
    agrees_below n rho rho' /\ n < next /\ concrete_write middle (denote rho destination) T v w' /\
    models pred nl rho' out w' /\ heap_wf (freeze out) /\ bounded_state next out /\
    Q next out local_log = (true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Policy Local Contract Update Scope Before Model Wf Bb Bs Bargs Bd Bpre Bpost Bplan Keep Run Valid Step.
  set (rho1 := assign_symbol rho n v).
  assert (agrees_below n rho rho1) as A1 by apply fresh_return_agrees.
  assert (models pred nl rho1 s w) as Model1.
  { apply fresh_preserves_full_snapshot; [apply below_no_self; exact Bs|exact Model]. }
  set (Tail := fun residual ll => produce_call_template check residual post (Sym n::args) (S n) ll
    (fun next returned lp => template_return_cps pred check upd code before (fresh_call_event loc fn args destination T n) next returned lp Q)).
  assert (preserves_log Tail) as KeepTail.
  { intros residual ll; apply produce_instantiated_keeps_log; intros next returned lp; apply template_return_keeps_log; exact Keep. }
  destruct (@consume_instantiated_sound_bounded pred nl rho1 cert check s w pre args plan log Tail final n
    Sound Policy Model1 Wf Bs Bargs Bpre Bplan KeepTail Run Valid)
    as [pc [residual [pre_log [pre_final [Sub [Pre [Frame [Wr [Br [PostRun [Vl Vf]]]]]]]]]]].
  assert (terms_denote rho1 args = terms_denote rho args) as Args1.
  { symmetry; apply terms_agree; exact (bounded_agreement Bargs A1). }
  assert (formula_meaning pred rho (terms_denote rho args) pre (wmem w) pc) as Pre0.
  { rewrite Args1 in Pre; apply (@formula_meaning_agree pre pred rho rho1 (terms_denote rho args) (wmem w) pc
      (bounded_agreement Bpre A1)); exact Pre. }
  destruct (proj2 (Contract rho (terms_denote rho args) w pc Sub Pre0) v middle Step)
    as [pp [Effect [Post [Subp Disjoint]]]].
  assert (formula_meaning pred rho1 (terms_denote rho1 (Sym n::args)) post (wmem middle) pp) as Post1.
  { change (formula_meaning pred rho1 (denote rho1 (Sym n)::terms_denote rho1 args) post (wmem middle) pp); rewrite Args1.
    unfold rho1; rewrite fresh_return_value.
    apply (@formula_meaning_agree post pred rho (assign_symbol rho n v) (v::terms_denote rho args) (wmem middle) pp
      (bounded_agreement Bpost A1)); exact Post. }
  assert (below (S n) (terms_vars (Sym n::args))) as Bactual.
  { cbn; intros x [<-|H]; [lia|specialize (Bargs x H); lia]. }
  destruct (@produce_call_template_sound pred nl rho1 check residual w pc middle post (Sym n::args) (S n) pp pre_log
    (fun next returned lp => template_return_cps pred check upd code before (fresh_call_event loc fn args destination T n) next returned lp Q)
    pre_final Sound Local Effect Frame Wr
    ltac:(apply empty_eta_bounded; apply (@below_mono n (S n)); [lia|exact Br]) Bactual
    (@below_mono n (S n) _ (Nat.le_succ_diag_r n) Bpost) Post1 Subp Disjoint
    ltac:(intros next returned lp; apply template_return_keeps_log; exact Keep) PostRun Vf)
    as [rho2 [next [returned [post_log [post_final [A2 [Le [Bret [Mret [Wret [WriteRun [Vpost Vpostfinal]]]]]]]]]]]].
  assert (agrees_below n rho rho2) as Agree.
  { intros x H; rewrite A2; [apply A1; exact H|lia]. }
  assert (denote rho2 (Sym n) = v) as Result.
  { cbn; rewrite A2; [apply fresh_return_value|lia]. }
  assert (terms_denote rho2 args = terms_denote rho args) as Args2.
  { symmetry; apply terms_agree; exact (bounded_agreement Bargs Agree). }
  assert (models pred nl rho2 before w) as Before2.
  { apply (@snapshot_agree pred nl rho rho2 (freeze before) w (bounded_agreement Bb Agree)); exact Before. }
  assert (interpreted_call impl rho2 (fresh_call_event loc fn args destination T n) w middle) as Step2.
  { unfold interpreted_call; cbn [fresh_call_event call_function call_arguments call_result]; rewrite Args2,Result; exact Step. }
  destruct (@template_return_sound pred nl rho2 check upd code before (fresh_call_event loc fn args destination T n)
    next returned w middle impl post_log Q post_final Sound Local Update Scope Before2 Mret Step2 Wret
    (@below_mono n next _ ltac:(lia) Bb) Bret (@below_mono n next _ ltac:(lia) Bargs)
    (@below_mono n next _ ltac:(lia) Bd) ltac:(intros x H; cbn in H; destruct H as [<-|[]]; lia)
    Keep WriteRun Vpostfinal) as [out [w' [write_log [Write [Mout [Wout [Bout [End Vwrite]]]]]]]].
  cbn [fresh_call_event call_destination call_destination_type call_result] in Write.
  rewrite Result,(@term_below_agree n rho rho2 destination Bd Agree) in Write.
  exists rho2,next,out,w',write_log,post_final; split; [exact Agree|]. split; [lia|tauto].
Qed.

Theorem template_call_has_result pred nl rho cert check upd code before s loc fn args destination T n
    pre plan post impl w log Q final :
  symcheck_sound check -> policy_sound pred cert -> declared_contract pred impl fn pre post ->
  models pred nl rho s w -> heap_wf (freeze s) -> (forall next, preserves_log (Q next)) ->
  template_call_cps pred cert check upd code before s loc fn args destination T n pre plan post log Q = (true,final) ->
  log_valid pred nl final -> exists v middle, impl fn (terms_denote rho args) w v middle.
Proof.
  intros Sound Policy Contract Model Wf Keep Run Valid.
  set (Tail := fun residual ll => produce_call_template check residual post (Sym n::args) (S n) ll
    (fun next returned lp => template_return_cps pred check upd code before (fresh_call_event loc fn args destination T n) next returned lp Q)).
  assert (preserves_log Tail) as KeepTail.
  { intros residual ll; apply produce_instantiated_keeps_log; intros next returned lp; apply template_return_keeps_log; exact Keep. }
  destruct (@consume_instantiated_sound pred nl rho cert check s w pre args plan log Tail final
    Sound Policy Model Wf KeepTail Run Valid) as [pc [out [ll [lf [Sub [Pre Rest]]]]]].
  exact (proj1 (Contract rho (terms_denote rho args) w pc Sub Pre)).
Qed.
