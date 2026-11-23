From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds
  MemoryFrame WriteCPS WriteBounds ConsumeBounds ReturnCall FreshCall CallBounds TemplateCall
  HybridContracts HybridCallBoundary HybridInstantiation.
Import ListNotations.
Set Implicit Arguments.
Definition hybrid_declared_contract pred nl (impl : function_semantics) fn
    (private : list nat -> world -> permission) pre post :=
  forall rho values w pc, subperm pc (wperm w) -> hybrid_template_meaning pred nl rho values w pre pc ->
    (exists v middle, impl fn values w v middle) /\
    (forall v middle, impl fn values w v middle -> exists pp,
      template_call_effect pre w pc (private values w) middle /\
      hybrid_template_meaning pred nl rho (v::values) middle post pp /\
      subperm pp (wperm middle) /\ template_return_disjoint pre w pc (private values w) pp).
Definition hybrid_template_call pred nl cert check keep upd code before s loc fn args destination T n pre plan post log Q :=
  match instantiate_hybrid args pre,instantiate_hybrid (Sym n::args) post with
  | Some pre,Some post => hybrid_return_call pred nl cert check keep upd code before s
      (fresh_call_event loc fn args destination T n) pre plan post (S n) log Q
  | _,_ => (false,log) end.
Lemma hybrid_template_call_keeps_log pred nl cert check keep upd code before s loc fn args destination T n pre plan post log Q :
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd (hybrid_template_call pred nl cert check keep upd code before s loc fn args destination T n pre plan post log Q)).
Proof.
  intros Keep; unfold hybrid_template_call; destruct (instantiate_hybrid args pre),
    (instantiate_hybrid (Sym n::args) post); try (intros; assumption).
  apply hybrid_return_call_keeps_log,Keep.
Qed.
Theorem hybrid_template_call_sound pred nl rho cert check keep upd code before s loc fn args destination T n
    pre plan post impl private w v middle log Q final :
  symcheck_sound check -> policy_sound pred cert -> predicates_local pred ->
  hybrid_declared_contract pred nl impl fn private pre post ->
  call_updater_sound pred nl (interpreted_call impl) upd -> call_updater_scoped upd ->
  (forall rho', agrees_below n rho rho' -> private_resources pred rho' w keep (private (terms_denote rho args) w)) ->
  models pred nl rho before w -> models pred nl rho s w -> heap_wf (freeze s) -> bounded_state n before -> bounded_state n s ->
  below n (terms_vars args) -> below n (term_vars destination) -> below n (hybrid_template_vars pre) ->
  below n (hybrid_template_vars post) -> below n (plan_vars plan) -> (forall next, preserves_log (Q next)) ->
  hybrid_template_call pred nl cert check keep upd code before s loc fn args destination T n pre plan post log Q=(true,final) ->
  log_valid pred nl final -> impl fn (terms_denote rho args) w v middle ->
  exists rho' next out w' ll lf,
    agrees_below n rho rho' /\ n<next /\ concrete_write middle (denote rho destination) T v w' /\
    models pred nl rho' out w' /\ heap_wf (freeze out) /\ bounded_state next out /\
    Q next out ll=(true,lf) /\ log_valid pred nl ll /\ log_valid pred nl lf.
Proof.
  intros Sound Policy Local Contract Update Scope Private Before Model Wf Bb Bs Bargs Bd Bpre Bpost Bplan Keep Run Valid Step.
  unfold hybrid_template_call in Run.
  destruct (instantiate_hybrid args pre) as [pre'|] eqn:Ip; [|destruct (instantiate_hybrid (Sym n::args) post); discriminate].
  destruct (instantiate_hybrid (Sym n::args) post) as [post'|] eqn:Iq; [|discriminate].
  set (rho1 := assign_symbol rho n v).
  assert (agrees_below n rho rho1) as A1 by apply fresh_return_agrees.
  assert (models pred nl rho1 s w) as Model1 by (apply fresh_preserves_full_snapshot; [apply below_no_self,Bs|exact Model]).
  assert (models pred nl rho1 before w) as Before1 by (apply fresh_preserves_full_snapshot; [apply below_no_self,Bb|exact Before]).
  assert (terms_denote rho1 args=terms_denote rho args) as Args1.
  { symmetry; apply terms_agree; exact (bounded_agreement Bargs A1). }
  assert (below (S n) (terms_vars (Sym n::args))) as Bactual.
  { cbn; intros x [<-|H]; [lia|specialize (Bargs x H); lia]. }
  assert (below (S n) (hybrid_vars pre')) as Bp.
  { eapply instantiate_hybrid_bounded; [apply (@below_mono n (S n)); [lia|exact Bargs]|apply (@below_mono n (S n)); [lia|exact Bpre]|exact Ip]. }
  assert (below (S n) (hybrid_vars post')) as Bq.
  { eapply instantiate_hybrid_bounded; [exact Bactual|apply (@below_mono n (S n)); [lia|exact Bpost]|exact Iq]. }
  assert (forall pc, subperm pc (wperm w) -> hybrid_meaning pred nl rho1 w pre' pc -> exists pp,
    hybrid_call_effect pre' w pc (private (terms_denote rho args) w) middle /\
    hybrid_meaning pred nl rho1 middle post' pp /\ subperm pp (wperm middle) /\
    returned_disjoint pre' w pc (private (terms_denote rho args) w) pp) as Callee.
  { intros pc Sub Pre.
    apply (@instantiate_hybrid_correct args pre pre' pred nl rho1 w pc Ip) in Pre; rewrite Args1 in Pre.
    assert (hybrid_template_meaning pred nl rho (terms_denote rho args) w pre pc) as Pre0.
    { apply (@hybrid_template_meaning_agree pre pred nl rho rho1 (terms_denote rho args) w pc (bounded_agreement Bpre A1)); exact Pre. }
    destruct (proj2 (Contract rho (terms_denote rho args) w pc Sub Pre0) v middle Step) as [pp [Effect [Post [Subp D]]]].
    exists pp; rewrite (@instantiate_hybrid_effect args pre pre' w pc (private (terms_denote rho args) w) middle Ip),
      (@instantiate_hybrid_return_disjoint args pre pre' w pc (private (terms_denote rho args) w) pp Ip).
    split; [exact Effect|]. split; [|tauto].
    apply (@instantiate_hybrid_correct (Sym n::args) post post' pred nl rho1 middle pp Iq).
    change (hybrid_template_meaning pred nl rho1 (denote rho1 (Sym n)::terms_denote rho1 args) middle post pp).
    rewrite Args1; unfold rho1; rewrite fresh_return_value.
    apply (@hybrid_template_meaning_agree post pred nl rho (assign_symbol rho n v) (v::terms_denote rho args) middle pp
      (bounded_agreement Bpost A1)); exact Post. }
  (* Expose the actual consume result once, so the postcondition footprint is
     chosen for that precondition footprint. It need not be uniform across
     all possible matches of an imprecise precondition. *)
  set (event := fresh_call_event loc fn args destination T n).
  set (Tail := fun residual ll => produce_hybrid check (CallBoundary.call_post_boundary residual) post' (S n) ll
    (fun next returned lp=>template_return_cps pred check upd code before event next returned lp Q)).
  assert (preserves_log Tail) as KT.
  { intros residual ll; apply produce_hybrid_keeps_log; intros next returned lp; apply template_return_keeps_log,Keep. }
  destruct (@consume_hybrid_call_frame pred nl rho1 cert check keep s w pre' plan (S n)
    (private (terms_denote rho args) w) log Tail final Sound Policy Local (Private rho1 A1) Model1 Wf
    (@below_mono n (S n) _ (Nat.le_succ_diag_r n) Bs) Bp
    (@below_mono n (S n) _ (Nat.le_succ_diag_r n) Bplan) KT Run Valid)
    as [pc [residual [po [ll [lf [Sub [Pre [[Subo [Region [Heap Frame]]] [Wr [Br [PostRun [Vl Vf]]]]]]]]]]]].
  destruct (Callee pc Sub Pre) as [pp [Effect [Post [Subp D]]]].
  destruct (Frame middle Effect) as [Mr [Hr Sr]].
  assert (disjoint pp po) as Disjoint by (intros a Hp Ho; destruct pre'; apply (D a Hp),Region,Ho).
  destruct (@produce_hybrid_sound pred nl rho1 check (CallBoundary.call_post_boundary residual) middle post' (S n) po pp ll
    (fun next returned lp=>template_return_cps pred check upd code before event next returned lp Q) lf
    Sound Mr Wr (@empty_eta_bounded (S n) residual Br) Bq Hr Sr Post Subp Disjoint
    ltac:(intros next returned lp; apply template_return_keeps_log,Keep) PostRun Vf)
    as [rho2 [next [returned [pout [lp [lpf [A2 [Le [Bret [Mret [Wret [Hout [Join [WriteRun [Vp Vpf]]]]]]]]]]]]]]].
  assert (agrees_below n rho rho2) as Agree by (intros x H; rewrite A2; [apply A1,H|lia]).
  assert (denote rho2 (Sym n)=v) as Result by (cbn; rewrite A2; [apply fresh_return_value|lia]).
  assert (terms_denote rho2 args=terms_denote rho args) as Args2.
  { symmetry; apply terms_agree; exact (bounded_agreement Bargs Agree). }
  assert (models pred nl rho2 before w) as Before2.
  { apply (@snapshot_agree pred nl rho rho2 (freeze before) w (bounded_agreement Bb Agree)); exact Before. }
  assert (interpreted_call impl rho2 event w middle) as Step2.
  { unfold interpreted_call,event; cbn [fresh_call_event call_function call_arguments call_result]; rewrite Args2,Result; exact Step. }
  destruct (@template_return_sound pred nl rho2 check upd code before event next returned w middle impl lp Q lpf
    Sound Local Update Scope Before2 Mret Step2 Wret (@below_mono n next _ ltac:(lia) Bb) Bret
    (@below_mono n next _ ltac:(lia) Bargs) (@below_mono n next _ ltac:(lia) Bd)
    ltac:(intros x H; cbn in H; destruct H as [<-|[]]; lia) Keep WriteRun Vpf)
    as [out [w' [lw [Write [M [Wo [Bo [End Vw]]]]]]]].
  cbn [event fresh_call_event call_destination call_destination_type call_result] in Write.
  rewrite Result,(@term_below_agree n rho rho2 destination Bd Agree) in Write.
  exists rho2,next,out,w',lw,lpf; split; [exact Agree|]. split; [lia|tauto].
Qed.

Theorem hybrid_template_call_has_result pred nl rho cert check keep upd code before s loc fn args destination T n
    pre plan post impl private w log Q final :
  symcheck_sound check -> policy_sound pred cert -> hybrid_declared_contract pred nl impl fn private pre post ->
  models pred nl rho s w -> heap_wf (freeze s) -> (forall next, preserves_log (Q next)) ->
  hybrid_template_call pred nl cert check keep upd code before s loc fn args destination T n pre plan post log Q=(true,final) ->
  log_valid pred nl final -> exists v middle, impl fn (terms_denote rho args) w v middle.
Proof.
  intros Sound Policy Contract Model Wf Keep Run Valid; unfold hybrid_template_call in Run.
  destruct (instantiate_hybrid args pre) as [pre'|] eqn:Ip; [|destruct (instantiate_hybrid (Sym n::args) post); discriminate].
  destruct (instantiate_hybrid (Sym n::args) post) as [post'|] eqn:Iq; [|discriminate].
  set (Tail := fun residual ll => produce_hybrid check (CallBoundary.call_post_boundary residual) post' (S n) ll
    (fun next returned lp=>template_return_cps pred check upd code before
      (fresh_call_event loc fn args destination T n) next returned lp Q)).
  assert (preserves_log Tail) as KT.
  { intros residual ll; apply produce_hybrid_keeps_log; intros next returned lp; apply template_return_keeps_log,Keep. }
  destruct (@consume_hybrid_sound pred nl rho cert check keep s w pre' plan log Tail final Sound Policy Model Wf KT Run Valid)
    as [pc [out [ll [lf [Sub [Pre Rest]]]]]].
  apply (@instantiate_hybrid_correct args pre pre' pred nl rho w pc Ip) in Pre.
  exact (proj1 (Contract rho (terms_denote rho args) w pc Sub Pre)).
Qed.
