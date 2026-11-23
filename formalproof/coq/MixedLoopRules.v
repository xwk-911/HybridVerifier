From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds EvalWellFormed
  MemoryFrame ProgramExec ConsumeBounds SourceCall HybridContracts HybridProgram WellFormedCPS LoopBackedge LoopControl Havoc HavocExit LoopAfter
  DeclarationCPS LoopBodyInterface RecursiveLoopPrefixes MixedAssertions MixedProduction MixedConsumeCPS MixedConsumeBounds MixedProgram.
Import ListNotations.
Set Implicit Arguments.

(* Full mixed invariant interfaces. The body is a CPS executor supplied by
   structural induction, not a trusted body-soundness axiom. Existing guard,
   havoc, loop recovery and concrete memory rules are reused unchanged.
   Internal invariant checks retain the existing synthetic location 0;
   the loop recovery check uses the source statement location loc. *)

(* The GVC0 condition interpretation of I AND guard: produce the resource
   invariant, evaluate the Boolean condition in Producing mode and assume it.
   This does not elaborate guard into an additional ordinary resource assertion.
   QCP surface pure assertions with implicit ownership still require the shared
   elaboration interface recorded in correction 4. *)
Definition mixed_produce_guarded check s invariant guard n log (Q : nat -> continuation) :=
  produce_mixed check s invariant n log (fun next out ll=>
    ceval Producing check out guard next ll (fun answer=>
      Q (next_symbol answer) (assume (output_state answer) (truthy(output_value answer))) (output_log answer))).
Lemma mixed_produce_guarded_keeps_log check s invariant guard n log Q :
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd(mixed_produce_guarded check s invariant guard n log Q)).
Proof.
  intros Keep; apply produce_mixed_keeps_log; intros next out ll v H.
  apply ceval_keeps_log; [intros answer vc Member; apply Keep,Member|exact H].
Qed.
Theorem mixed_produce_guarded_sound pred nl rho check s w invariant guard value n po pc log Q final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s ->
  below n (hformula_vars invariant) -> below n (cexpr_vars guard) ->
  heap_meaning pred rho (h(freeze s)) (wmem w) po -> subperm po (wperm w) ->
  mixed_meaning pred nl rho [] w invariant pc -> subperm pc (wperm w) -> disjoint pc po ->
  cevaluates rho w guard value -> value<>0 -> (forall next, preserves_log(Q next)) ->
  mixed_produce_guarded check s invariant guard n log Q=(true,final) -> log_valid pred nl final ->
  exists rho' next out ll lf,
    agrees_below n rho rho' /\ n<=next /\ bounded_state next out /\ models pred nl rho' out w /\
    heap_wf(freeze out) /\ Q next out ll=(true,lf) /\ log_valid pred nl ll /\ log_valid pred nl lf.
Proof.
  intros Sound Model Wf Bs Bi Bg Heap Subo Inv Subc D Eval Nonzero Keep Run Valid.
  set (Tail := fun next out ll=>ceval Producing check out guard next ll (fun answer=>
    Q (next_symbol answer) (assume (output_state answer) (truthy(output_value answer))) (output_log answer))).
  assert (forall next, preserves_log(Tail next)) as KT.
  { intros next out ll v H; apply ceval_keeps_log; [intros answer vc Member; apply Keep,Member|exact H]. }
  destruct (@produce_mixed_sound pred nl rho check s w invariant n po pc log Tail final
    Sound Model Wf Bs Bi Heap Subo Inv Subc D KT Run Valid)
    as [rho1 [n1 [s1 [p1 [l1 [f1 [A1 [Le1 [B1 [M1 [W1 [H1 [J1 [Next [Vl1 Vf1]]]]]]]]]]]]]]].
  assert (cevaluates rho1 w guard value) as Eval1.
  { eapply cevaluates_agree; [exact (bounded_agreement Bg A1)|exact Eval]. }
  set (K := fun answer=>Q (next_symbol answer) (assume (output_state answer) (truthy(output_value answer))) (output_log answer)).
  assert (kont_keeps_log K) as KK by (intros answer vc H; apply Keep,H).
  destruct (@ceval_sound_wf guard pred nl rho1 Producing check s1 w n1 l1 K f1
    Sound M1 W1 B1 (@below_mono n n1 _ Le1 Bg) ltac:(intros _; exists value; exact Eval1) KK Next Vf1)
    as [rho2 [out [lf [A2 [Le2 [Bo [Bt [Mo [Wo [Guard [End Vf]]]]]]]]]]].
  assert (denote rho2 (output_value out)=value) as Value by (eapply cevaluates_deterministic; eauto).
  assert (models pred nl rho2 (assume(output_state out)(truthy(output_value out))) w) as Ma.
  { apply assume_models; split; [exact Mo|]. cbn; rewrite Value; exact Nonzero. }
  exists rho2,(next_symbol out),(assume(output_state out)(truthy(output_value out))),(output_log out),lf.
  split; [intros x H; rewrite A2; [apply A1,H|lia]|]. split; [lia|]. split.
  - apply assume_bounded; [exact Bo|apply truthy_bounded,Bt].
  - split; [exact Ma|]. split; [exact Wo|]. split; [exact End|]. split; [|exact Vf].
    eapply valid_sublog; [|exact Vf]. intros vc H; pose proof (KK out vc H) as Kept; rewrite End in Kept; exact Kept.
Qed.
Definition mixed_well_formed_guarded check s invariant guard n log (Q : nat -> continuation) :=
  mixed_produce_guarded check s invariant guard n log (fun n1 out l1=>
    mixed_produce_guarded check (with_pi s (pi(freeze out))) invariant guard n1 l1 Q).
Lemma mixed_well_formed_guarded_keeps_log check s invariant guard n log Q :
  (forall next, preserves_log(Q next)) -> forall v, In v log ->
  In v (snd(mixed_well_formed_guarded check s invariant guard n log Q)).
Proof.
  intros Keep; apply mixed_produce_guarded_keeps_log; intros next out ll; apply mixed_produce_guarded_keeps_log,Keep.
Qed.
Theorem mixed_well_formed_guarded_sound pred nl rho check s w invariant guard value n po pc log Q final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s ->
  below n (hformula_vars invariant) -> below n (cexpr_vars guard) ->
  heap_meaning pred rho (h(freeze s)) (wmem w) po -> subperm po (wperm w) ->
  mixed_meaning pred nl rho [] w invariant pc -> subperm pc (wperm w) -> disjoint pc po ->
  cevaluates rho w guard value -> value<>0 -> (forall next, preserves_log(Q next)) ->
  mixed_well_formed_guarded check s invariant guard n log Q=(true,final) -> log_valid pred nl final ->
  exists rho' next out ll lf,
    agrees_below n rho rho' /\ n<=next /\ bounded_state next out /\ models pred nl rho' out w /\
    heap_wf(freeze out) /\ Q next out ll=(true,lf) /\ log_valid pred nl ll /\ log_valid pred nl lf.
Proof.
  intros Sound Model Wf Bs Bi Bg Heap Subo Inv Subc D Eval Nonzero Keep Run Valid.
  set (Tail := fun n1 out l1=>mixed_produce_guarded check (with_pi s (pi(freeze out))) invariant guard n1 l1 Q).
  assert (forall next, preserves_log(Tail next)) as KT.
  { intros next out ll; apply mixed_produce_guarded_keeps_log,Keep. }
  destruct (@mixed_produce_guarded_sound pred nl rho check s w invariant guard value n po pc log Tail final
    Sound Model Wf Bs Bi Bg Heap Subo Inv Subc D Eval Nonzero KT Run Valid)
    as [rho1 [n1 [s1 [l1 [f1 [A1 [Le1 [B1 [M1 [W1 [Next [Vl1 Vf1]]]]]]]]]]]].
  assert (models pred nl rho1 (with_pi s (pi(freeze s1))) w) as Restart.
  { apply replace_pi_models.
    - apply (@snapshot_agree pred nl rho rho1 (freeze s) w (bounded_agreement Bs A1)); exact Model.
    - exact (proj1(proj2(proj2(proj2 M1)))). }
  assert (bounded_state n1 (with_pi s (pi(freeze s1)))) as Br.
  { apply replace_pi_from_bounded; [exact (@below_mono n n1 _ Le1 Bs)|exact B1]. }
  assert (heap_meaning pred rho1 (h(freeze s)) (wmem w) po) as Hr.
  { apply (@heap_agree pred rho rho1 (h(freeze s)) (bounded_agreement (bound_h Bs) A1)); exact Heap. }
  assert (mixed_meaning pred nl rho1 [] w invariant pc) as Ir.
  { apply (@mixed_meaning_agree invariant pred nl rho rho1 [] w pc (bounded_agreement Bi A1)); exact Inv. }
  assert (cevaluates rho1 w guard value) as Er.
  { eapply cevaluates_agree; [exact (bounded_agreement Bg A1)|exact Eval]. }
  destruct (@mixed_produce_guarded_sound pred nl rho1 check (with_pi s (pi(freeze s1))) w invariant guard value n1 po pc l1 Q f1
    Sound Restart Wf Br (@below_mono n n1 _ Le1 Bi) (@below_mono n n1 _ Le1 Bg) Hr Subo Ir Subc D Er Nonzero Keep Next Vf1)
    as [rho2 [n2 [s2 [l2 [f2 [A2 [Le2 [B2 [M2 [W2 [End [Vl2 Vf2]]]]]]]]]]]].
  exists rho2,n2,s2,l2,f2; split; [intros x H; rewrite A2; [apply A1,H|lia]|]. split; [lia|tauto].
Qed.


(* Fig. A9: evaluate the guard at the backedge, retain its checks, and consume
   the invariant from the ORIGINAL body-final snapshot. In particular, the
   guard's temporary optimistic reads and branch assumptions are not imported
   into invariant matching. The fresh supply still advances. *)
Definition mixed_check_backedge pred nl cert check keep (select : plan_selector) s invariant guard n log :=
  ceval Executing check s guard n log (fun answer=>
    consume_mixed pred nl cert check keep 0 (checks_only s (output_state answer)) invariant
      (select s [] (next_symbol answer)) (output_log answer) (fun _ log=>(true,log))).
Lemma mixed_check_backedge_keeps_log pred nl cert check keep select s invariant guard n log v :
  In v log -> In v (snd (mixed_check_backedge pred nl cert check keep select s invariant guard n log)).
Proof.
  apply ceval_keeps_log; intros out vc Member; apply consume_mixed_keeps_log;
    [intros st ll u H; exact H|exact Member].
Qed.
Theorem mixed_check_backedge_sound pred nl rho cert check keep select s w invariant guard n log final :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w -> heap_wf(freeze s) ->
  bounded_state n s -> below n (hformula_vars invariant) -> below n (cexpr_vars guard) ->
  mixed_check_backedge pred nl cert check keep select s invariant guard n log=(true,final) -> log_valid pred nl final ->
  (exists value, cevaluates rho w guard value) /\
  exists pc, subperm pc (wperm w) /\ mixed_meaning pred nl rho [] w invariant pc.
Proof.
  intros Sound Policy Model Wf Bs Bi Bg Run Valid.
  set (K := fun answer=>consume_mixed pred nl cert check keep 0 (checks_only s (output_state answer)) invariant
    (select s [] (next_symbol answer)) (output_log answer) (fun _ log=>(true,log))).
  assert (kont_keeps_log K) as Keep.
  { intros out vc Member; apply consume_mixed_keeps_log; [intros st ll u H; exact H|exact Member]. }
  destruct (@ceval_sound_wf guard pred nl rho Executing check s w n log K final
    Sound Model Wf Bs Bg ltac:(discriminate) Keep Run Valid)
    as [rho1 [out [lf [Agree [Le [Bo [Bt [Mo [Wo [Guard [Next Vf]]]]]]]]]]].
  assert (models pred nl rho1 (checks_only s (output_state out)) w) as Original.
  { apply (@snapshot_agree pred nl rho rho1 (freeze s) w (bounded_agreement Bs Agree)); exact Model. }
  destruct (@consume_mixed_sound pred nl rho1 cert check keep 0 (checks_only s (output_state out)) w invariant
    (select s [] (next_symbol out)) (output_log out) (fun _ log=>(true,log)) lf
    Sound Policy Original Wf ltac:(intros st ll v H; exact H) Next Vf)
    as [pc [residual [ll [last [Sub [Inv Rest]]]]]].
  split; [exists (denote rho1 (output_value out)); exact Guard|]. exists pc; split; [exact Sub|].
  apply (@mixed_meaning_agree invariant pred nl rho rho1 [] w pc (bounded_agreement Bi Agree)); exact Inv.
Qed.

Definition mixed_produce_exit_guarded check s invariant guard n log Q :=
  mixed_produce_guarded check s invariant (negate_guard guard) n log Q.
Lemma mixed_produce_exit_guarded_keeps_log check s invariant guard n log Q :
  (forall next, preserves_log(Q next)) -> forall v, In v log ->
  In v (snd(mixed_produce_exit_guarded check s invariant guard n log Q)).
Proof. apply mixed_produce_guarded_keeps_log. Qed.
Theorem mixed_produce_exit_guarded_sound pred nl rho check s w invariant guard n po pc log Q final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s ->
  below n (hformula_vars invariant) -> below n (cexpr_vars guard) ->
  heap_meaning pred rho (h(freeze s)) (wmem w) po -> subperm po (wperm w) ->
  mixed_meaning pred nl rho [] w invariant pc -> subperm pc (wperm w) -> disjoint pc po ->
  cevaluates rho w guard 0 -> (forall next, preserves_log(Q next)) ->
  mixed_produce_exit_guarded check s invariant guard n log Q=(true,final) -> log_valid pred nl final ->
  program_post pred nl rho n w Q.
Proof.
  intros Sound Model Wf Bs Bi Bg Heap Subo Inv Subc D Guard Keep Run Valid.
  destruct (@mixed_produce_guarded_sound pred nl rho check s w invariant (negate_guard guard) 1 n po pc log Q final
    Sound Model Wf Bs Bi Bg Heap Subo Inv Subc D (negate_false_guard Guard) ltac:(discriminate) Keep Run Valid)
    as [rho1 [next [out [ll [lf [A [Le [B [M [W [End [Vl Vf]]]]]]]]]]]].
  exists rho1,next,out,ll,lf; tauto.
Qed.

(* Actual exit reconstruction after entry consumption. The old NL description
   is cleared and optimistic caches potentially aliasing modified local storage
   are invalidated by loop_exit_seed before I and NOT guard are produced. *)
Definition mixed_reconstruct_loop_exit check selected s invariant guard n log Q :=
  let '(base,next) := loop_exit_seed check selected s n in
  mixed_produce_exit_guarded check base invariant guard next log Q.
Lemma mixed_reconstruct_loop_exit_keeps_log check selected s invariant guard n log Q :
  (forall next, preserves_log(Q next)) -> forall v, In v log ->
  In v (snd(mixed_reconstruct_loop_exit check selected s invariant guard n log Q)).
Proof.
  unfold mixed_reconstruct_loop_exit; destruct (loop_exit_seed check selected s n); apply mixed_produce_exit_guarded_keeps_log.
Qed.
Theorem mixed_reconstruct_loop_exit_sound pred nl rho check selected s invariant guard n before after po pc log Q final :
  symcheck_sound check -> symbolic_models pred rho (freeze s) before -> heap_wf(freeze s) -> bounded_state n s ->
  below n (hformula_vars invariant) -> below n (cexpr_vars guard) ->
  havoc_frame rho (havoc_addresses selected (h(freeze s))) before after ->
  havoc_heap_meaning selected pred rho (h(freeze s)) (wmem after) po -> subperm po (wperm after) ->
  mixed_meaning pred nl rho [] after invariant pc -> subperm pc (wperm after) -> disjoint pc po ->
  cevaluates rho after guard 0 -> (forall next, preserves_log(Q next)) ->
  mixed_reconstruct_loop_exit check selected s invariant guard n log Q=(true,final) -> log_valid pred nl final ->
  program_post pred nl rho n after Q.
Proof.
  intros Sound Model Wf Bs Bi Bg Frame Shape Subo Inv Subc D Guard Keep Run Valid.
  destruct (@loop_exit_seed_sound_footprint pred nl rho check selected s n before after po
    Sound Model Wf Bs Frame Shape Subo) as [rho1 [A [Le [M [W [B H]]]]]].
  unfold mixed_reconstruct_loop_exit in Run; destruct (loop_exit_seed check selected s n) as [base next]; cbn in Le,M,W,B,H.
  assert (mixed_meaning pred nl rho1 [] after invariant pc) as Inv1.
  { apply (@mixed_meaning_agree invariant pred nl rho rho1 [] after pc (bounded_agreement Bi A)); exact Inv. }
  assert (cevaluates rho1 after guard 0) as Guard1.
  { eapply cevaluates_agree; [exact (bounded_agreement Bg A)|exact Guard]. }
  apply (@program_post_weaken pred nl rho rho1 n next after Q A Le).
  exact (@mixed_produce_exit_guarded_sound pred nl rho1 check base after invariant guard next po pc log Q final
    Sound M W B (@below_mono n next _ Le Bi) (@below_mono n next _ Le Bg) H Subo Inv1 Subc D Guard1 Keep Run Valid).
Qed.


(* A retained private heap is an ambient footprint, not a second ownership
   copy of a resource mentioned by the invariant. For every actual invariant
   witness, require separation from the retained ordinary-heap footprint. *)
Definition mixed_local_frame_goal pred nl s invariant rho w :=
  forall pc po, subperm pc(wperm w) -> mixed_meaning pred nl rho [] w invariant pc ->
    heap_meaning pred rho(h(freeze s))(wmem w)po -> disjoint pc po.
Definition mixed_check_local_frame pred nl s invariant log (Q:continuation) :=
  let '(out,ll):=addcheck s 0(mixed_local_frame_goal pred nl s invariant)log in Q out ll.
Lemma mixed_check_local_frame_keeps_log pred nl s invariant log Q : preserves_log Q -> forall v,
  In v log -> In v(snd(mixed_check_local_frame pred nl s invariant log Q)).
Proof. intros Keep v H; apply Keep; right; exact H. Qed.
Theorem mixed_check_local_frame_sound pred nl rho s w invariant log Q final :
  models pred nl rho s w -> preserves_log Q -> mixed_check_local_frame pred nl s invariant log Q=(true,final) ->
  log_valid pred nl final -> mixed_local_frame_goal pred nl s invariant rho w.
Proof.
  intros Model Keep Run Valid.
  assert(log_valid pred nl (snd(addcheck s 0(mixed_local_frame_goal pred nl s invariant)log)))as VL.
  { eapply valid_sublog; [|exact Valid]. intros v H.
    pose proof(Keep(fst(addcheck s 0(mixed_local_frame_goal pred nl s invariant)log))
      (snd(addcheck s 0(mixed_local_frame_goal pred nl s invariant)log))v H)as Retained.
    change(mixed_check_local_frame pred nl s invariant log Q=(true,final))in Run.
    unfold mixed_check_local_frame in Run; cbn in Run,Retained; rewrite Run in Retained; exact Retained. }
  exact(@addcheck_log_requires_frozen_goal pred nl s 0(mixed_local_frame_goal pred nl s invariant)log VL rho w Model).
Qed.
Lemma mixed_local_frame_empty_valid pred nl s invariant : h(freeze s)=[] ->
  vc_valid pred nl(HVC 0(freeze s)(mixed_local_frame_goal pred nl s invariant)).
Proof. intros Empty rho w Model pc po Sub Inv Heap; rewrite Empty in Heap; intros a Hc Ho; apply(Heap a Ho). Qed.



Definition mixed_consume_loop_entry pred nl cert check keep (select : plan_selector) s invariant guard n log
    (Q : nat -> continuation) :=
  ceval Executing check s guard n log (fun answer=>
    consume_mixed pred nl cert check keep 0 (checks_only s (output_state answer)) invariant
      (select s [] (next_symbol answer)) (output_log answer) (Q (next_symbol answer))).
Lemma mixed_consume_loop_entry_keeps_log pred nl cert check keep select s invariant guard n log Q :
  (forall next, preserves_log(Q next)) -> forall v, In v log ->
  In v (snd(mixed_consume_loop_entry pred nl cert check keep select s invariant guard n log Q)).
Proof.
  intros Keep; apply ceval_keeps_log; intros out vc Member; apply consume_mixed_keeps_log; [apply Keep|exact Member].
Qed.
Theorem mixed_consume_loop_entry_sound pred nl rho cert check keep select s w invariant guard n log Q final :
  symcheck_sound check -> policy_sound pred cert -> selector_scoped select ->
  models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s ->
  below n (hformula_vars invariant) -> below n (cexpr_vars guard) ->
  (forall next, preserves_log(Q next)) ->
  mixed_consume_loop_entry pred nl cert check keep select s invariant guard n log Q=(true,final) -> log_valid pred nl final ->
  (exists value, cevaluates rho w guard value) /\
  exists rho1 next pc out ll lf,
    agrees_below n rho rho1 /\ n<=next /\ subperm pc (wperm w) /\
    mixed_meaning pred nl rho [] w invariant pc /\
    symbolic_models pred rho1 (freeze out) (transfer w pc) /\ heap_wf(freeze out) /\ bounded_state next out /\
    Q next out ll=(true,lf) /\ log_valid pred nl ll /\ log_valid pred nl lf.
Proof.
  intros Sound Policy Select Model Wf Bs Bi Bg Keep Run Valid.
  set (K := fun answer=>consume_mixed pred nl cert check keep 0 (checks_only s (output_state answer)) invariant
    (select s [] (next_symbol answer)) (output_log answer) (Q(next_symbol answer))).
  assert (kont_keeps_log K) as KK.
  { intros out vc Member; apply consume_mixed_keeps_log; [apply Keep|exact Member]. }
  destruct (@ceval_sound_wf guard pred nl rho Executing check s w n log K final
    Sound Model Wf Bs Bg ltac:(discriminate) KK Run Valid)
    as [rho1 [answer [last [A [Le [Ba [Bt [Ma [Wa [Guard [Next Vf]]]]]]]]]]].
  assert (models pred nl rho1 (checks_only s (output_state answer)) w) as Original.
  { apply (@snapshot_agree pred nl rho rho1 (freeze s) w (bounded_agreement Bs A)); exact Model. }
  assert (below(next_symbol answer)(plan_vars(select s [] (next_symbol answer)))) as Bplan.
  { apply Select; [exact (@below_mono n (next_symbol answer) _ Le Bs)|intros x H; contradiction]. }
  destruct (@consume_mixed_sound_bounded pred nl rho1 cert check keep 0 (checks_only s (output_state answer)) w invariant
    (select s [] (next_symbol answer)) (next_symbol answer) (output_log answer) (Q(next_symbol answer)) last
    Sound Policy Original Wf (@below_mono n (next_symbol answer) _ Le Bs) (@below_mono n (next_symbol answer) _ Le Bi)
    Bplan (Keep(next_symbol answer)) Next Vf)
    as [pc [out [ll [lf [Sub [Inv [Frame [Wo [Bo [End [Vl Vlf]]]]]]]]]]].
  split; [exists (denote rho1(output_value answer)); exact Guard|].
  assert (mixed_meaning pred nl rho [] w invariant pc) as Inv0.
  { apply (@mixed_meaning_agree invariant pred nl rho rho1 [] w pc (bounded_agreement Bi A)); exact Inv. }
  exists rho1,(next_symbol answer),pc,out,ll,lf; tauto.
Qed.
Definition mixed_source_loop_after pred nl cert check keep selected select s invariant guard n log Q :=
  mixed_consume_loop_entry pred nl cert check keep select s invariant guard n log (fun next out ll=>
    mixed_reconstruct_loop_exit check selected out invariant guard next ll Q).
Lemma mixed_source_loop_after_keeps_log pred nl cert check keep selected select s invariant guard n log Q :
  (forall next, preserves_log(Q next)) -> forall v, In v log ->
  In v (snd(mixed_source_loop_after pred nl cert check keep selected select s invariant guard n log Q)).
Proof.
  intros Keep; apply mixed_consume_loop_entry_keeps_log; intro next; intros out ll v H;
    apply mixed_reconstruct_loop_exit_keeps_log; assumption.
Qed.


Definition mixed_check_body_with pred nl cert check keep select (run:body_executor) s invariant guard n log :=
  run s n log(fun next out ll=>mixed_check_backedge pred nl cert check keep select out invariant guard next ll).
Definition mixed_check_guarded_with pred nl cert check keep select run s invariant guard n log :=
  mixed_well_formed_guarded check s invariant guard n log(fun next out ll=>
    mixed_check_body_with pred nl cert check keep select run out invariant guard next ll).
Definition mixed_check_framed_with pred nl cert check keep select run s invariant guard n log :=
  mixed_check_local_frame pred nl s invariant log(fun seed ll=>
    mixed_check_guarded_with pred nl cert check keep select run seed invariant guard n ll).
Definition mixed_exec_loop_with pred nl cert check kb kc selected select loc run s invariant guard n log Q :=
  let '(seed,next):=loop_seed kb selected s n in
  loop_checks s loc guard
    (fun ll=>mixed_check_framed_with pred nl cert check kc select run seed invariant guard next ll)
    (fun ll=>mixed_source_loop_after pred nl cert check kc selected select s invariant guard n ll Q)log.

Lemma mixed_body_with_keeps_log pred nl cert check keep select run s invariant guard n log v :
  body_keeps_log run ->In v log ->In v(snd(mixed_check_body_with pred nl cert check keep select run s invariant guard n log)).
Proof. intros Keep H; apply Keep; [intros next out ll vc Member; apply mixed_check_backedge_keeps_log,Member|exact H]. Qed.
Lemma mixed_guarded_with_keeps_log pred nl cert check keep select run s invariant guard n log v :
  body_keeps_log run ->In v log ->In v(snd(mixed_check_guarded_with pred nl cert check keep select run s invariant guard n log)).
Proof. intros Keep; apply mixed_well_formed_guarded_keeps_log; intros next out ll vc H; apply mixed_body_with_keeps_log; assumption. Qed.
Lemma mixed_framed_with_keeps_log pred nl cert check keep select run s invariant guard n log v :
  body_keeps_log run ->In v log ->In v(snd(mixed_check_framed_with pred nl cert check keep select run s invariant guard n log)).
Proof. intros Keep; apply mixed_check_local_frame_keeps_log; intros seed ll vc H; apply mixed_guarded_with_keeps_log; assumption. Qed.
Lemma mixed_loop_with_keeps_log pred nl cert check kb kc selected select loc run s invariant guard n log Q v :
  body_keeps_log run ->(forall next,preserves_log(Q next)) ->In v log ->
  In v(snd(mixed_exec_loop_with pred nl cert check kb kc selected select loc run s invariant guard n log Q)).
Proof.
  intros Body Keep H; unfold mixed_exec_loop_with; destruct(loop_seed kb selected s n).
  apply loop_checks_keeps_log; [intros ll vc Member; apply mixed_framed_with_keeps_log; assumption|
    intros ll vc Member; apply mixed_source_loop_after_keeps_log; assumption|exact H].
Qed.

Theorem mixed_body_with_sound pred nl cert check keep select run vars safe runs s w rho invariant guard n log final :
  symcheck_sound check ->policy_sound pred cert ->body_sound pred nl run vars safe runs ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n vars ->finite_world w ->
  below n(hformula_vars invariant) ->below n(cexpr_vars guard) ->
  mixed_check_body_with pred nl cert check keep select run s invariant guard n log=(true,final) ->log_valid pred nl final ->
  safe rho w /\forall after,runs rho w after ->(exists value,cevaluates rho after guard value) /\
    exists pc,subperm pc(wperm after) /\mixed_meaning pred nl rho [] after invariant pc.
Proof.
  intros Solver Policy Body Model Wf Bound Bvars Fin Bi Bg Run Valid.
  destruct(Body s w rho n log(fun next out ll=>mixed_check_backedge pred nl cert check keep select out invariant guard next ll)final
    Model Wf Bound Bvars Fin ltac:(intros next out ll v H; apply mixed_check_backedge_keeps_log,H)Run Valid)as[Safe All].
  split; [exact Safe|]. intros after Actual.
  destruct(All after Actual)as[rho1[next[out[ll[lf[Agree[Le[Mo[Wo[Bo[Next[Vl Vf]]]]]]]]]]]].
  destruct(@mixed_check_backedge_sound pred nl rho1 cert check keep select out after invariant guard next ll lf
    Solver Policy Mo Wo Bo(@below_mono n next _ Le Bi)(@below_mono n next _ Le Bg)Next Vf)as[[value Guard][pc[Sub Inv]]].
  split.
  - exists value; eapply cevaluates_agree; [|exact Guard]. intros x H; apply Agree,Bg,H.
  - exists pc; split; [exact Sub|].
    apply(@mixed_meaning_agree invariant pred nl rho rho1 [] after pc(bounded_agreement Bi Agree)); exact Inv.
Qed.
Theorem mixed_guarded_with_sound pred nl cert check keep select run vars safe runs s w rho invariant guard value n po pc log final :
  symcheck_sound check ->policy_sound pred cert ->body_keeps_log run ->body_sound pred nl run vars safe runs ->body_agrees vars safe runs ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n vars ->finite_world w ->
  below n(hformula_vars invariant) ->below n(cexpr_vars guard) ->
  heap_meaning pred rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
  mixed_meaning pred nl rho [] w invariant pc ->subperm pc(wperm w) ->disjoint pc po ->
  cevaluates rho w guard value ->value<>0 ->
  mixed_check_guarded_with pred nl cert check keep select run s invariant guard n log=(true,final) ->log_valid pred nl final ->
  safe rho w /\forall after,runs rho w after ->(exists value,cevaluates rho after guard value) /\
    exists pc,subperm pc(wperm after) /\mixed_meaning pred nl rho [] after invariant pc.
Proof.
  intros Solver Policy Keep Body[SafeAgree RunsAgree]Model Wf Bound Bvars Fin Bi Bg Heap Subo Inv Subc D Guard NZ Run Valid.
  destruct(@mixed_well_formed_guarded_sound pred nl rho check s w invariant guard value n po pc log
    (fun next out ll=>mixed_check_body_with pred nl cert check keep select run out invariant guard next ll)final
    Solver Model Wf Bound Bi Bg Heap Subo Inv Subc D Guard NZ
    ltac:(intros next out ll v H; apply mixed_body_with_keeps_log; assumption)Run Valid)
    as[rho1[next[out[ll[lf[Agree[Le[Bo[Mo[Wo[Next[Vl Vf]]]]]]]]]]]].
  destruct(@mixed_body_with_sound pred nl cert check keep select run vars safe runs out w rho1 invariant guard next ll lf
    Solver Policy Body Mo Wo Bo(@below_mono n next _ Le Bvars)Fin
    (@below_mono n next _ Le Bi)(@below_mono n next _ Le Bg)Next Vf)as[Safe All].
  split.
  - eapply SafeAgree; [intros x H; apply Agree,Bvars,H|exact Safe].
  - intros after Actual; assert(runs rho1 w after)as Actual1.
    { eapply RunsAgree; [exact(bounded_agreement Bvars Agree)|exact Actual]. }
    destruct(All after Actual1)as[[v Eval][p[Sub Target]]]; split.
    + exists v; eapply cevaluates_agree; [intros x H; apply Agree,Bg,H|exact Eval].
    + exists p; split; [exact Sub|].
      apply(@mixed_meaning_agree invariant pred nl rho rho1 [] after p(bounded_agreement Bi Agree)); exact Target.
Qed.
Theorem mixed_framed_with_sound pred nl cert check keep select run vars safe runs s w rho invariant guard value n po pc log final :
  symcheck_sound check ->policy_sound pred cert ->body_keeps_log run ->body_sound pred nl run vars safe runs ->body_agrees vars safe runs ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n vars ->finite_world w ->
  below n(hformula_vars invariant) ->below n(cexpr_vars guard) ->
  heap_meaning pred rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
  mixed_meaning pred nl rho [] w invariant pc ->subperm pc(wperm w) ->
  cevaluates rho w guard value ->value<>0 ->
  mixed_check_framed_with pred nl cert check keep select run s invariant guard n log=(true,final) ->log_valid pred nl final ->
  safe rho w /\forall after,runs rho w after ->(exists value,cevaluates rho after guard value) /\
    exists pc,subperm pc(wperm after) /\mixed_meaning pred nl rho [] after invariant pc.
Proof.
  intros Solver Policy Keep Body Agree Model Wf Bound Bvars Fin Bi Bg Heap Subo Inv Subc Guard NZ Run Valid.
  assert(mixed_local_frame_goal pred nl s invariant rho w)as Frame.
  { eapply(@mixed_check_local_frame_sound pred nl rho s w invariant log
      (fun seed ll=>mixed_check_guarded_with pred nl cert check keep select run seed invariant guard n ll)final).
    - exact Model.
    - intros seed ll v H; apply mixed_guarded_with_keeps_log; assumption.
    - exact Run.
    - exact Valid. }
  unfold mixed_check_framed_with,mixed_check_local_frame in Run; cbn[addcheck]in Run.
  exact(@mixed_guarded_with_sound pred nl cert check keep select run vars safe runs
    (State(freeze s)(HVC 0(freeze s)(mixed_local_frame_goal pred nl s invariant)::vcs s))w rho invariant guard value n po pc
    (HVC 0(freeze s)(mixed_local_frame_goal pred nl s invariant)::log)final
    Solver Policy Keep Body Agree Model Wf Bound Bvars Fin Bi Bg Heap Subo Inv Subc(Frame pc po Subc Inv Heap)Guard NZ Run Valid).
Qed.

Theorem mixed_loop_with_evidence pred nl rho cert check loc kb kc selected select run s w invariant guard n log Q final :
  symcheck_sound check ->policy_sound pred cert ->selector_scoped select ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
  below n(hformula_vars invariant) ->below n(cexpr_vars guard) ->(forall next,preserves_log(Q next)) ->
  mixed_exec_loop_with pred nl cert check kb kc selected select loc run s invariant guard n log Q=(true,final) ->log_valid pred nl final ->
  exists rb lb,
    mixed_check_framed_with pred nl cert check kc select run(fst(loop_seed kb selected s n))invariant guard(snd(loop_seed kb selected s n))log=(rb,lb) /\
    log_valid pred nl lb /\(rb=false ->cevaluates rho w guard 0) /\(exists value,cevaluates rho w guard value) /\
    exists rho1 next pc out ll lf,
      agrees_below n rho rho1 /\n<=next /\subperm pc(wperm w) /\mixed_meaning pred nl rho [] w invariant pc /\
      symbolic_models pred rho1(freeze out)(transfer w pc) /\heap_wf(freeze out) /\bounded_state next out /\
      mixed_reconstruct_loop_exit check selected out invariant guard next ll Q=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Solver Policy Select Model Wf Bs Bi Bg Keep Run Valid.
  unfold mixed_exec_loop_with in Run; destruct(loop_seed kb selected s n)as[seed ns]eqn:Seed.
  destruct(@loop_checks_sound pred nl rho s w loc guard
    (fun ll=>mixed_check_framed_with pred nl cert check kc select run seed invariant guard ns ll)
    (fun ll=>mixed_source_loop_after pred nl cert check kc selected select s invariant guard n ll Q)log final
    Model ltac:(intros ll v H; apply mixed_source_loop_after_keeps_log; assumption)Run Valid)
    as[rb[lb[la[Body[After[Vb[Va[Recovery Precise]]]]]]]].
  destruct(@mixed_consume_loop_entry_sound pred nl rho cert check kc select s w invariant guard n lb
    (fun next out ll=>mixed_reconstruct_loop_exit check selected out invariant guard next ll Q)la
    Solver Policy Select Model Wf Bs Bi Bg
    ltac:(intros next out ll v H; apply mixed_reconstruct_loop_exit_keeps_log; assumption)After Va)as[Guard Rest].
  exists rb,lb; cbn; split; [exact Body|]. split; [exact Vb|]. split; [exact Recovery|]. split; assumption.
Qed.

(* These instances discharge the body interfaces using the actual executor;
   callers of the generic loop theorem need not trust a body oracle. *)
Definition mixed_program_body pred nl cert check wu cu specs code body : body_executor :=
  fun s n log Q=>exec_mixed_program pred nl cert check wu cu specs code s body n log Q.
Lemma mixed_program_body_keeps_log pred nl cert check wu cu specs code body :
  body_keeps_log(mixed_program_body pred nl cert check wu cu specs code body).
Proof. intros s n log Q Keep v Member; apply exec_mixed_program_keeps_log; assumption. Qed.
Lemma mixed_program_body_sound pred nl impl cert check wu cu specs code body :
  mixed_interfaces pred nl cert check wu cu specs impl ->
  body_sound pred nl(mixed_program_body pred nl cert check wu cu specs code body)(mixed_program_vars specs body)
    (fun rho w=>program_safe impl rho w body)(fun rho w after=>program_runs impl rho w body after).
Proof. intros Interfaces s w rho n log Q final Model Wf Bs Bb Fin Keep Run Valid; eapply exec_mixed_program_sound; eassumption. Qed.
Lemma mixed_program_body_agrees specs impl body : body_agrees(mixed_program_vars specs body)
    (fun rho w=>program_safe impl rho w body)(fun rho w after=>program_runs impl rho w body after).
Proof.
  split.
  - intros rho rho' w Agree Safe; eapply mixed_safe_agree; eassumption.
  - intros rho rho' w after Agree Run; eapply mixed_runs_agree; eassumption.
Qed.
