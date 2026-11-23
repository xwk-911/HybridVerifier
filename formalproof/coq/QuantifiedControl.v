From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS PredicateConsume
  PredicatePrecision ConsumeSplit ConsumeFrame ConditionalConsume QuantifiedAssertions.
Import ListNotations.
Set Implicit Arguments.

(* Choose disjuncts and existential witnesses, but retain conditional nodes in
   their original sequence position. No assertion evaluation is hoisted. *)
Fixpoint normalize_control env f plan : option control_formula := match f,plan with
  | QEmp,PlanAtom => Some (FSpine CEmp)
  | QAtom a,PlanAtom => match resolve_atom env a with Some f => Some (FSpine f) | None => None end
  | QSep a b,PlanSep pa pb => match normalize_control env a pa,normalize_control env b pb with
      Some fa,Some fb => Some (FSequence fa fb) | _,_ => None end
  | QOr a _,PlanLeft pa => normalize_control env a pa
  | QOr _ b,PlanRight pb => normalize_control env b pb
  | QExists body,PlanWitness w p => match resolve_term env w with
      Some t => normalize_control (t::env) body p | None => None end
  | QIf t a b,PlanIf pa pb => match resolve_term env t,normalize_control env a pa,normalize_control env b pb with
      Some t,Some fa,Some fb => Some (FConditional t fa fb) | _,_,_ => None end
  | _,_ => None end.

Theorem normalize_control_sound f : forall pred env plan rho out m p,
  normalize_control env f plan = Some out -> control_meaning pred rho out m p ->
  formula_meaning pred rho (map (denote rho) env) f m p.
Proof.
  induction f as [|a|a IHa b IHb|a IHa b IHb|body IH|guard a IHa b IHb];
    intros pred env plan rho out m p E H; destruct plan; cbn in E |- *; try discriminate.
  - inversion E; subst; exact H.
  - destruct (resolve_atom env a) as [atom|] eqn:A; [|discriminate].
    inversion E; subst. eapply resolve_atom_sound; eauto.
  - destruct (normalize_control env a plan1) as [fa|] eqn:A; [|discriminate].
    destruct (normalize_control env b plan2) as [fb|] eqn:B; [|discriminate].
    inversion E; subst. destruct H as [pa [pb [D [J [Ha Hb]]]]].
    exists pa,pb; split; [exact D|]. split; [exact J|]. split; [eapply IHa|eapply IHb]; eauto.
  - left; eapply IHa; eauto.
  - right; eapply IHb; eauto.
  - destruct (resolve_term env witness) as [t|] eqn:W; [|discriminate].
    exists (denote rho t). exact (IH pred (t::env) plan rho out m p E H).
  - destruct (resolve_term env guard) as [t|] eqn:T; [|discriminate].
    destruct (normalize_control env a plan1) as [fa|] eqn:A; [|discriminate].
    destruct (normalize_control env b plan2) as [fb|] eqn:B; [|discriminate].
    inversion E; subst. rewrite (@resolve_term_sound guard env rho t T).
    cbn in H. destruct (Nat.eqb (denote rho t) 0); [eapply IHb|eapply IHa]; eauto.
Qed.

Definition assertion_goal pred f rho w := holds_in (formula_meaning pred rho [] f) w.
Definition consume_assertion pred cert check s f plan log (Q : continuation) :=
  let '(s1,log1) := addcheck s 0 (assertion_goal pred f) log in
  match normalize_control [] f plan with
  | None => (false,log1)
  | Some chosen => consume_control_cps pred cert check s1 chosen log1 Q end.
Theorem consume_assertion_keeps_log pred cert check s f plan log Q :
  preserves_log Q -> forall v, In v log -> In v (snd (consume_assertion pred cert check s f plan log Q)).
Proof.
  intros Keep v Hin; unfold consume_assertion; cbn [addcheck].
  destruct (normalize_control [] f plan).
  - apply consume_control_cps_keeps_log; auto; cbn; auto.
  - cbn; auto.
Qed.

Theorem consume_assertion_sound pred nl rho cert check s w f plan log Q final :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w ->
  heap_wf (freeze s) -> preserves_log Q ->
  consume_assertion pred cert check s f plan log Q = (true,final) -> log_valid pred nl final ->
  exists pc out local_log after_log,
    subperm pc (wperm w) /\ formula_meaning pred rho [] f (wmem w) pc /\
    symbolic_models pred rho (freeze out) (transfer w pc) /\
    Q out local_log = (true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Policy Model Wf Keep Run Valid; unfold consume_assertion in Run; cbn [addcheck] in Run.
  destruct (normalize_control [] f plan) as [chosen|] eqn:Choice; [|discriminate].
  destruct (@consume_control_sound pred nl rho cert check
    (State (freeze s) (HVC 0 (freeze s) (assertion_goal pred f)::vcs s)) w chosen
    (HVC 0 (freeze s) (assertion_goal pred f)::log) Q final Sound Policy Model Wf Keep Run Valid)
    as [pc [out [local_log [after_log [Sub [Chosen [Frame [K [Vl Va]]]]]]]]].
  exists pc,out,local_log,after_log; split; [exact Sub|]. split.
  - exact (@normalize_control_sound f pred [] plan rho chosen (wmem w) pc Choice Chosen).
  - tauto.
Qed.

Theorem consume_assertion_sound_wf pred nl rho cert check s w f plan log Q final :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w ->
  heap_wf (freeze s) -> preserves_log Q ->
  consume_assertion pred cert check s f plan log Q = (true,final) -> log_valid pred nl final ->
  exists pc out local_log after_log,
    subperm pc (wperm w) /\ formula_meaning pred rho [] f (wmem w) pc /\
    symbolic_models pred rho (freeze out) (transfer w pc) /\
    heap_wf (freeze out) /\ Q out local_log = (true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Policy Model Wf Keep Run Valid; unfold consume_assertion in Run; cbn [addcheck] in Run.
  destruct (normalize_control [] f plan) as [chosen|] eqn:Choice; [|discriminate].
  destruct (@consume_control_sound_wf pred nl rho cert check
    (State (freeze s) (HVC 0 (freeze s) (assertion_goal pred f)::vcs s)) w chosen
    (HVC 0 (freeze s) (assertion_goal pred f)::log) Q final Sound Policy Model Wf Keep Run Valid)
    as [pc [out [local_log [after_log [Sub [Chosen [Frame [Wfo [K [Vl Va]]]]]]]]]].
  exists pc,out,local_log,after_log; split; [exact Sub|]. split.
  - exact (@normalize_control_sound f pred [] plan rho chosen (wmem w) pc Choice Chosen).
  - tauto.
Qed.
