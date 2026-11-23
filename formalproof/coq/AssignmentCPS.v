From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume HeapWellFormed EvalWellFormed ProductionBinders MemoryFrame WriteCPS WriteBounds.
Import ListNotations.
Set Implicit Arguments.
Inductive lvalue := LocalLvalue (x : nat) | DerefLvalue (receiver : cexpr)
 | FieldLvalue (base:lvalue)(field:nat->nat)
 | IndexLvalue (base index:cexpr)(index_address:nat->nat->nat).
Fixpoint lvalue_vars l := match l with
 |LocalLvalue _=>[]|DerefLvalue e=>cexpr_vars e
 |FieldLvalue base _=>lvalue_vars base|IndexLvalue base index _=>cexpr_vars base++cexpr_vars index end.
Inductive addresses (rho : valuation) (w : world) : lvalue -> nat -> Prop :=
  | Address_local x a : wenv w x = Some a -> addresses rho w (LocalLvalue x) a
  | Address_deref e a : cevaluates rho w e a -> addresses rho w (DerefLvalue e) a
  | Address_field base field a :addresses rho w base a ->addresses rho w(FieldLvalue base field)(field a)
  | Address_index base index op a i :cevaluates rho w base a ->cevaluates rho w index i ->
    addresses rho w(IndexLvalue base index op)(op a i).
Fixpoint addr_cps check s l n log K := match l with
  | LocalLvalue x => match get_local x (gamma (freeze s)) with
      Some a => K (Answer s a n log) | None => (false,log) end
  | DerefLvalue e => ceval Executing check s e n log K
  | FieldLvalue base field=>addr_cps check s base n log(fun out=>K(return_unary field out))
  | IndexLvalue base index op=>ceval Executing check s base n log(fun a=>
    ceval Executing check(output_state a)index(next_symbol a)(output_log a)(fun b=>K(return_binary op a b)))end.
Lemma addr_keeps_log check s l n log K : kont_keeps_log K -> forall v,
  In v log -> In v (snd (addr_cps check s l n log K)).
Proof.
 revert s n log K; induction l as[x|e|base IH field|base index op]; intros s n log K Keep v Member; cbn.
 - destruct(get_local x(gamma(freeze s))); [apply Keep|]; exact Member.
 - apply ceval_keeps_log; assumption.
 - apply IH; [intros out u H; apply(Keep(return_unary field out)u H)|exact Member].
 - apply ceval_keeps_log; [|exact Member]. intros a u H; apply ceval_keeps_log; [|exact H].
   intros b t InLog; apply(Keep(return_binary op a b)t InLog).
Qed.
Theorem addr_sound pred nl rho check s w l n log K final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) ->
  bounded_state n s -> below n (lvalue_vars l) -> kont_keeps_log K ->
  addr_cps check s l n log K = (true,final) -> log_valid pred nl final ->
  exists rho' out local_final,
    agrees_below n rho rho' /\ n <= next_symbol out /\
    bounded_state (next_symbol out) (output_state out) /\
    below (next_symbol out) (term_vars (output_value out)) /\
    models pred nl rho' (output_state out) w /\ heap_wf (freeze (output_state out)) /\
    addresses rho w l (denote rho' (output_value out)) /\
    K out = (true,local_final) /\ log_valid pred nl local_final.
Proof.
 revert s n log K final; induction l as[x|receiver|base IH field|base index op];
 intros s n log K final Sound Model Wf Bs Bl Keep Run Valid; cbn in Run,Bl.
 - destruct(get_local x(gamma(freeze s)))as[a|]eqn:Get; [|discriminate].
   exists rho,(Answer s a n log),final; cbn. split; [intros y H; reflexivity|].
   split; [lia|]. split; [exact Bs|]. split; [eapply get_local_bounded; eauto|].
   split; [exact Model|]. split; [exact Wf|]. split; [|auto].
   constructor; eapply get_local_sound; [exact(proj1(proj2(proj2 Model)))|exact Get].
 - destruct(@ceval_sound_wf receiver pred nl rho Executing check s w n log K final
     Sound Model Wf Bs Bl ltac:(discriminate)Keep Run Valid)
     as(rho1 & out & done & Agree & Le & Bound & Value & Meaning & Wf1 & Eval & End & Good).
   exists rho1,out,done; split; [exact Agree|]. split; [exact Le|]. split; [exact Bound|].
   split; [exact Value|]. split; [exact Meaning|]. split; [exact Wf1|]. split; [constructor; exact Eval|auto].
 - destruct(IH s n log(fun out=>K(return_unary field out))final Sound Model Wf Bs Bl
     ltac:(intros out v H; apply(Keep(return_unary field out)v H))Run Valid)
     as(rho1 & out & done & Agree & Le & Bound & Value & Meaning & Wf1 & Addr & End & Good).
   exists rho1,(return_unary field out),done; split; [exact Agree|]. split; [exact Le|]. split; [exact Bound|].
   split; [exact Value|]. split; [exact Meaning|]. split; [exact Wf1|]. split; [constructor; exact Addr|auto].
 - apply below_app in Bl as[BaseVars IndexVars].
   set(Tail:=fun a=>ceval Executing check(output_state a)index(next_symbol a)(output_log a)(fun b=>K(return_binary op a b)))in *.
   assert(kont_keeps_log Tail)as TailKeep.
   { intros a v H; apply ceval_keeps_log; [intros b u Member; apply(Keep(return_binary op a b)u Member)|exact H]. }
   destruct(@ceval_sound_wf base pred nl rho Executing check s w n log Tail final
     Sound Model Wf Bs BaseVars ltac:(discriminate)TailKeep Run Valid)
     as(rho1 & a & logs & A1 & L1 & B1 & V1 & M1 & W1 & E1 & Step & Valid1).
   destruct(@ceval_sound_wf index pred nl rho1 Executing check(output_state a)w(next_symbol a)(output_log a)
     (fun b=>K(return_binary op a b))logs Sound M1 W1 B1(@below_mono n(next_symbol a)_ L1 IndexVars)
     ltac:(discriminate)ltac:(intros b v H; apply(Keep(return_binary op a b)v H))Step Valid1)
     as(rho2 & b & done & A2 & L2 & B2 & V2 & M2 & W2 & E2 & End & Good).
   exists rho2,(return_binary op a b),done; split.
   + intros z Lt; rewrite(A2 z ltac:(lia)); exact(A1 z Lt).
   + split; [cbn; lia|]. split; [exact B2|]. split.
     * apply below_app; split; [exact(@below_mono(next_symbol a)(next_symbol b)_ L2 V1)|exact V2].
     * split; [exact M2|]. split; [exact W2|]. split; [|auto].
       cbn; apply Address_index.
       -- rewrite(@term_below_agree(next_symbol a)rho1 rho2(output_value a)V1 A2); exact E1.
       -- eapply cevaluates_agree; [|exact E2]. intros z Member; symmetry.
          exact(bounded_agreement IndexVars A1 z Member).
Qed.

Definition exec_assignment pred check upd code loc s lhs rhs T n log (Q : nat -> continuation) :=
  addr_cps check s lhs n log (fun a =>
    ceval Executing check (output_state a) rhs (next_symbol a) (output_log a) (fun v =>
      write_cps pred check upd code s (output_state v)
        (WriteEvent loc (output_value a) T (output_value v)) (output_log v) (Q (next_symbol v)))).
Definition assignment_executes rho w lhs rhs T w' := exists a v,
  addresses rho w lhs a /\ cevaluates rho w rhs v /\ concrete_write w a T v w'.
Lemma exec_assignment_keeps_log pred check upd code loc s lhs rhs T n log Q :
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd (exec_assignment pred check upd code loc s lhs rhs T n log Q)).
Proof.
  intros Keep v H; apply addr_keeps_log; [|exact H]. intros a u Ha.
  apply ceval_keeps_log; [|exact Ha]. intros b z Hb; apply write_cps_keeps_log; auto.
Qed.
Theorem exec_assignment_sound pred nl rho check upd code loc s w lhs rhs T n log Q final :
  symcheck_sound check -> predicates_local pred -> write_updater_sound pred nl upd -> write_updater_scoped upd ->
  models pred nl rho s w -> heap_wf (freeze s) -> bounded_state n s ->
  below n (lvalue_vars lhs) -> below n (cexpr_vars rhs) -> (forall next, preserves_log (Q next)) ->
  exec_assignment pred check upd code loc s lhs rhs T n log Q = (true,final) -> log_valid pred nl final ->
  exists rho' next out w' local_log local_final,
    agrees_below n rho rho' /\ n <= next /\ assignment_executes rho w lhs rhs T w' /\
    models pred nl rho' out w' /\ heap_wf (freeze out) /\ bounded_state next out /\
    Q next out local_log = (true,local_final) /\ log_valid pred nl local_log /\ log_valid pred nl local_final.
Proof.
  intros Sound Local Update Scope Model Wf Bs Bl Br Keep Run Valid.
  unfold exec_assignment in Run.
  set (Ka := fun a : answer => ceval Executing check (output_state a) rhs (next_symbol a) (output_log a)
    (fun v => write_cps pred check upd code s (output_state v)
      (WriteEvent loc (output_value a) T (output_value v)) (output_log v) (Q (next_symbol v)))) in *.
  assert (kont_keeps_log Ka) as KaKeep.
  { intros a u H; apply ceval_keeps_log; [|exact H]. intros v z Hz; apply write_cps_keeps_log; auto. }
  destruct (@addr_sound pred nl rho check s w lhs n log Ka final Sound Model Wf Bs Bl KaKeep Run Valid)
    as [rho1 [a [afinal [A1 [L1 [Ba [Baddr [Ma [Wa [Address [RhsRun Va]]]]]]]]]]].
  unfold Ka in RhsRun.
  set (Kv := fun v : answer => write_cps pred check upd code s (output_state v)
    (WriteEvent loc (output_value a) T (output_value v)) (output_log v) (Q (next_symbol v))) in *.
  assert (kont_keeps_log Kv) as KvKeep by (intros v z Hz; apply write_cps_keeps_log; auto).
  destruct (@ceval_sound_wf rhs pred nl rho1 Executing check (output_state a) w (next_symbol a) (output_log a) Kv afinal
    Sound Ma Wa Ba (@below_mono n (next_symbol a) _ L1 Br) ltac:(discriminate) KvKeep RhsRun Va)
    as [rho2 [v [vfinal [A2 [L2 [Bv [Bvalue [Mv [Wv [Eval [WriteRun Vv]]]]]]]]]]].
  assert (agrees_below n rho rho2) as Agree.
  { intros x H; rewrite A2; [apply A1; exact H|lia]. }
  assert (models pred nl rho2 s w) as Before.
  { apply (@snapshot_agree pred nl rho rho2 (freeze s) w (bounded_agreement Bs Agree)); exact Model. }
  assert (bounded_state (next_symbol v) s) as Bbefore by (eapply below_mono with (n:=n); [lia|exact Bs]).
  unfold Kv in WriteRun.
  destruct (@write_cps_sound_bounded pred nl rho2 check upd code s (output_state v) w
    (WriteEvent loc (output_value a) T (output_value v)) (next_symbol v) (output_log v) (Q (next_symbol v)) vfinal
    Sound Local Update Scope Before Mv Wv Bbefore Bv (@below_mono (next_symbol a) (next_symbol v) _ L2 Baddr)
    Bvalue (Keep (next_symbol v)) WriteRun Vv)
    as [out [w' [local_log [Write [Mout [Wout [Bound [Member [K Vlocal]]]]]]]]].
  assert (denote rho2 (output_value a) = denote rho1 (output_value a)) as AddrEq.
  { symmetry; apply term_agree; exact (bounded_agreement Baddr A2). }
  assert (cevaluates rho w rhs (denote rho2 (output_value v))) as EvalOriginal.
  { eapply cevaluates_agree; [|exact Eval]. intros x H; apply A1,Br,H. }
  exists rho2,(next_symbol v),out,w',local_log,vfinal.
  split; [exact Agree|]. split; [lia|]. split.
  - exists (denote rho2 (output_value a)),(denote rho2 (output_value v)).
    split; [rewrite AddrEq; exact Address|]. split; assumption.
  - tauto.
Qed.
