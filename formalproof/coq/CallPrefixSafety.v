From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState TemplateCall.
Import ListNotations.
Set Implicit Arguments.

(* A call may take arbitrarily many internal steps. Return relations alone
   cannot distinguish such a computation from a stuck computation. *)
Record call_machine := CallMachine {
 call_configuration : Type;
 call_initial : nat -> list nat -> world -> call_configuration;
 call_transition : call_configuration -> call_configuration -> Prop;
 call_outcome : call_configuration -> option(nat * world)
}.
Inductive call_prefix (M:call_machine) : nat -> call_configuration M -> call_configuration M -> Prop :=
 | CP_zero c : call_prefix M 0 c c
 | CP_step n c next last : call_outcome M c=None ->call_transition M c next ->
   call_prefix M n next last ->call_prefix M(S n)c last.
Definition call_machine_safe M initial :=forall n reached,call_prefix M n initial reached ->
 (exists value after,call_outcome M reached=Some(value,after)) \/
 (call_outcome M reached=None /\exists next,call_transition M reached next).
Definition machine_call_safe M fn args before :=call_machine_safe M(call_initial M fn args before).
Definition machine_returns M :function_semantics :=fun fn args before value after=>
 exists n reached,call_prefix M n(call_initial M fn args before)reached /\call_outcome M reached=Some(value,after).

Lemma call_prefix_compose M n a b :call_prefix M n a b ->
 forall m c,call_prefix M m b c ->call_prefix M(n+m)a c.
Proof.
 intro Prefix; induction Prefix; intros m c' Next; cbn; [exact Next|].
 econstructor; eauto.
Qed.
Lemma call_machine_safe_after_prefix M initial n reached :
 call_machine_safe M initial ->call_prefix M n initial reached ->call_machine_safe M reached.
Proof.
 intros Safe Prefix m last Tail; apply(Safe(n+m)last).
 eapply call_prefix_compose; eassumption.
Qed.
Lemma machine_call_safe_progress M fn args before n reached :
 machine_call_safe M fn args before ->call_prefix M n(call_initial M fn args before)reached ->
 call_outcome M reached=None ->exists next,call_transition M reached next.
Proof.
 intros Safe Prefix Pending; destruct(Safe n reached Prefix)as[[v[w Returned]]|[_ Next]];
 [rewrite Pending in Returned; discriminate|exact Next].
Qed.

Definition spinning_call_machine :call_machine :=
 @CallMachine nat(fun _ _ _=>0)(fun c next=>next=S c)(fun _=>None).
Definition stuck_call_machine :call_machine :=
 @CallMachine nat(fun _ _ _=>0)(fun _ _=>False)(fun _=>None).
Theorem spinning_call_machine_safe fn args before :machine_call_safe spinning_call_machine fn args before.
Proof. intros n reached Prefix; right; split; [reflexivity|exists(S reached); reflexivity]. Qed.
Theorem stuck_call_machine_unsafe fn args before :~machine_call_safe stuck_call_machine fn args before.
Proof.
 intro Safe; destruct(Safe 0 0(CP_zero stuck_call_machine 0))as[[value[after Bad]]|[_ [next Bad]]];
 [discriminate|exact Bad].
Qed.
Theorem spinning_call_has_no_return fn args before value after :
 ~machine_returns spinning_call_machine fn args before value after.
Proof. intros(n & reached & Prefix & Bad); discriminate. Qed.
Theorem stuck_call_has_no_return fn args before value after :
 ~machine_returns stuck_call_machine fn args before value after.
Proof. intros(n & reached & Prefix & Bad); discriminate. Qed.
Theorem return_relations_do_not_determine_safety fn args before :
 (forall value after,machine_returns spinning_call_machine fn args before value after <->
   machine_returns stuck_call_machine fn args before value after) /\
 machine_call_safe spinning_call_machine fn args before /\~machine_call_safe stuck_call_machine fn args before.
Proof.
 split; [intros value after; split; intro Run; exfalso;
   [exact(spinning_call_has_no_return Run)|exact(stuck_call_has_no_return Run)]|].
 split; [apply spinning_call_machine_safe|apply stuck_call_machine_unsafe].
Qed.

Lemma call_prefix_invariant M(P:call_configuration M->Prop) n initial reached :
 P initial ->(forall c next,P c ->call_outcome M c=None ->call_transition M c next ->P next) ->
 call_prefix M n initial reached ->P reached.
Proof.
 intros Initial Preserve Prefix; induction Prefix; [exact Initial|].
 apply IHPrefix; eapply Preserve; eassumption.
Qed.
