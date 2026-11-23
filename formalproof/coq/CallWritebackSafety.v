From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState TemplateCall MemoryFrame.
From HybridQCP Require Import CallPrefixSafety.
Import ListNotations.
Set Implicit Arguments.

Inductive writeback_step(M:call_machine)(address T:nat) :
 (call_configuration M+world)->(call_configuration M+world)->Prop :=
 | WB_internal c next :call_outcome M c=None ->call_transition M c next ->
   writeback_step M address T(inl c)(inl next)
 | WB_return c value middle written :call_outcome M c=Some(value,middle) ->
   concrete_write middle address T value written ->writeback_step M address T(inl c)(inr written).
Definition writeback_machine M address T :call_machine :=
 @CallMachine(call_configuration M+world)
   (fun fn args before=>inl(call_initial M fn args before))
   (writeback_step M address T)
   (fun c=>match c with inl _=>None|inr after=>Some(0,after)end).
Definition writeback_reachable M fn args before address T(c:call_configuration M+world) :=match c with
 |inl running=>exists n,call_prefix M n(call_initial M fn args before)running
 |inr written=>exists value middle,machine_returns M fn args before value middle /\concrete_write middle address T value written end.

Lemma writeback_prefix_reachable M fn args before address T n reached :
 call_prefix(writeback_machine M address T)n(call_initial(writeback_machine M address T)fn args before)reached ->
 writeback_reachable M fn args before address T reached.
Proof.
 intro Prefix; eapply call_prefix_invariant; [| |exact Prefix].
 - exists 0; constructor.
 - intros c next Reach Pending Step; inversion Step; subst; cbn in Reach|-*.
   + destruct Reach as[k Prefix0]; exists(k+1).
     eapply call_prefix_compose; [exact Prefix0|]. econstructor; [eassumption|eassumption|constructor].
   + destruct Reach as[k Prefix0]; exists value,middle; split; [exists k,c0; auto|assumption].
Qed.

Theorem writeback_machine_safe M fn args before address T :
 machine_call_safe M fn args before ->
 (forall value middle,machine_returns M fn args before value middle ->exists written,concrete_write middle address T value written) ->
 machine_call_safe(writeback_machine M address T)fn args before.
Proof.
 intros Safe Writes n reached Prefix.
 pose proof(writeback_prefix_reachable Prefix)as Reach.
 destruct reached as[c|written]; [|left; exists 0,written; reflexivity].
 right; split; [reflexivity|]. destruct Reach as[k Prefix0].
 destruct(Safe k c Prefix0)as[[value[middle Returned]]|[Pending[next Step]]].
 - destruct(Writes value middle ltac:(exists k,c; auto))as[written Write].
   exists(inr written); eapply WB_return; eassumption.
 - exists(inl next); apply WB_internal; assumption.
Qed.

Theorem writeback_returns_sound M fn args before address T result written :
 machine_returns(writeback_machine M address T)fn args before result written ->
 result=0 /\exists value middle,machine_returns M fn args before value middle /\concrete_write middle address T value written.
Proof.
 intros(n & reached & Prefix & Returned).
 pose proof(writeback_prefix_reachable Prefix)as Reach.
 destruct reached; [discriminate|]. inversion Returned; subst; auto.
Qed.

Lemma writeback_lifts_prefix M address T n initial reached :
 call_prefix M n initial reached ->
 call_prefix(writeback_machine M address T)n(inl initial)(inl reached).
Proof.
 intro Prefix; induction Prefix; [constructor|].
 econstructor; [reflexivity|apply WB_internal; eassumption|exact IHPrefix].
Qed.
Theorem writeback_returns_complete M fn args before address T value middle written :
 machine_returns M fn args before value middle ->concrete_write middle address T value written ->
 machine_returns(writeback_machine M address T)fn args before 0 written.
Proof.
 intros(n & reached & Prefix & Returned)Write.
 exists(n+1),(inr written); split; [|reflexivity].
 eapply call_prefix_compose; [apply writeback_lifts_prefix; exact Prefix|].
 econstructor; [reflexivity|eapply WB_return; eassumption|constructor].
Qed.

Theorem spinning_writeback_safe_without_return fn args before address T :
 machine_call_safe(writeback_machine spinning_call_machine address T)fn args before /\
 forall value after,~machine_returns(writeback_machine spinning_call_machine address T)fn args before value after.
Proof.
 split.
 - apply writeback_machine_safe; [apply spinning_call_machine_safe|].
   intros value middle Run; exfalso; exact(spinning_call_has_no_return Run).
 - intros value after Run; destruct(writeback_returns_sound Run)as[Zero[v[middle[Returned Write]]]].
   exact(spinning_call_has_no_return Returned).
Qed.
