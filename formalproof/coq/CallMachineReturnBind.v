From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState TemplateCall CallPrefixSafety.
Import ListNotations.
Set Implicit Arguments.
Inductive return_bind_step(M:call_machine)(finish:nat->world->nat->world->Prop) :
 (call_configuration M+(nat*world))->(call_configuration M+(nat*world))->Prop :=
 | RB_internal c next :call_outcome M c=None ->call_transition M c next ->return_bind_step M finish(inl c)(inl next)
 | RB_finish c value middle result after :call_outcome M c=Some(value,middle) ->finish value middle result after ->
   return_bind_step M finish(inl c)(inr(result,after)).
Definition return_bind_machine M finish :call_machine :=
 @CallMachine(call_configuration M+(nat*world))(fun fn args before=>inl(call_initial M fn args before))
 (return_bind_step M finish)(fun c=>match c with inl _=>None|inr result=>Some result end).
Definition return_bind_reachable M finish fn args before(c:call_configuration M+(nat*world)) :=match c with
 |inl running=>exists n,call_prefix M n(call_initial M fn args before)running
 |inr(result,after)=>exists value middle,machine_returns M fn args before value middle /\finish value middle result after end.
Lemma return_bind_prefix_reachable M finish fn args before n reached :
 call_prefix(return_bind_machine M finish)n(call_initial(return_bind_machine M finish)fn args before)reached ->
 return_bind_reachable M finish fn args before reached.
Proof.
 intro Prefix; eapply call_prefix_invariant; [| |exact Prefix].
 - exists 0; constructor.
 - intros c next Reach Pending Step; inversion Step; subst; cbn in Reach|-*.
   + destruct Reach as[k First]; exists(k+1); eapply call_prefix_compose; [exact First|].
     econstructor; [eassumption|eassumption|constructor].
   + destruct Reach as[k First]; exists value,middle; split; [exists k,c0; auto|assumption].
Qed.
Theorem return_bind_machine_safe M finish fn args before :machine_call_safe M fn args before ->
 (forall value middle,machine_returns M fn args before value middle ->exists result after,finish value middle result after) ->
 machine_call_safe(return_bind_machine M finish)fn args before.
Proof.
 intros Safe Finish n reached Prefix; pose proof(return_bind_prefix_reachable Prefix)as Reach.
 destruct reached as[c|[result after]]; [|left; exists result,after; reflexivity].
 right; split; [reflexivity|]. destruct Reach as[k First].
 destruct(Safe k c First)as[[value[middle Returned]]|[Pending[next Step]]].
 - destruct(Finish value middle ltac:(exists k,c; auto))as[result[after Done]].
   exists(inr(result,after)); eapply RB_finish; eassumption.
 - exists(inl next); apply RB_internal; assumption.
Qed.
Theorem return_bind_returns_sound M finish fn args before result after :
 machine_returns(return_bind_machine M finish)fn args before result after ->
 exists value middle,machine_returns M fn args before value middle /\finish value middle result after.
Proof.
 intros(n & reached & Prefix & Returned); pose proof(return_bind_prefix_reachable Prefix)as Reach.
 destruct reached as[c|[r w]]; [discriminate|]. inversion Returned; subst; exact Reach.
Qed.
Lemma return_bind_lifts_prefix M finish n initial reached :call_prefix M n initial reached ->
 call_prefix(return_bind_machine M finish)n(inl initial)(inl reached).
Proof.
 intro Prefix; induction Prefix; [constructor|].
 econstructor; [reflexivity|apply RB_internal; eassumption|exact IHPrefix].
Qed.
Theorem return_bind_returns_complete M finish fn args before value middle result after :
 machine_returns M fn args before value middle ->finish value middle result after ->
 machine_returns(return_bind_machine M finish)fn args before result after.
Proof.
 intros(n & reached & Prefix & Returned)Finish; exists(n+1),(inr(result,after)); split; [|reflexivity].
 eapply call_prefix_compose; [apply return_bind_lifts_prefix; exact Prefix|].
 econstructor; [reflexivity|eapply RB_finish; eassumption|constructor].
Qed.
