From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState TemplateCall CallPrefixSafety.
Import ListNotations.
Set Implicit Arguments.
Section Entry.
Context {I C:Type}.
Variable prepare:nat->list nat->world->I->world->Prop.
Variable start:I->nat->list nat->world->C.
Variable step:I->C->C->Prop.
Variable outcome:I->C->option(nat*world).
Definition entry_body_machine i := @CallMachine C(start i)(step i)(outcome i).
Inductive entry_bind_step :((nat*list nat)*world+I*C)->((nat*list nat)*world+I*C)->Prop :=
 | EB_prepare fn args before i entry :prepare fn args before i entry ->
   entry_bind_step(inl((fn,args),before))(inr(i,start i fn args entry))
 | EB_internal i c next :outcome i c=None ->step i c next ->entry_bind_step(inr(i,c))(inr(i,next)).
Definition entry_bind_machine :=@CallMachine((nat*list nat)*world+I*C)
 (fun fn args before=>inl((fn,args),before))entry_bind_step
 (fun c=>match c with inl _=>None|inr(i,c)=>outcome i c end).
Definition entry_bind_reachable fn args before c :=match c with
 |inl input=>input=((fn,args),before)
 |inr(i,running)=>exists entry n,prepare fn args before i entry /\
   call_prefix(entry_body_machine i)n(start i fn args entry)running end.
Lemma entry_bind_prefix_reachable fn args before n reached :
 call_prefix entry_bind_machine n(call_initial entry_bind_machine fn args before)reached ->
 entry_bind_reachable fn args before reached.
Proof.
 intro Prefix; eapply (@call_prefix_invariant entry_bind_machine (entry_bind_reachable fn args before) n (call_initial entry_bind_machine fn args before) reached); [reflexivity| |exact Prefix].
 intros c next Reach Pending Step; inversion Step; subst; cbn in Reach|-*.
 - inversion Reach; subst. exists entry,0; split; [assumption|constructor].
 - destruct Reach as[entry[k[Prepared First]]]. exists entry,(k+1); split; [exact Prepared|].
   eapply call_prefix_compose; [exact First|]. econstructor; [eassumption|eassumption|constructor].
Qed.
Theorem entry_bind_machine_safe fn args before :
 (exists i entry,prepare fn args before i entry) ->
 (forall i entry,prepare fn args before i entry ->machine_call_safe(entry_body_machine i)fn args entry) ->
 machine_call_safe entry_bind_machine fn args before.
Proof.
 intros Progress Safe n reached Prefix; pose proof(entry_bind_prefix_reachable Prefix)as Reach.
 destruct reached as[[[fn' args'] w]|[i c]]; cbn in Reach|-*.
 - inversion Reach; subst. right; split; [reflexivity|]. destruct Progress as[j[entry Prepared]].
   exists(inr(j,start j fn args entry)); constructor; exact Prepared.
 - destruct Reach as[entry[k[Prepared First]]]. destruct(Safe i entry Prepared k c First)as[Done|[Pending[next Step]]].
   + exact(or_introl Done).
   + right; split; [exact Pending|]. exists(inr(i,next)); constructor; assumption.
Qed.
Theorem entry_bind_returns_sound fn args before value after :
 machine_returns entry_bind_machine fn args before value after ->
 exists i entry,prepare fn args before i entry /\machine_returns(entry_body_machine i)fn args entry value after.
Proof.
 intros(n & reached & Prefix & Returned); pose proof(entry_bind_prefix_reachable Prefix)as Reach.
 destruct reached as[input|[i c]]; [discriminate|]. destruct Reach as[entry[k[Prepared First]]].
 exists i,entry; split; [exact Prepared|]. exists k,c; split; assumption.
Qed.
Lemma entry_bind_lifts_prefix i n initial reached :call_prefix(entry_body_machine i)n initial reached ->
 call_prefix entry_bind_machine n(inr(i,initial))(inr(i,reached)).
Proof.
 intro Prefix; induction Prefix; [constructor|]. econstructor; [exact H|constructor; eassumption|exact IHPrefix].
Qed.
Theorem entry_bind_returns_complete fn args before i entry value after :
 prepare fn args before i entry ->machine_returns(entry_body_machine i)fn args entry value after ->
 machine_returns entry_bind_machine fn args before value after.
Proof.
 intros Prepared(n & reached & Prefix & Returned). exists(S n),(inr(i,reached)); split; [|exact Returned].
 econstructor; [reflexivity|constructor; exact Prepared|apply entry_bind_lifts_prefix; exact Prefix].
Qed.
Theorem entry_bind_returns_iff fn args before value after :
 machine_returns entry_bind_machine fn args before value after <->
 exists i entry,prepare fn args before i entry /\machine_returns(entry_body_machine i)fn args entry value after.
Proof.
 split; [apply entry_bind_returns_sound|]. intros(i & entry & Prepared & Returned).
 eapply entry_bind_returns_complete; eassumption.
Qed.
End Entry.
