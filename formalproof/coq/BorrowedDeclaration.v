From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 MemoryFrame WriteCPS WriteBounds FreshCall ProgramExec DeclarationCPS TaggedHeapPartition BorrowedAccessWrite BorrowedAccessScope BorrowedAccessBounds.
Import ListNotations.
Set Implicit Arguments.
Definition declaration_tagged_cps upd code loc tags s x T n log(Q:tagged_resources->nat->continuation) :=
 declaration_cps upd code loc s x T n log(Q(declare_access_tag tags(Sym n)T)).
Lemma declaration_tagged_keeps upd code loc tags s x T n log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(declaration_tagged_cps upd code loc tags s x T n log Q)).
Proof. intros Keep; apply declaration_keeps_log,Keep. Qed.
Theorem declaration_tagged_sound pred nl rho upd code loc tags s w x T n log Q final a after owned borrowed :
 predicates_local pred ->declaration_updater_sound pred nl upd ->declaration_updater_scoped upd ->
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->map snd tags=h(freeze s) ->
 tagged_access_model pred rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 declaration_tagged_cps upd code loc tags s x T n log Q=(true,final) ->log_valid pred nl final ->
 concrete_declare w x T a after ->
 exists rho' out,
 agrees_below n rho rho' /\denote rho'(Sym n)=a /\
 models pred nl rho' out after /\heap_wf(freeze out) /\bounded_state(S n)out /\
 map snd(declare_access_tag tags(Sym n)T)=h(freeze out) /\
 tagged_access_model pred rho' after(declare_access_tag tags(Sym n)T)(union_perm(fun z=>z=a)owned)borrowed /\
 below(S n)(access_vars(declare_access_tag tags(Sym n)T)) /\
 Q(declare_access_tag tags(Sym n)T)(S n)out log=(true,final) /\log_valid pred nl log.
Proof.
 intros Local Update Scoped Model Wf Bound Shape Access Keep Run Valid Actual.
 inversion Actual; subst after.
 set(rho':=assign_symbol rho n a).
 assert(agrees_below n rho rho')as Agree by(apply fresh_return_agrees).
 assert(rho' n=a)as Addr by(apply fresh_return_value).
 assert(models pred nl rho' s w)as Before.
 { apply fresh_preserves_full_snapshot; [apply below_no_self,Bound|exact Model]. }
 assert(tagged_access_model pred rho' w tags owned borrowed)as Access'.
 { eapply tagged_access_agrees; [unfold access_vars; rewrite Shape; apply bound_h,Bound|exact Agree|exact Access]. }
 assert(symbolic_models pred rho'(freeze(declare_symbolic s x T n))(allocated_world w x T a))as Produced.
 { eapply declaration_symbolic_sound; eauto. }
 set(out:=update_declaration upd code s(DeclarationEvent loc x T(Sym n))(declare_symbolic s x T n)).
 assert(models pred nl rho' out(allocated_world w x T a))as New.
 { apply reattach_updated_nl; [exact Produced|]. eapply Update; [exact Before| |exact Produced].
   cbn; rewrite Addr; exact Actual. }
 assert(bounded_state(S n)out)as Bout.
 { apply update_declaration_bounded; [exact Scoped|exact(@below_mono n(S n)_(Nat.le_succ_diag_r n)Bound)|apply declare_symbolic_bounded,Bound|intros z[<-|[]]; lia]. }
 assert(map snd(declare_access_tag tags(Sym n)T)=h(freeze out))as ShapeOut.
 { cbn; rewrite Shape; reflexivity. }
 exists rho',out; split; [exact Agree|]. split; [exact Addr|]. split; [exact New|].
 split; [apply declare_symbolic_wf,Wf|]. split; [exact Bout|]. split; [exact ShapeOut|]. split.
 - eapply borrowed_declaration_access; [exact Local|exact Access'|exact Actual|exact Addr].
 - split; [unfold access_vars; rewrite ShapeOut; apply bound_h,Bout|]. split; [exact Run|].
   eapply valid_sublog; [|exact Valid]. intros vc Member.
   pose proof(@declaration_tagged_keeps upd code loc tags s x T n log Q Keep vc Member)as Kept; rewrite Run in Kept; exact Kept.
Qed.
