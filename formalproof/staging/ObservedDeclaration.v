From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 MemoryFrame WriteCPS WriteBounds FreshCall ProgramExec DeclarationCPS TaggedHeapPartition BorrowedAccessWrite BorrowedAccessScope BorrowedAccessBounds.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedDeclaration BorrowedScopeFrame.
From HybridQCPWork Require Import ObservedReadPartition.
Theorem declaration_observed_sound pred nl rho upd code loc tags s w x T n log Q final a after owned borrowed :
 predicates_local pred ->declaration_updater_sound pred nl upd ->declaration_updater_scoped upd ->
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->map snd tags=h(freeze s) ->
 observed_access_model pred rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 declaration_tagged_cps upd code loc tags s x T n log Q=(true,final) ->log_valid pred nl final ->
 concrete_declare w x T a after ->
 exists rho' out,
 agrees_below n rho rho' /\denote rho'(Sym n)=a /\
 models pred nl rho' out after /\heap_wf(freeze out) /\bounded_state(S n)out /\
 map snd(declare_access_tag tags(Sym n)T)=h(freeze out) /\
 observed_access_model pred rho' after(declare_access_tag tags(Sym n)T)(union_perm(fun z=>z=a)owned)borrowed /\
 below(S n)(access_vars(declare_access_tag tags(Sym n)T)) /\
 Q(declare_access_tag tags(Sym n)T)(S n)out log=(true,final) /\log_valid pred nl log.
Proof.
 intros Local Update Scoped Model Wf Bound Shape[seen[Access[Apart Sub]]]Keep Run Valid Actual.
 destruct(@declaration_tagged_sound pred nl rho upd code loc tags s w x T n log Q final a after owned seen
 Local Update Scoped Model Wf Bound Shape Access Keep Run Valid Actual)
 as(rho' & out & Agree & Addr & Mout & Wout & Bout & Shout & Aout & Tout & End & Vl).
 exists rho',out; split; [exact Agree|]. split; [exact Addr|]. split; [exact Mout|]. split; [exact Wout|].
 split; [exact Bout|]. split; [exact Shout|]. split.
 - exists seen; split; [exact Aout|]. split.
   + intros z[Eq|Own]Private; [subst z|exact(Apart z Own Private)].
     inversion Actual; subst; destruct H as[Nonzero[Empty Fresh]]; apply Fresh,Sub,Private.
   + exact(proj2(borrowed_declaration_memory Actual Sub)).
 - split; [exact Tout|]. split; assumption.
Qed.
