From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage
 MemoryFrame WriteCPS WriteBounds TaggedHeapPartition BorrowedAccessWrite.
From HybridQCP Require Import BorrowedAccessBounds BorrowedSlotSearch BorrowedAutomaticExposure BorrowedWriteTags BorrowedWriteCPS BorrowedWriteBounds.
Import ListNotations.
Set Implicit Arguments.
Definition write_prepared_owned_slot fuel pred check table upd code before tags s event start log
 (Q:tagged_resources->nat->continuation) :=
 prepare_owned_storage fuel check table(Cell(write_address event)(write_type event)None)tags s start log
 (fun next out_tags out index ll=>write_tagged_slot_cps pred check upd code before index out_tags out event ll
   (fun written=>Q written next)).
Lemma write_prepared_owned_slot_keeps fuel pred check table upd code before tags s event start log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(write_prepared_owned_slot fuel pred check table upd code before tags s event start log Q)).
Proof.
 intros Keep; apply prepare_owned_storage_keeps; intros next out_tags out index ll v Member.
 apply write_tagged_slot_keeps; [intros; apply Keep|exact Member].
Qed.
Theorem write_prepared_owned_slot_sound fuel check actual_check table nl demand checker upd code :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args start,length args=read_predicate_arity(table id) ->below start(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))start) ->
 write_updater_sound(recursive_read_predicates check table nl)nl upd ->write_updater_scoped upd ->
 forall rho before s w start owned borrowed tags event log Q final,
 models(recursive_read_predicates check table nl)nl rho before w ->models(recursive_read_predicates check table nl)nl rho s w ->
 heap_wf(freeze s) ->bounded_state start before ->bounded_state start s ->
 below start(term_vars(write_address event)) ->below start(term_vars(write_value event)) ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates check table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 write_prepared_owned_slot fuel(recursive_read_predicates check table nl)actual_check table upd code before tags s event start log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho' next out after out_tags ll lf,
 agrees_below start rho rho' /\start<=next /\
 concrete_write w(denote rho(write_address event))(write_type event)(denote rho(write_value event))after /\
 models(recursive_read_predicates check table nl)nl rho' out after /\heap_wf(freeze out) /\bounded_state next out /\
 tagged_access_model(recursive_read_predicates check table nl)rho' after out_tags owned borrowed /\below next(access_vars out_tags) /\
 Q out_tags next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage Update Scope rho before s w start owned borrowed tags event log Q final
 Before Model Wf Bbefore Bound Address Value Shape Access Keep Run Valid.
 unfold write_prepared_owned_slot in Run.
 set(K:=fun next out_tags out index ll=>write_tagged_slot_cps(recursive_read_predicates check table nl)actual_check upd code before index out_tags out event ll(fun written=>Q written next))in *.
 assert(forall next out_tags out index ll v,In v ll ->In v(snd(K next out_tags out index ll)))as KKeep.
 { intros; unfold K; eapply write_tagged_slot_keeps; [intros; apply Keep|eassumption]. }
 destruct(@prepare_owned_storage_sound fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho s w start owned borrowed tags(Cell(write_address event)(write_type event)None)log K final Model Wf Bound Shape Access KKeep Run Valid)
 as(rho' & next & exposed & exposed_tags & index & logs & done & Agree & Le & Bex & Mex & Wex & Sex & Aex & Tex & Found & Step & Vl & Vf).
 assert(models(recursive_read_predicates check table nl)nl rho' before w)as Before'.
 { apply(@snapshot_agree _ _ rho rho'(freeze before)w(bounded_agreement Bbefore Agree)); exact Before. }
 assert(bounded_state next before)as Bbefore' by(eapply below_mono; eassumption).
 assert(below next(term_vars(write_address event)))as Address' by(eapply below_mono; eassumption).
 assert(below next(term_vars(write_value event)))as Value' by(eapply below_mono; eassumption).
 (* Selection is computational. Successful write CPS itself rules out all non-owned/non-storage cases. *)
 unfold K in Step.
 destruct(nth_error exposed_tags index)as[[tag r]|]eqn:Selected.
 2:{ unfold write_tagged_slot_cps in Step; rewrite Selected in Step; discriminate. }
 destruct tag.
 2:{ unfold write_tagged_slot_cps in Step; rewrite Selected in Step; discriminate. }
 destruct r as[[old_address T content]|id args].
 2:{ unfold write_tagged_slot_cps in Step; rewrite Selected in Step; discriminate. }
 destruct(@write_tagged_slot_sound_bounded(recursive_read_predicates check table nl)nl rho' actual_check upd code before index exposed_tags exposed w event next logs
 (fun written=>Q written next)done old_address T content owned borrowed ActualSound
 (@recursive_read_predicates_local check table nl Local)Update Scope Before' Mex Wex Bbefore' Bex Address' Value' Aex Selected
 (fun written=>Keep written next)Step Vf)
 as(out & after & ll & Write & Mout & Wout & Bout & Aout & End & ValidLog).
 exists rho',next,out,after,(written_access_tags index exposed_tags(write_address event)(write_type event)(write_value event)),ll,done.
 split; [exact Agree|]. split; [exact Le|]. split.
 - rewrite(@term_below_agree start rho rho'(write_address event)Address Agree),
   (@term_below_agree start rho rho'(write_value event)Value Agree)in Write; exact Write.
 - split; [exact Mout|]. split; [exact Wout|]. split; [exact Bout|]. split; [exact Aout|].
   split; [apply written_access_bounded; assumption|]. split; [exact End|]. split; assumption.
Qed.
