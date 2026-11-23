From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage
 ScopeExitCPS TaggedHeapPartition BorrowedAccessWrite BorrowedAccessBounds BorrowedAutomaticExposure.
From HybridQCP Require Import BorrowedSearchedScope.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedPreparedScope BorrowedSlotSearch BorrowedWriteTags BorrowedScopeFrame.
From HybridQCPWork Require Import ObservedReadPartition.
Theorem leave_prepared_slot_owned_sound fuel canonical check table nl demand checker upd code loc bindings address T tags s start w rho log Q final saved owned borrowed :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args n,length args=read_predicate_arity(table id) ->below n(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))n) ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl upd ->leave_updater_scoped upd ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 below start(term_vars address) ->below start(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 leave_prepared_slot_cps fuel(recursive_read_predicates canonical table nl)check table upd code loc bindings address T tags s start log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho' next after out logs lf remaining out_tags,
 agrees_below start rho rho' /\start<=next /\concrete_leave w(denote rho address)T saved after /\
 models(recursive_read_predicates canonical table nl)nl rho' out after /\heap_wf(freeze out) /\bounded_state next out /\
 tagged_access_model(recursive_read_predicates canonical table nl)rho' after out_tags remaining borrowed /\
 (forall a,remaining a <->owned a /\a<>denote rho address) /\
 map snd out_tags=h(freeze out) /\below next(access_vars out_tags) /\
 Q out_tags next out logs=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl logs /\log_valid(recursive_read_predicates canonical table nl)nl lf /\owned(denote rho address).
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage Update Scoped Model Wf Bound Addr Bindings Env Shape Access Keep Run Valid.
 unfold leave_prepared_slot_cps in Run.
 set(K:=fun next out_tags out index ll=>leave_searched_slot_cps(recursive_read_predicates canonical table nl)check upd code loc bindings address T out_tags out ll(fun remaining=>Q remaining next))in *.
 assert(forall next out_tags out index ll v,In v ll ->In v(snd(K next out_tags out index ll)))as KKeep.
 { intros; unfold K; eapply leave_searched_slot_keeps; [intros; apply Keep|eassumption]. }
 destruct(@prepare_owned_storage_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho s w start owned borrowed tags(Cell address T None)log K final Model Wf Bound Shape Access KKeep Run Valid)
 as(rho' & next & exposed & exposed_tags & index & ll & lf & Agree & Le & Bex & Mex & Wex & Sex & Aex & Tex & Found & Step & Vl & Vf).
 assert(owned(denote rho' address))as OwnedAddress.
 { destruct(@owned_storage_search_sound rho' check(pi(freeze exposed))address T exposed_tags index Sound
 (proj1(proj2(proj2(proj2 Mex))))Found)as[old_address[content[Selected Alias]]].
 destruct(@selected_owned_storage_frame(recursive_read_predicates canonical table nl)rho' exposed_tags(wmem w)owned index old_address T content(proj1 Aex)Selected)
 as(cell & remaining & Cell & Rest & Apart & Join & Own).
 apply Join; left; apply Own; exact Alias. }
 assert(env_matches rho' bindings saved)as Env'.
 { apply Forall_forall; intros[x t]Member; apply Forall_forall with(x:=(x,t))in Env; [|exact Member].
   cbn in Env|-*; rewrite(@term_below_agree start rho rho' t ltac:(intros z Z; apply Bindings,in_flat_map; exists(x,t); auto)Agree); exact Env. }
 unfold K in Step.
 destruct(@leave_searched_slot_sound(recursive_read_predicates canonical table nl)nl rho' check upd code loc bindings address T exposed_tags exposed w ll
 (fun remaining=>Q remaining next)lf saved next owned borrowed Sound(@recursive_read_predicates_local canonical table nl Local)Update Scoped
 Mex Wex Bex(@below_mono start next _ Le Bindings)Env' Sex Aex(fun remaining=>Keep remaining next)Step Vf)
 as(after & out & logs & remaining & out_tags & Leave & Mout & Wout & Bout & Aout & Remaining & ShapeOut & TagsBound & End & Vlogs).
 rewrite(@term_below_agree start rho rho' address Addr Agree)in Leave,Remaining.
 exists rho',next,after,out,logs,lf,remaining,out_tags; split; [exact Agree|]. split; [exact Le|].
 split; [exact Leave|]. split; [exact Mout|]. split; [exact Wout|]. split; [exact Bout|]. split; [exact Aout|].
 split; [exact Remaining|]. split; [exact ShapeOut|]. split; [exact TagsBound|]. split; [exact End|]. split; [exact Vlogs|]. split; [exact Vf|]. rewrite <-(@term_below_agree start rho rho' address Addr Agree); exact OwnedAddress.
Qed.

Theorem leave_observed_slot_sound fuel canonical check table nl demand checker upd code loc bindings address T tags s start w rho log Q final saved owned borrowed :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args n,length args=read_predicate_arity(table id) ->below n(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))n) ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl upd ->leave_updater_scoped upd ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 below start(term_vars address) ->below start(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 leave_prepared_slot_cps fuel(recursive_read_predicates canonical table nl)check table upd code loc bindings address T tags s start log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho' next after out logs lf remaining out_tags,
 agrees_below start rho rho' /\start<=next /\concrete_leave w(denote rho address)T saved after /\
 models(recursive_read_predicates canonical table nl)nl rho' out after /\heap_wf(freeze out) /\bounded_state next out /\
 observed_access_model(recursive_read_predicates canonical table nl)rho' after out_tags remaining borrowed /\
 (forall a,remaining a <->owned a /\a<>denote rho address) /\
 map snd out_tags=h(freeze out) /\below next(access_vars out_tags) /\
 Q out_tags next out logs=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl logs /\log_valid(recursive_read_predicates canonical table nl)nl lf /\borrowed_memory_effect w borrowed after /\wenv after=saved.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage Update Scoped Model Wf Bound Addr Bindings Env Shape[seen[Access[Apart Sub]]]Keep Run Valid.
 destruct(@leave_prepared_slot_owned_sound fuel canonical check table nl demand checker upd code loc bindings address T tags s start w rho log Q final saved owned seen
 Checker Canonical Sound Local Demand Accepted Coverage Update Scoped Model Wf Bound Addr Bindings Env Shape Access Keep Run Valid)
 as(rho' & next & after & out & logs & lf & remaining & out_tags & Agree & Le & Leave & M & W & B & Ac & Rem & Sh & Tb & End & Vl & Vf & Own).
 assert(subperm borrowed(wperm after))as AfterSub.
 { inversion Leave; subst; intros x Private; split; [apply Sub,Private|].
   intro Eq; subst x; exact(Apart _ Own Private). }
 exists rho',next,after,out,logs,lf,remaining,out_tags; split; [exact Agree|]. split; [exact Le|]. split; [exact Leave|].
 split; [exact M|]. split; [exact W|]. split; [exact B|]. split.
 - exists seen; split; [exact Ac|]. split; [intros x Remaining; apply Apart,(proj1(Rem x)),Remaining|exact AfterSub].
 - split; [exact Rem|]. split; [exact Sh|]. split; [exact Tb|]. split; [exact End|]. split; [exact Vl|]. split; [exact Vf|]. split.
   + eapply borrowed_leave_memory; eassumption.
   + inversion Leave; reflexivity.
Qed.
