From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage
 ScopeExitCPS TaggedHeapPartition BorrowedAccessWrite BorrowedAccessBounds BorrowedAutomaticExposure.
From HybridQCP Require Import BorrowedSearchedScope.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedPreparedScope BorrowedDeclaration BorrowedAccessScope DeclarationCPS LexicalStack BorrowedProgram HybridCallBoundary.
From HybridQCP Require Import BorrowedProgramFrameSound BorrowedScopeFrame BorrowedPreparedScopeFrame.
From HybridQCP Require Import BorrowedScopeCPSFrame.

From HybridQCPWork Require Import ObservedReadPartition ObservedProgramFrameSound ObservedDeclaration ObservedLeave.
(* Safety of the local construct is stronger than preservation of an already
   completed allocation/body/release run. Derive allocation progress from
   concrete finiteness, and release progress from the REAL cleanup CPS. *)
Theorem observed_scope_prefix_safe fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args n,length args=read_predicate_arity(table id) ->below n(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))n) ->
 forall du lu code loc x T body(body_runs:valuation->world->world->Prop)body_vars(safe:valuation->world->Prop),
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 (forall ts st next ll K,(forall tags last,preserves_log(K tags last)) ->forall v,In v ll ->In v(snd(body ts st next ll K))) ->
 (forall rho rho' w after,agree_on body_vars rho rho' ->body_runs rho w after ->body_runs rho' w after) ->
 (forall rho rho' w,agree_on body_vars rho rho' ->safe rho w ->safe rho' w) ->
 (forall rho w after tags s n log Q final owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n body_vars ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->body tags s n log Q=(true,final) ->log_valid(recursive_read_predicates canonical table nl)nl final ->
 body_runs rho w after ->observed_framed_post(recursive_read_predicates canonical table nl)nl rho n w after borrowed Q) ->
 (forall rho w tags s n log Q final owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n body_vars ->finite_world w ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->body tags s n log Q=(true,final) ->log_valid(recursive_read_predicates canonical table nl)nl final ->safe rho w) ->
 forall rho w tags s n log Q final owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n body_vars ->finite_world w ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 borrowed_scope_cps fuel(recursive_read_predicates canonical table nl)check table du lu code loc x T tags s n log body Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 (exists address entered,concrete_declare w x T address entered) /\
 forall address entered,concrete_declare w x T address entered ->safe rho entered /\
 forall middle,body_runs rho entered middle ->exists after,concrete_leave middle address T(wenv w)after.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage du lu code loc x T body body_runs body_vars safe DU DS LU LS
 BodyKeep BodyAgree SafeAgree BodySound BodySafe rho w tags s n log Q final owned borrowed Model Wf Bound Vars Fin Shape Access Keep Run Valid.
 split; [apply declaration_progress,Fin|]. intros address entered Declare.
 set(K:=fun out_tags last out logs=>leave_prepared_slot_cps fuel(recursive_read_predicates canonical table nl)check table lu code loc(gamma(freeze s))(Sym n)T out_tags out last logs Q).
 assert(forall ts next,preserves_log(K ts next))as KKeep by(intros ts next st ll; apply leave_prepared_slot_keeps,Keep).
 destruct(@declaration_observed_sound(recursive_read_predicates canonical table nl)nl rho du code loc tags s w x T n log
 (fun entered_tags next entered ll=>body entered_tags entered next ll K)final address entered owned borrowed
 (@recursive_read_predicates_local canonical table nl Local)DU DS Model Wf Bound Shape Access
 ltac:(intros ts next st ll; apply BodyKeep,KKeep)Run Valid Declare)
 as(rho1 & st & A1 & Addr & M1 & W1 & B1 & Sh1 & Ac1 & Tb1 & BodyRun & Vl1).
 assert(finite_world entered)as EnteredFinite by(inversion Declare; subst; apply declaration_keeps_finiteness,Fin).
 split.
 - eapply(SafeAgree rho1 rho entered).
   + intros z H; apply A1,Vars,H.
   + eapply BodySafe; [exact M1|exact W1|exact B1|exact(@below_mono n(S n)_(Nat.le_succ_diag_r n)Vars)|exact EnteredFinite|
     exact Sh1|exact Ac1|exact KKeep|exact BodyRun|exact Valid].
 - intros middle Actual.
   assert(body_runs rho1 entered middle)as Actual1 by(eapply BodyAgree; [exact(bounded_agreement Vars A1)|exact Actual]).
   destruct(BodySound rho1 entered middle(declare_access_tag tags(Sym n)T)st(S n)log K final(union_perm(fun z=>z=address)owned)borrowed
   M1 W1 B1(@below_mono n(S n)_(Nat.le_succ_diag_r n)Vars)Sh1 Ac1 KKeep BodyRun Valid Actual1)as[Post Effect].
   destruct Post as(rho2 & last & out & out_tags & remaining & ll & lf & A2 & Le2 & M2 & W2 & B2 & Sh2 & Ac2 & Exit & Vl2 & Vf2).
   assert(agrees_below n rho rho2)as Agree by(intros z Lt; rewrite(A2 z ltac:(lia)); apply A1,Lt).
   assert(denote rho2(Sym n)=address)as Addr2 by(change(rho2 n=address); rewrite(A2 n ltac:(lia)); exact Addr).
   assert(env_matches rho2(gamma(freeze s))(wenv w))as Env2.
   { apply Forall_forall; intros[y term]Member.
     pose proof(proj1(proj2(proj2 Model)))as Env; apply Forall_forall with(x:=(y,term))in Env; [|exact Member].
     cbn in Env|-*; rewrite(@term_below_agree n rho rho2 term ltac:(intros z H; apply(bound_gamma Bound),in_flat_map; exists(y,term); auto)Agree); exact Env. }
   destruct(@leave_observed_slot_sound fuel canonical check table nl demand checker lu code loc(gamma(freeze s))(Sym n)T out_tags out last middle rho2 ll Q lf(wenv w)remaining borrowed
   Checker Canonical Sound Local Demand Accepted Coverage LU LS M2 W2 B2 ltac:(cbn; intros z[<-|[]]; lia)
   (@below_mono n last _ ltac:(lia)(bound_gamma Bound))Env2 Sh2 Ac2 Keep Exit Vf2)
   as(rho3 & next & after & clean & logs & done & remaining1 & tags1 & A3 & Le3 & Release & Rest).
   rewrite Addr2 in Release; exists after; exact Release.
Qed.
