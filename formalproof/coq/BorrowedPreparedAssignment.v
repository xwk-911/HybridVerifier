From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume HeapWellFormed EvalWellFormed ProductionBinders MemoryFrame WriteCPS WriteBounds.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import AssignmentCPS TaggedHeapPartition BorrowedAccessWrite.
From HybridQCP Require Import BorrowedWriteTags BorrowedWriteCPS BorrowedWriteBounds BorrowedAccessBounds.
From HybridQCP Require Import Assertions QuantifiedAssertions QuantifiedSupport MixedAssertions ReadSourceAssertions
 ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage.
From HybridQCP Require Import EvaluationHeapSound BorrowedPreparedWrite.
Definition exec_prepared_assignment fuel pred check table upd code loc tags s lhs rhs T n log
 (Q:tagged_resources->nat->continuation) :=
 addr_cps check s lhs n log(fun a=>
 ceval Executing check(output_state a)rhs(next_symbol a)(output_log a)(fun v=>
 write_prepared_owned_slot fuel pred check table upd code s tags(output_state v)
 (WriteEvent loc(output_value a)T(output_value v))(next_symbol v)(output_log v)Q)).
Lemma exec_prepared_assignment_keeps fuel pred check table upd code loc tags s lhs rhs T n log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(exec_prepared_assignment fuel pred check table upd code loc tags s lhs rhs T n log Q)).
Proof.
 intros Keep v Member; apply addr_keeps_log; [|exact Member]; intros a u Ha.
 apply ceval_keeps_log; [|exact Ha]; intros b z Hb.
 apply write_prepared_owned_slot_keeps; [exact Keep|exact Hb].
Qed.
Theorem exec_prepared_assignment_sound fuel canonical_check check table nl demand checker upd code loc tags s w lhs rhs T n log Q final rho owned borrowed :
 checker_sound(recursive_read_predicates canonical_check table nl)nl checker ->symcheck_sound canonical_check ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical_check table nl demand id checker=true) ->
 (forall id args start,length args=read_predicate_arity(table id) ->below start(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical_check table nl)nl owned_predicate_context args(read_predicate_body(table id))start) ->
 write_updater_sound(recursive_read_predicates canonical_check table nl)nl upd ->write_updater_scoped upd ->
 models(recursive_read_predicates canonical_check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical_check table nl)rho w tags owned borrowed ->
 below n(lvalue_vars lhs) ->below n(cexpr_vars rhs) ->(forall tags next,preserves_log(Q tags next)) ->
 exec_prepared_assignment fuel(recursive_read_predicates canonical_check table nl)check table upd code loc tags s lhs rhs T n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical_check table nl)nl final ->
 exists rho' next out after ll lf out_tags,
 agrees_below n rho rho' /\n<=next /\assignment_executes rho w lhs rhs T after /\
 models(recursive_read_predicates canonical_check table nl)nl rho' out after /\heap_wf(freeze out) /\bounded_state next out /\
 tagged_access_model(recursive_read_predicates canonical_check table nl)rho' after out_tags owned borrowed /\below next(access_vars out_tags) /\
 Q out_tags next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical_check table nl)nl ll /\log_valid(recursive_read_predicates canonical_check table nl)nl lf.
Proof.
 intros Checker CanonicalSound Sound Local Demand Accepted Coverage Update Scope Model Wf Bs Shape Access Bl Br Keep Run Valid.
 set(pred:=recursive_read_predicates canonical_check table nl)in *.
 assert(below n(access_vars tags))as TagsBound by(unfold access_vars; rewrite Shape; apply bound_h,Bs).
  unfold exec_prepared_assignment in Run.
  set (Ka := fun a : answer => ceval Executing check (output_state a) rhs (next_symbol a) (output_log a)
    (fun v => write_prepared_owned_slot fuel pred check table upd code s tags (output_state v)
      (WriteEvent loc (output_value a) T (output_value v)) (next_symbol v) (output_log v) Q)) in *.
  assert (kont_keeps_log Ka) as KaKeep.
  { intros a u H; apply ceval_keeps_log; [|exact H]. intros v z Hz; apply write_prepared_owned_slot_keeps; [exact Keep|assumption]. }
  destruct (@addr_sound_same_heap pred nl rho check s w lhs n log Ka final Sound Model Wf Bs Bl KaKeep Run Valid)
    as [rho1 [a [afinal [A1 [L1 [Ba [Baddr [Ma [Wa [Address [RhsRun [Va HeapA]]]]]]]]]]]].
  unfold Ka in RhsRun.
  set (Kv := fun v : answer => write_prepared_owned_slot fuel pred check table upd code s tags (output_state v)
    (WriteEvent loc (output_value a) T (output_value v)) (next_symbol v) (output_log v) Q) in *.
  assert (kont_keeps_log Kv) as KvKeep by (intros v z Hz; apply write_prepared_owned_slot_keeps; [exact Keep|assumption]).
  destruct (@ceval_sound_same_heap_wf rhs pred nl rho1 Executing check (output_state a) w (next_symbol a) (output_log a) Kv afinal
    Sound Ma Wa Ba (@below_mono n (next_symbol a) _ L1 Br) ltac:(discriminate) KvKeep RhsRun Va)
    as [rho2 [v [vfinal [A2 [L2 [Bv [Bvalue [Mv [Wv [Eval [WriteRun [Vv HeapV]]]]]]]]]]]].
  assert (agrees_below n rho rho2) as Agree.
  { intros x H; rewrite A2; [apply A1; exact H|lia]. }
  assert (models pred nl rho2 s w) as Before.
  { apply (@snapshot_agree pred nl rho rho2 (freeze s) w (bounded_agreement Bs Agree)); exact Model. }
  assert (bounded_state (next_symbol v) s) as Bbefore by (eapply below_mono with (n:=n); [lia|exact Bs]).
  unfold Kv in WriteRun.
  assert(tagged_access_model pred rho2 w tags owned borrowed)as Access2 by(eapply tagged_access_agrees; eassumption).
  assert(map snd tags=h(freeze(output_state v)))as Shape2 by(congruence).
  destruct(@write_prepared_owned_slot_sound fuel canonical_check check table nl demand checker upd code
    Checker CanonicalSound Sound Local Demand Accepted Coverage Update Scope rho2 s(output_state v)w(next_symbol v)owned borrowed tags
    (WriteEvent loc(output_value a)T(output_value v))(output_log v)Q vfinal
    Before Mv Wv Bbefore Bv(@below_mono(next_symbol a)(next_symbol v)_ L2 Baddr)Bvalue Shape2 Access2 Keep WriteRun Vv)
    as(rho3 & next & out & after & out_tags & ll & lf & A3 & L3 & Write & Mout & Wout & Bout & Aout & Tout & End & Vl & Vf).
  assert(denote rho2(output_value a)=denote rho1(output_value a))as AddrEq.
  { symmetry; apply term_agree; exact(bounded_agreement Baddr A2). }
  assert(cevaluates rho w rhs(denote rho2(output_value v)))as EvalOriginal.
  { eapply cevaluates_agree; [|exact Eval]; intros x H; apply A1,Br,H. }
  exists rho3,next,out,after,ll,lf,out_tags; split.
  - intros x Lt; rewrite(A3 x ltac:(lia)); exact(Agree x Lt).
  - split; [lia|]. split.
    + exists(denote rho2(output_value a)),(denote rho2(output_value v)); split; [rewrite AddrEq; exact Address|]; split; assumption.
    + split; [exact Mout|]. split; [exact Wout|]. split; [exact Bout|]. split; [exact Aout|]. split; [exact Tout|].
      split; [exact End|]. split; assumption.
Qed.
