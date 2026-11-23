From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ProduceCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadPredicateDeclarations
 RecursiveReadPredicates PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax
 CertifiedPredicateEnvironment SourceExposureCoverage IndexedSymbolicUnfold VerifiedSymbolicUnfold ReadAddressExposure CheckedAddressExposure RefiningLoad ExactLoadFootprint.
Import ListNotations.
Set Implicit Arguments.
Fixpoint first_predicate_index (hs:list resource) :option nat :=match hs with
 |[]=>None|Predicate _ _::_=>Some 0|Storage _::rest=>option_map S(first_predicate_index rest)end.
Lemma first_predicate_selected hs index :first_predicate_index hs=Some index ->
 exists id args,nth_error hs index=Some(Predicate id args).
Proof.
 revert index; induction hs as[|r hs IH]; intros index Selected; [discriminate|].
 destruct r as[c|id args]; cbn in Selected.
 - destruct(first_predicate_index hs)as[n|]eqn:E; [|discriminate]. inversion Selected; subst index.
   destruct(IH n eq_refl)as[id[args At]]; exists id,args; exact At.
 - inversion Selected; subst index; exists id,args; reflexivity.
Qed.
Lemma selected_predicate_bounded start s index id args :bounded_state start s ->
 nth_error(h(freeze s))index=Some(Predicate id args) ->below start(terms_vars args).
Proof.
 intros Bound Selected; apply nth_error_In in Selected.
 exact(@below_flat_member resource resource_vars start(h(freeze s))(Predicate id args)(bound_h Bound)Selected).
Qed.
Fixpoint unfold_predicates fuel check table s start log Q :=match fuel with
 |0=>Q start s log
 |S remaining=>match first_predicate_index(h(freeze s))with
   |None=>Q start s log
   |Some index=>unfold_symbolic_predicate_at check table s index start log
      (fun next out ll=>unfold_predicates remaining check table out next ll Q)
   end end.
Definition expose_predicates fuel check table s start addresses loc log Q :=
 unfold_predicates fuel check table s start log
 (fun next out ll=>check_storage_exposure out addresses loc ll(Q next)).
Theorem unfold_predicates_keeps fuel check table s start log Q :
 (forall next,preserves_log(Q next)) ->forall v,In v log ->In v(snd(unfold_predicates fuel check table s start log Q)).
Proof.
 revert s start log; induction fuel as[|fuel IH]; intros s start log Keep v Member; cbn.
 - apply Keep; exact Member.
 - destruct(first_predicate_index(h(freeze s))).
   + apply unfold_symbolic_predicate_at_keeps; [intros next out ll; apply IH,Keep|exact Member].
   + apply Keep; exact Member.
Qed.
Theorem expose_predicates_keeps fuel check table s start addresses loc log Q :
 (forall next,preserves_log(Q next)) ->forall v,In v log ->In v(snd(expose_predicates fuel check table s start addresses loc log Q)).
Proof.
 revert s start log; induction fuel as[|fuel IH]; intros s start log Keep v Member; cbn.
 - apply check_storage_exposure_keeps; auto.
 - destruct(first_predicate_index(h(freeze s))).
   + apply unfold_symbolic_predicate_at_keeps; [intros next out ll; apply IH,Keep|exact Member].
   + apply check_storage_exposure_keeps; auto.
Qed.
Definition predicate_exposure_result pred nl rho w start owned addresses Q :=
 exists rho' next out ll lf,agrees_below start rho rho' /\start<=next /\bounded_state next out /\
 models pred nl rho' out w /\heap_wf(freeze out) /\heap_meaning pred rho'(h(freeze out))(wmem w)owned /\
 trace_addresses_visible rho'(h(freeze out))(terms_denote rho addresses) /\
 Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Lemma terminal_predicate_exposure pred nl rho s w start owned addresses loc log Q final :
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 heap_meaning pred rho(h(freeze s))(wmem w)owned ->
 preserves_log(Q start) ->check_storage_exposure s addresses loc log(Q start)=(true,final) ->log_valid pred nl final ->
 predicate_exposure_result pred nl rho w start owned addresses Q.
Proof.
 intros Model Wf Bound Heap Keep Run Valid.
 destruct(@check_storage_exposure_sound pred nl rho s w addresses loc log(Q start)final Model Keep Run Valid)
 as[out[ll[Freeze[Visible[Step Input]]]]].
 exists rho,start,out,ll,final; split; [intros x H; reflexivity|]. split; [lia|].
 split; [unfold bounded_state; rewrite Freeze; exact Bound|].
 split; [unfold models; rewrite Freeze; exact Model|]. split; [rewrite Freeze; exact Wf|].
 split; [rewrite Freeze; exact Heap|]. split; [rewrite Freeze; exact Visible|]. auto.
Qed.
Theorem expose_predicates_sound fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args start,length args=read_predicate_arity(table id) ->below start(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))start) ->
 forall rho s w start owned addresses loc log Q final,
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->below start(terms_vars addresses) ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze s))(wmem w)owned ->subperm owned(wperm w) ->
 (forall next,preserves_log(Q next)) ->expose_predicates fuel actual_check table s start addresses loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 predicate_exposure_result(recursive_read_predicates check table nl)nl rho w start owned addresses Q.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage.
 induction fuel as[|fuel IH]; intros rho s w start owned addresses loc log Q final Model Wf Bound Addresses Heap Sub Keep Run Valid.
 - exact(@terminal_predicate_exposure(recursive_read_predicates check table nl)nl rho s w start owned addresses loc log Q final Model Wf Bound Heap(Keep start)Run Valid).
 - cbn in Run; destruct(first_predicate_index(h(freeze s)))as[index|]eqn:Find.
   2:{ exact(@terminal_predicate_exposure(recursive_read_predicates check table nl)nl rho s w start owned addresses loc log Q final Model Wf Bound Heap(Keep start)Run Valid). }
   destruct(@first_predicate_selected(h(freeze s))index Find)as[id[args Selected]].
   pose proof(@selected_predicate_bounded start s index id args Bound Selected)as Args.
   destruct(@indexed_predicate_frame(recursive_read_predicates check table nl)rho(h(freeze s))index id args(wmem w)owned Selected Heap)
    as[pc[pr[Block Rest]]].
   pose proof(@recursive_block_arity check table nl id(terms_denote rho args)(wmem w)pc Block)as Arity.
   unfold terms_denote in Arity; rewrite length_map in Arity.
   assert(source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context
    (map Lit(terms_denote rho args))(read_predicate_body(table id))0)as Canonical.
   { apply Coverage; [unfold terms_denote; rewrite !length_map; exact Arity|].
     intros x Member; unfold terms_vars in Member; apply in_flat_map in Member as[t[Member Vars]].
     apply in_map_iff in Member as[v[<- In]]; contradiction. }
   assert(forall next,preserves_log(fun out ll=>expose_predicates fuel actual_check table out next addresses loc ll Q))as KeepTail.
   { intros next out ll; apply expose_predicates_keeps,Keep. }
   destruct(@verified_unfold_symbolic_predicate_at_sound check actual_check table nl demand rho s w index id args start owned log
    (fun next out ll=>expose_predicates fuel actual_check table out next addresses loc ll Q)final checker
    Checker Sound ActualSound Local Demand(Accepted id)Args Selected Canonical(Coverage id args start Arity Args)
    Model Wf Bound Heap Sub KeepTail Run Valid)
    as[rho1[next[out[ll[lf[Agree[Le[Bout[Mout[Wout[Hout[Step[Vll Vlf]]]]]]]]]]]]].
   destruct(IH rho1 out w next owned addresses loc ll Q lf Mout Wout Bout(@below_mono start next _ Le Addresses)Hout Sub Keep Step Vlf)
    as[rho2[last[finished[logs[done[A2[L2[B2[M2[W2[H2[Visible Tail]]]]]]]]]]]].
   exists rho2,last,finished,logs,done; split.
   + intros x Lt; rewrite(A2 x ltac:(lia)); exact(Agree x Lt).
   + split; [lia|]. split; [exact B2|]. split; [exact M2|]. split; [exact W2|]. split; [exact H2|]. split; [|exact Tail].
     rewrite(@terms_agree rho rho1 addresses(bounded_agreement Addresses Agree)); exact Visible.
Qed.
Theorem predicate_exposure_result_read_exact pred nl rho w start owned a Q check T value :
 symcheck_sound check ->below start(term_vars a) ->wmem w(denote rho a)=Some(T,Some value) ->
 predicate_exposure_result pred nl rho w start owned[a]Q ->
 exists rho1 next out ll lf rho2 path,
 agrees_below start rho rho1 /\start<=next /\Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf /\
 agrees_below next rho1 rho2 /\In path(expand_refining_load check out a T next) /\
 Forall(fun t=>denote rho2 t<>0)(refining_tests path) /\models pred nl rho2(refining_state path)w /\
 denote rho2(refining_value path)=value /\heap_meaning pred rho2(h(freeze(refining_state path)))(wmem w)owned.
Proof.
 intros Sound Address Read[rho1[next[out[ll[lf[Agree[Le[Bound[Model[Wf[Heap[Visible[Step[Input Final]]]]]]]]]]]]]].
 assert(denote rho1 a=denote rho a)as Value by exact(@term_below_agree start rho rho1 a Address Agree).
 inversion Visible as[|x xs Head Tail]; subst.
 destruct Head as[b[U[contents[Member Equal]]]].
 assert(denote rho1 b=denote rho1 a)as Alias by(cbn in Equal; congruence).
 assert(wmem w(denote rho1 a)=Some(T,Some value))as Actual by(now rewrite Value).
 destruct(@represented_load_exact pred nl rho1 check out w a b U contents T next value owned Sound Model Bound
  (@below_mono start next _ Le Address)Member Alias Heap Actual)
 as[rho2[path[A2[In[Tests[M2[V2 H2]]]]]]].
 exists rho1,next,out,ll,lf,rho2,path; split; [exact Agree|]. split; [exact Le|].
 split; [exact Step|]. split; [exact Input|]. split; [exact Final|]. split; [exact A2|].
 split; [exact In|]. split; [exact Tests|]. split; [exact M2|]. split; assumption.
Qed.

Definition predicate_unfold_result pred nl rho w start owned Q :=
 exists rho' next out ll lf,agrees_below start rho rho' /\start<=next /\bounded_state next out /\
 models pred nl rho' out w /\heap_wf(freeze out) /\heap_meaning pred rho'(h(freeze out))(wmem w)owned /\
 Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Lemma terminal_predicate_unfold pred nl rho s w start owned log Q final :
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 heap_meaning pred rho(h(freeze s))(wmem w)owned ->preserves_log(Q start) ->Q start s log=(true,final) ->log_valid pred nl final ->
 predicate_unfold_result pred nl rho w start owned Q.
Proof.
 intros Model Wf Bound Heap Keep Run Valid; exists rho,start,s,log,final.
 split; [intros x H; reflexivity|]. split; [lia|]. split; [exact Bound|]. split; [exact Model|].
 split; [exact Wf|]. split; [exact Heap|]. split; [exact Run|]. split; [eapply continuation_input_valid; eassumption|exact Valid].
Qed.
Theorem unfold_predicates_sound fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args start,length args=read_predicate_arity(table id) ->below start(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))start) ->
 forall rho s w start owned log Q final,
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze s))(wmem w)owned ->subperm owned(wperm w) ->
 (forall next,preserves_log(Q next)) ->unfold_predicates fuel actual_check table s start log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 predicate_unfold_result(recursive_read_predicates check table nl)nl rho w start owned Q.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage.
 induction fuel as[|fuel IH]; intros rho s w start owned log Q final Model Wf Bound Heap Sub Keep Run Valid.
 - exact(@terminal_predicate_unfold(recursive_read_predicates check table nl)nl rho s w start owned log Q final Model Wf Bound Heap(Keep start)Run Valid).
 - cbn in Run; destruct(first_predicate_index(h(freeze s)))as[index|]eqn:Find.
   2:{ exact(@terminal_predicate_unfold(recursive_read_predicates check table nl)nl rho s w start owned log Q final Model Wf Bound Heap(Keep start)Run Valid). }
   destruct(@first_predicate_selected(h(freeze s))index Find)as[id[args Selected]].
   pose proof(@selected_predicate_bounded start s index id args Bound Selected)as Args.
   destruct(@indexed_predicate_frame(recursive_read_predicates check table nl)rho(h(freeze s))index id args(wmem w)owned Selected Heap)
    as[pc[pr[Block Rest]]].
   pose proof(@recursive_block_arity check table nl id(terms_denote rho args)(wmem w)pc Block)as Arity.
   unfold terms_denote in Arity; rewrite length_map in Arity.
   assert(source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context
    (map Lit(terms_denote rho args))(read_predicate_body(table id))0)as Canonical.
   { apply Coverage; [unfold terms_denote; rewrite !length_map; exact Arity|].
     intros x Member; unfold terms_vars in Member; apply in_flat_map in Member as[t[Member Vars]].
     apply in_map_iff in Member as[v[<- In]]; contradiction. }
   assert(forall next,preserves_log(fun out ll=>unfold_predicates fuel actual_check table out next ll Q))as KeepTail.
   { intros next out ll; apply unfold_predicates_keeps,Keep. }
   destruct(@verified_unfold_symbolic_predicate_at_sound check actual_check table nl demand rho s w index id args start owned log
    (fun next out ll=>unfold_predicates fuel actual_check table out next ll Q)final checker
    Checker Sound ActualSound Local Demand(Accepted id)Args Selected Canonical(Coverage id args start Arity Args)
    Model Wf Bound Heap Sub KeepTail Run Valid)
    as[rho1[next[out[ll[lf[Agree[Le[Bout[Mout[Wout[Hout[Step[Vll Vlf]]]]]]]]]]]]].
   destruct(IH rho1 out w next owned ll Q lf Mout Wout Bout Hout Sub Keep Step Vlf)
    as[rho2[last[finished[logs[done[A2[L2[B2[M2[W2[H2 Tail]]]]]]]]]]].
   exists rho2,last,finished,logs,done; split.
   + intros x Lt; rewrite(A2 x ltac:(lia)); exact(Agree x Lt).
   + split; [lia|]. split; [exact B2|]. split; [exact M2|]. split; [exact W2|]. split; [exact H2|]. exact Tail.
Qed.
