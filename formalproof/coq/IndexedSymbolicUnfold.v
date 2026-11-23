From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
 QuantifiedAssertions QuantifiedSupport ProductionBinders WriteBounds ResourceCaseAlgebra MixedAssertions MixedProduction
 ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality NLFootprintSupport
 SupportedPredicateDeclarations SourceExposureCoverage SymbolicRecursiveBodies SymbolicRecursiveCPS GuardedResourceViews.
Import ListNotations.
Set Implicit Arguments.
Fixpoint remove_unfold_index (index:nat)(hs:list resource) :=match index,hs with
 |_,[]=>[]|0,_::rest=>rest|S index,r::rest=>r::remove_unfold_index index rest end.
Lemma remove_unfold_prefix pre r post :remove_unfold_index(length pre)(pre++r::post)=pre++post.
Proof. induction pre; cbn; [reflexivity|rewrite IHpre; reflexivity]. Qed.
Lemma remove_unfold_subset index hs :forall r,In r(remove_unfold_index index hs) ->In r hs.
Proof.
 revert index; induction hs as[|head rest IH]; intros index r Member; [destruct index; contradiction|].
 destruct index; cbn in *; [right; exact Member|]. destruct Member as[<-|M]; [left; reflexivity|right; eapply IH; exact M].
Qed.
Lemma indexed_predicate_frame pred rho hs index id args m p :nth_error hs index=Some(Predicate id args) ->heap_meaning pred rho hs m p ->
 exists pc pr,pred id(terms_denote rho args)m pc /\heap_meaning pred rho(remove_unfold_index index hs)m pr /\disjoint pc pr /\joins pc pr p.
Proof.
 intros Selected Heap; apply nth_error_split in Selected as[pre[post[Eq Len]]].
 subst hs index; rewrite remove_unfold_prefix; apply resource_heap_append in Heap as[pp[tail[D[J[Prefix Tail]]]]].
 destruct Tail as[pc[ps[Dt[Jt[Block Suffix]]]]].
 exists pc,(union_perm pp ps); split; [exact Block|]. split.
 - apply resource_heap_append; exists pp,ps; split.
   + intros x P S; apply(D x P),Jt; right; exact S.
   + split; [intro x; reflexivity|auto].
 - split.
   + intros x C[P|S]; [apply(D x P),Jt; left; exact C|exact(Dt x C S)].
   + intro x; rewrite(J x),(Jt x); unfold union_perm; tauto.
Qed.
Definition unfold_symbolic_predicate_at check table s index start log Q :=
 match nth_error(h(freeze s))index with
 |Some(Predicate id args)=>produce_symbolic_recursive_body check table
   (with_heaps s(remove_unfold_index index(h(freeze s)))(hopt(freeze s)))id args start log Q
 |_ =>(false,log) end.
Theorem unfold_symbolic_predicate_at_sound check actual_check table nl demand rho s w index id args start owned log Q final :
 symcheck_sound check ->symcheck_sound actual_check ->nl_footprint_local nl ->nl_demand_sound nl demand ->
 declaration_supported check table nl demand id ->below 0(read_formula_vars(read_predicate_body(table id))) ->read_predicate_scoped(table id) ->
 below start(terms_vars args) ->nth_error(h(freeze s))index=Some(Predicate id args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context
   (map Lit(terms_denote rho args))(read_predicate_body(table id))0 ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))start ->
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze s))(wmem w)owned ->subperm owned(wperm w) ->
 (forall next,preserves_log(Q next)) ->unfold_symbolic_predicate_at actual_check table s index start log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho' next out ll lf,agrees_below start rho rho' /\start<=next /\bounded_state next out /\
 models(recursive_read_predicates check table nl)nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning(recursive_read_predicates check table nl)rho'(h(freeze out))(wmem w)owned /\
 Q next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Sound ActualSound Local Demand Certified Closed Scope Args Selected CanonicalCoverage ActualCoverage Model InputWf Bound Heap Sub Keep Run Valid.
 unfold unfold_symbolic_predicate_at in Run; rewrite Selected in Run.
 destruct(@indexed_predicate_frame(recursive_read_predicates check table nl)rho(h(freeze s))index id args(wmem w)owned Selected Heap)
 as[pc[pr[Block[Private[Apart Join]]]]].
 assert(subperm pc(wperm w))as Subc by(intros x C; apply Sub,Join; left; exact C).
 assert(subperm pr(wperm w))as Subr by(intros x R; apply Sub,Join; right; exact R).
 set(residual:=with_heaps s(remove_unfold_index index(h(freeze s)))(hopt(freeze s))).
 assert(models(recursive_read_predicates check table nl)nl rho residual w)as Residual.
 { split; [exists pr; split; assumption|]. exact(proj2 Model). }
 assert(heap_wf(freeze residual))as Wf by exact InputWf.
 assert(bounded_state start residual)as Bounded.
 { apply with_heaps_bounded; [exact Bound| |exact(bound_hopt Bound)].
   intros x Member; apply in_flat_map in Member as[r[Member Vars]]; apply(bound_h Bound),in_flat_map; exists r; split; [eapply remove_unfold_subset; exact Member|exact Vars]. }
 destruct(@produce_symbolic_recursive_body_sound check actual_check table nl demand rho residual w id args start pr pc log Q final
   Sound ActualSound Local Demand Certified Closed Scope Args CanonicalCoverage ActualCoverage Residual Wf Bounded Private Subr Block Subc Apart Keep Run Valid)
 as[rho'[next[out[pout[ll[lf[Agree[Le[Bout[Mout[Wout[OutHeap[OutJoin Rest]]]]]]]]]]]]].
 exists rho',next,out,ll,lf; split; [exact Agree|]. split; [exact Le|]. split; [exact Bout|]. split; [exact Mout|]. split; [exact Wout|]. split.
 - eapply heap_footprint_equivalent; [|exact OutHeap]. intro x; rewrite(OutJoin x),(Join x); tauto.
 - exact Rest.
Qed.
Lemma unfold_symbolic_predicate_at_keeps check table s index start log Q :
 (forall next,preserves_log(Q next)) ->forall v,In v log ->
 In v(snd(unfold_symbolic_predicate_at check table s index start log Q)).
Proof.
 intros Keep v Member; unfold unfold_symbolic_predicate_at.
 destruct(nth_error(h(freeze s))index)as[[c|id args]|]; try exact Member.
 apply produce_mixed_keeps_log; assumption.
Qed.
