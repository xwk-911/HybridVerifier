From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations CertifiedPredicateEnvironment ReadDeclarationSyntax SourceExposureCoverage IndexedSymbolicUnfold
 AutomaticPredicateExposure TaggedHeapPartition TaggedPredicateUnfold BorrowedAccessWrite.
From HybridQCP Require Import BorrowedAccessBounds BorrowedSlotSearch BorrowedPredicateExposure.
Import ListNotations.
Set Implicit Arguments.
Definition access_predicate_test (r:bool*resource) :=match snd r with Predicate _ _=>true|_=>false end.
(* Fuel limits verifier unfolding only. A missing writable cell rejects this search. *)
Fixpoint prepare_owned_storage fuel check table target tags s start log K :=
 match find_owned_storage check(pi(freeze s))target tags with
 |Some index=>K start tags s index log
 |None=>match fuel with
   |0=>(false,log)
   |S rest=>match find_access_index access_predicate_test tags with
     |None=>(false,log)
     |Some index=>unfold_tagged_predicate_at check table s tags index start log
       (fun next out_tags out ll=>prepare_owned_storage rest check table target out_tags out next ll K)
     end
   end
 end.
Lemma prepare_owned_storage_keeps fuel check table target tags s start log K :
 (forall next tags s index ll v,In v ll ->In v(snd(K next tags s index ll))) ->
 forall v,In v log ->In v(snd(prepare_owned_storage fuel check table target tags s start log K)).
Proof.
 revert tags s start log; induction fuel as[|fuel IH]; intros tags s start log Keep v Member; cbn;
 destruct(find_owned_storage check(pi(freeze s))target tags); try(apply Keep; exact Member); try exact Member.
 destruct(find_access_index access_predicate_test tags); [|exact Member].
 apply unfold_tagged_predicate_keeps; [intros next out_tags out ll; apply IH,Keep|exact Member].
Qed.
Theorem prepare_owned_storage_sound fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args start,length args=read_predicate_arity(table id) ->below start(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))start) ->
 forall rho s w start owned borrowed tags target log K final,
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates check table nl)rho w tags owned borrowed ->
 (forall next tags s index ll v,In v ll ->In v(snd(K next tags s index ll))) ->
 prepare_owned_storage fuel actual_check table target tags s start log K=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho' next out out_tags index ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\
 models(recursive_read_predicates check table nl)nl rho' out w /\heap_wf(freeze out) /\map snd out_tags=h(freeze out) /\
 tagged_access_model(recursive_read_predicates check table nl)rho' w out_tags owned borrowed /\below next(access_vars out_tags) /\
 find_owned_storage actual_check(pi(freeze out))target out_tags=Some index /\
 K next out_tags out index ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage.
 induction fuel as[|fuel IH]; intros rho s w start owned borrowed tags target log K final Model Wf Bound Shape Access Keep Run Valid;
 cbn in Run; destruct(find_owned_storage actual_check(pi(freeze s))target tags)as[index|]eqn:Found.
 1,3: exists rho,start,s,tags,index,log,final;
   split; [intros x Lt; reflexivity|]; split; [lia|]; split; [exact Bound|]; split; [exact Model|];
   split; [exact Wf|]; split; [exact Shape|]; split; [exact Access|];
   split; [unfold access_vars; rewrite Shape; apply bound_h,Bound|]; split; [exact Found|];
   split; [exact Run|]; split; [apply Forall_forall; intros vc Member; apply Forall_forall with(x:=vc)in Valid; [exact Valid|pose proof(Keep start tags s index log vc Member)as InFinal; rewrite Run in InFinal; exact InFinal]|exact Valid].
 - discriminate.
 - destruct(find_access_index access_predicate_test tags)as[index|]eqn:Find; [|discriminate].
   destruct(@find_access_index_selected access_predicate_test tags index Find)as[[side r][Selected Test]].
   destruct r as[c|id args]; [discriminate|].
   assert(nth_error(h(freeze s))index=Some(Predicate id args))as At.
   { rewrite <-Shape,nth_error_map,Selected; reflexivity. }
   pose proof(@selected_predicate_bounded start s index id args Bound At)as Args.
   pose proof(@tagged_access_full_heap _ rho w tags owned borrowed Access)as Heap; rewrite Shape in Heap.
   destruct(@indexed_predicate_frame(recursive_read_predicates check table nl)rho(h(freeze s))index id args(wmem w)(union_perm owned borrowed)At Heap)
     as[pc[pr[Block Rest]]].
   pose proof(@recursive_block_arity check table nl id(terms_denote rho args)(wmem w)pc Block)as Arity.
   unfold terms_denote in Arity; rewrite length_map in Arity.
   assert(source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context
     (map Lit(terms_denote rho args))(read_predicate_body(table id))0)as Canonical.
   { apply Coverage; [unfold terms_denote; rewrite !length_map; exact Arity|].
     intros x Member; unfold terms_vars in Member; apply in_flat_map in Member as[t[Member Vars]].
     apply in_map_iff in Member as[v[<- In]]; contradiction. }
   destruct(@verify_scoped_declaration_sound check table nl demand id checker Checker(Accepted id))as[Scope[Vars[Id Certified]]].
   assert(forall next out_tags out ll v,In v ll ->In v(snd(prepare_owned_storage fuel actual_check table target out_tags out next ll K)))as TailKeep.
   { intros; eapply prepare_owned_storage_keeps; eauto. }
   destruct(@unfold_borrowed_predicate_access check actual_check table nl demand rho s w tags index side id args start owned borrowed log
     (fun next out_tags out ll=>prepare_owned_storage fuel actual_check table target out_tags out next ll K)final
     Sound ActualSound Local Demand Certified Vars Scope Shape Selected Canonical(Coverage id args start Arity Args)
     Model Wf Bound Access TailKeep Run Valid)
     as(rho1 & next & out & out_tags & ll & lf & Agree & Le & Bout & Mout & Wout & ShapeOut & AccessOut & TagBound & Step & Vl & Vf).
   destruct(IH rho1 out w next owned borrowed out_tags target ll K lf Mout Wout Bout ShapeOut AccessOut Keep Step Vf)
     as(rho2 & last & finished & final_tags & selected & logs & done & A2 & L2 & Tail).
   exists rho2,last,finished,final_tags,selected,logs,done; split.
   + intros x Lt; rewrite(A2 x ltac:(lia)); exact(Agree x Lt).
   + split; [lia|exact Tail].
Qed.
