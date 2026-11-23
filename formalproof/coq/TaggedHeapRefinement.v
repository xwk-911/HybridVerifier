From Coq Require Import List Bool.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes PredicateConsume
 ResourceCaseAlgebra SourceArgumentCompilation RefiningHeapOrigin TaggedHeapPartition.
Import ListNotations.
Set Implicit Arguments.

(* Retain the caller's permission witnesses, including nonprecise predicates.
   The output model supplies only the newly learned cell values. *)
Lemma resource_refines_rebuild pred rho old new m p q :
 resource_refines old new ->resource_meaning pred rho old m p ->
 resource_meaning pred rho new m q ->resource_meaning pred rho new m p.
Proof.
 intros Ref Old New; inversion Ref; subst; [exact Old|].
 destruct Old as[N[Read Foot]]; destruct New as[N'[Read' Foot']].
 split; [exact N|]; split; assumption.
Qed.
Theorem resources_refine_rebuild pred rho old new m p q :
 Forall2 resource_refines old new ->heap_meaning pred rho old m p ->
 heap_meaning pred rho new m q ->heap_meaning pred rho new m p.
Proof.
 intro Ref; revert p q; induction Ref; intros p q Old New; [exact Old|].
 destruct Old as[ph[pt[D[J[Head Tail]]]]].
 destruct New as[qh[qt[Dq[Jq[Headq Tailq]]]]].
 exists ph,pt; split; [exact D|]; split; [exact J|]; split.
 - eapply resource_refines_rebuild; eassumption.
 - eapply IHRef; eassumption.
Qed.
Fixpoint refine_tags (tags:tagged_resources)(base:list resource) :tagged_resources :=
 match tags,base with
 |(tag,_)::tags,r::base=>(tag,r)::refine_tags tags base
 |_,_=>[] end.
Lemma refine_tags_erasure tags base :Forall2 resource_refines(map snd tags)base ->
 map snd(refine_tags tags base)=base.
Proof.
 revert base; induction tags as[|[tag r]tags IH]; intros base Ref; inversion Ref; subst; cbn; [reflexivity|].
 f_equal; apply IH; assumption.
Qed.
Lemma refine_tags_side side tags base :Forall2 resource_refines(map snd tags)base ->
 Forall2 resource_refines(partition_side side tags)(partition_side side(refine_tags tags base)).
Proof.
 revert base; induction tags as[|[tag r]tags IH]; intros base Ref; inversion Ref; subst; [constructor|].
 cbn[refine_tags]; rewrite !partition_side_cons; destruct(Bool.eqb tag side); [constructor|]; auto.
Qed.
Lemma partition_heap_split pred rho tags m total :heap_meaning pred rho(map snd tags)m total ->
 exists logical private,heap_meaning pred rho(partition_side true tags)m logical /\
 heap_meaning pred rho(partition_side false tags)m private /\disjoint logical private /\joins logical private total.
Proof.
 intro Heap; pose proof(@heap_permutation pred rho _ _ (partition_permutation tags)m total Heap)as Split.
 apply resource_heap_append in Split; destruct Split as[l[p[D[J[L P]]]]]; exists l,p; auto.
Qed.
Theorem refine_tags_fixed_partition pred rho tags base m logical private observed :
 Forall2 resource_refines(map snd tags)base ->
 heap_meaning pred rho(partition_side true tags)m logical ->
 heap_meaning pred rho(partition_side false tags)m private ->
 heap_meaning pred rho base m observed ->
 heap_meaning pred rho(partition_side true(refine_tags tags base))m logical /\
 heap_meaning pred rho(partition_side false(refine_tags tags base))m private.
Proof.
 intros Ref L P New.
 assert(heap_meaning pred rho(map snd(refine_tags tags base))m observed)as Tagged by(rewrite refine_tags_erasure; assumption).
 destruct(@partition_heap_split pred rho(refine_tags tags base)m observed Tagged)as[l[p[L'[P'[D J]]]]].
 split; eapply resources_refine_rebuild; [apply refine_tags_side; exact Ref|exact L|exact L'|
 apply refine_tags_side; exact Ref|exact P|exact P'].
Qed.
Definition read_result_tags tags out :=
 map(fun r=>(true,r))(refinement_delta(map snd tags)out)++
 refine_tags tags(refinement_base(map snd tags)out).
Theorem read_result_tags_erasure tags out :extends_refined_heap(map snd tags)out ->
 map snd(read_result_tags tags out)=out.
Proof.
 intro Origin; destruct(refined_heap_partition Origin)as[Shape Ref].
 unfold read_result_tags; rewrite map_app,map_map; cbn; rewrite map_id,refine_tags_erasure; [symmetry; exact Shape|exact Ref].
Qed.
Theorem read_result_tags_private pred rho tags out m logical private observed :
 extends_refined_heap(map snd tags)out ->
 heap_meaning pred rho(partition_side true tags)m logical ->
 heap_meaning pred rho(partition_side false tags)m private ->
 heap_meaning pred rho out m observed ->
 heap_meaning pred rho(partition_side false(read_result_tags tags out))m private.
Proof.
 intros Origin L P New.
 destruct(@refined_heap_partition_meaning pred rho(map snd tags)out m observed Origin New)
 as[pd[pb[Delta[Base[Old[D J]]]]]].
 destruct(refined_heap_partition Origin)as[Shape Ref].
 destruct(@refine_tags_fixed_partition pred rho tags _ m logical private pb Ref L P Base)as[NewL NewP].
 unfold read_result_tags; rewrite partition_side_app,partition_side_repeated; cbn; exact NewP.
Qed.

From HybridQCP Require Import ReadCPS ArgumentCoverage ExpressionReadFootprint ArgumentReadFootprint
 Expressions QuantifiedSupport ProductionBinders
 BoundReadExpressions ReadArguments RefiningArguments ExposedArgumentFootprint ReadAddressExposure.
Theorem refining_arguments_preserve_private pred nl rho rho' check s w tags env es n path logical private :
 map snd tags=h(freeze s) ->bounded_state n s ->agrees_below n rho rho' ->
 In path(expand_refining_arguments check s env es n) ->models pred nl rho'(refined_context path)w ->
 heap_meaning pred rho(partition_side true tags)(wmem w)logical ->
 heap_meaning pred rho(partition_side false tags)(wmem w)private ->
 map snd(read_result_tags tags(h(freeze(refined_context path))))=h(freeze(refined_context path)) /\
 heap_meaning pred rho'(partition_side false(read_result_tags tags(h(freeze(refined_context path)))))(wmem w)private.
Proof.
 intros Shape Bound Agree Member Model L P.
 assert(extends_refined_heap(map snd tags)(h(freeze(refined_context path))))as Origin.
 { rewrite Shape; eapply refining_arguments_origin; exact Member. }
 split; [apply read_result_tags_erasure,Origin|].
 destruct(proj1 Model)as[observed[Sub Heap]].
 eapply read_result_tags_private; [exact Origin| | |exact Heap].
 - apply(@heap_agree pred rho rho' _ (bounded_agreement (@partition_side_bounded n tags true
     (eq_ind_r (fun hs=>below n(flat_map resource_vars hs))(bound_h Bound) Shape)) Agree)),L.
 - apply(@heap_agree pred rho rho' _ (bounded_agreement (@partition_side_bounded n tags false
     (eq_ind_r (fun hs=>below n(flat_map resource_vars hs))(bound_h Bound) Shape)) Agree)),P.
Qed.
Theorem exposed_arguments_fixed_private es :forall pred nl rho check s w tags env n values reads logical private total,
 symcheck_sound check ->models pred nl rho s w ->bounded_state n s ->
 map snd tags=h(freeze s) ->below n(terms_vars env) ->below n(arguments_vars es) ->
 trace_addresses_exposed rho(h(freeze s))total reads ->argument_locals_covered(gamma(freeze s))env es ->
 argument_reads rho env w es values reads ->
 heap_meaning pred rho(partition_side true tags)(wmem w)logical ->
 heap_meaning pred rho(partition_side false tags)(wmem w)private ->
 disjoint logical private ->joins logical private total ->subperm total(wperm w) ->
 exists rho' path,agrees_below n rho rho' /\In path(expand_refining_arguments check s env es n) /\
 refined_arguments_hold rho' path /\models pred nl rho'(refined_context path)w /\
 terms_denote rho'(refined_arguments path)=values /\
 heap_meaning pred rho'(h(freeze(refined_context path)))(wmem w)(trace_footprint total reads) /\
 trace_addresses_visible rho'(h(freeze(refined_context path)))reads /\
 map snd(read_result_tags tags(h(freeze(refined_context path))))=h(freeze(refined_context path)) /\
 heap_meaning pred rho'(partition_side false(read_result_tags tags(h(freeze(refined_context path)))))(wmem w)private.
Proof.
 intros pred nl rho check s w tags env n values reads logical private total Sound Model Bound Shape Env Vars
 Exposure Locals Trace L P D J Sub.
 assert(heap_meaning pred rho(h(freeze s))(wmem w)total)as Heap by(rewrite <-Shape; eapply partition_heap_join; eassumption).
 destruct(@refining_arguments_exposed_footprint es pred nl rho check s w env n values reads total
 Sound Model Bound Env Vars Exposure Locals Trace Heap Sub)as[rho'[path[A[Member[Tests[Out[Values[Exact Seen]]]]]]]].
 destruct(@refining_arguments_preserve_private pred nl rho rho' check s w tags env es n path logical private
 Shape Bound A Member Out L P)as[Erasure Private].
 exists rho',path; split; [exact A|]; split; [exact Member|]; split; [exact Tests|]; split; [exact Out|].
 split; [exact Values|]; split; [exact Exact|]; split; [exact Seen|]; split; assumption.
Qed.
