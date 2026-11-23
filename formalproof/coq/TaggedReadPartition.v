From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions
 PredicateConsume Consolidate ResourceCaseAlgebra SourceArgumentCompilation QuantifiedSupport ProductionBinders
 InitializedLoadCoverage RefiningHeapOrigin RefiningDelta ReadAddressExposure ExpressionReadFootprint
 GuardedResourceViews TaggedHeapPartition TaggedHeapRefinement TracedHeapOrigin.
Import ListNotations.
Set Implicit Arguments.
Lemma traced_delta_owned_reads pred rho old out reads m pd :
 traced_heap_origin rho old out reads ->initialized_heap(refinement_delta old out) ->
 heap_meaning pred rho(refinement_delta old out)m pd ->forall x,pd x ->In x reads.
Proof.
 intros Origin Init Heap x Own.
 destruct(@initialized_heap_owns_cell pred rho _ m pd x Init Heap Own)as[a[T[v[Member[Equal Read]]]]].
 pose proof(traced_origin_delta Origin)as Addresses.
 apply Forall_forall with(x:=Storage(Cell a T(Some v)))in Addresses; [cbn in Addresses; congruence|exact Member].
Qed.
Lemma exposed_delta_disjoint pred rho old out reads m pd pb total :
 traced_heap_origin rho old out reads ->initialized_heap(refinement_delta old out) ->
 trace_addresses_exposed rho old total reads ->
 heap_meaning pred rho(refinement_delta old out)m pd ->
 heap_meaning pred rho(refinement_base old out)m pb ->disjoint pd pb ->disjoint pd total.
Proof.
 intros Origin Init Exposure Delta Base D x Added Owned.
 pose proof(@traced_delta_owned_reads pred rho old out reads m pd Origin Init Delta x Added)as Read.
 destruct(Exposure x Read Owned)as[b[T[c[Member Equal]]]].
 destruct Origin as[ds[bs[Shape[Ref Addresses]]]].
 assert(extends_refined_heap old out)as Extended by(exists ds,bs; auto).
 destruct(refined_heap_partition Extended)as[Parts Refined].
 destruct(@refined_storage_member old(refinement_base old out)b T c Refined Member)as[c' Stored].
 apply(D x Added); rewrite <-Equal.
 exact(@Consolidate.heap_storage_footprint pred rho _ (Cell b T c')m pb Base Stored).
Qed.
Definition read_added_permission total reads :permission :=fun x=>In x reads /\~total x.
Definition read_logical_permission logical total reads :=union_perm(read_added_permission total reads)logical.
Theorem tagged_read_partition pred rho tags out reads m logical private total observed :
 traced_heap_origin rho(map snd tags)out reads ->initialized_heap(refinement_delta(map snd tags)out) ->
 trace_addresses_exposed rho(map snd tags)total reads ->trace_addresses_visible rho out reads ->
 heap_meaning pred rho(partition_side true tags)m logical ->
 heap_meaning pred rho(partition_side false tags)m private ->disjoint logical private ->joins logical private total ->
 heap_meaning pred rho out m observed ->
 map snd(read_result_tags tags out)=out /\
 heap_meaning pred rho(partition_side true(read_result_tags tags out))m(read_logical_permission logical total reads) /\
 heap_meaning pred rho(partition_side false(read_result_tags tags out))m private /\
 disjoint(read_logical_permission logical total reads)private /\
 joins(read_logical_permission logical total reads)private(trace_footprint total reads).
Proof.
 intros Origin Init Exposure Seen L P D J Heap.
 assert(extends_refined_heap(map snd tags)out)as Extended.
 { destruct Origin as[ds[bs[Shape[Ref Addresses]]]]; exists ds,bs; auto. }
 destruct(@refined_heap_partition_meaning pred rho(map snd tags)out m observed Extended Heap)
 as[pd[pb[Delta[Base[Old[Db Jb]]]]]].
 pose proof(@exposed_delta_disjoint pred rho(map snd tags)out reads m pd pb total Origin Init Exposure Delta Base Db)as Apart.
 destruct(refined_heap_partition Extended)as[Shape Ref].
 destruct(@refine_tags_fixed_partition pred rho tags _ m logical private pb Ref L P Base)as[NewL NewP].
 assert(heap_meaning pred rho out m(union_perm pd total))as Rebuilt.
 { rewrite Shape; apply resource_heap_append; exists pd,total; split; [exact Apart|]; split; [intro x; reflexivity|]; split; [exact Delta|].
   rewrite <-(@refine_tags_erasure tags _ Ref); eapply partition_heap_join; eassumption. }
 assert(forall x,In x reads ->union_perm pd total x)as ReadsOwned.
 { intros x Read; apply Forall_forall with(x:=x)in Seen; [|exact Read].
   destruct Seen as[b[T[c[Member Equal]]]]; rewrite <-Equal.
   exact(@Consolidate.heap_storage_footprint pred rho out(Cell b T c)m(union_perm pd total)Rebuilt Member). }
 assert(forall x,pd x <->read_added_permission total reads x)as Added.
 { intro x; split.
   - intro Own; split; [eapply traced_delta_owned_reads; eassumption|exact(Apart x Own)].
   - intros[Read Outside]; destruct(ReadsOwned x Read); [assumption|contradiction]. }
 split; [apply read_result_tags_erasure,Extended|]; split.
 - unfold read_result_tags; rewrite partition_side_app,partition_side_repeated; cbn.
   apply resource_heap_append; exists(read_added_permission total reads),logical; split.
   + intros x H A; apply(proj2 H); apply(J x); left; exact A.
   + split; [intro x; reflexivity|]; split; [eapply heap_footprint_equivalent; [exact Added|exact Delta]|exact NewL].
 - split.
   + unfold read_result_tags; rewrite partition_side_app,partition_side_repeated; cbn; exact NewP.
   + split.
     * intros x [New|Previous] Private; [apply(proj2 New); apply(J x); right; exact Private|exact(D x Previous Private)].
     * intro x; unfold trace_footprint,read_logical_permission,union_perm; split.
       -- intros[Previous|Read].
          ++ apply(J x)in Previous; tauto.
          ++ destruct(ReadsOwned x Read)as[New|Previous]; [left; left; apply Added,New|apply(J x)in Previous; tauto].
       -- intros[[[Read Outside]|Previous]|Private]; [right; exact Read|left; apply(J x); left; exact Previous|left; apply(J x); right; exact Private].
Qed.

From HybridQCP Require Import BoundReadExpressions ReadArguments ArgumentCoverage ArgumentReadFootprint
 RefiningArguments TracedReadReflection ReadTraceDeterminism.
Theorem refining_arguments_tagged_partition pred nl rho rho' check s w tags env es n path values reads logical private total :
 symcheck_sound check ->map snd tags=h(freeze s) ->bounded_state n s ->agrees_below n rho rho' ->
 below n(terms_vars env) ->below n(arguments_vars es) ->argument_reads rho env w es values reads ->
 trace_addresses_exposed rho(h(freeze s))total reads ->
 In path(expand_refining_arguments check s env es n) ->refined_arguments_hold rho' path ->
 models pred nl rho'(refined_context path)w ->trace_addresses_visible rho'(h(freeze(refined_context path)))reads ->
 heap_meaning pred rho(partition_side true tags)(wmem w)logical ->
 heap_meaning pred rho(partition_side false tags)(wmem w)private ->disjoint logical private ->joins logical private total ->
 map snd(read_result_tags tags(h(freeze(refined_context path))))=h(freeze(refined_context path)) /\
 heap_meaning pred rho'(partition_side true(read_result_tags tags(h(freeze(refined_context path)))))(wmem w)(read_logical_permission logical total reads) /\
 heap_meaning pred rho'(partition_side false(read_result_tags tags(h(freeze(refined_context path)))))(wmem w)private /\
 disjoint(read_logical_permission logical total reads)private /\
 joins(read_logical_permission logical total reads)private(trace_footprint total reads).
Proof.
 intros Sound Shape Bound Agree Env Vars Trace Exposure Member Tests Model Seen L P D J.
 destruct(@refining_arguments_traced_reflect es pred nl rho' check s w env n path Sound Member Tests Model)as[actual[Actual Origin]].
 pose proof(@argument_reads_agree rho env w es values reads Trace n rho' Env Vars Agree)as Trace'.
 destruct(@argument_reads_deterministic rho' env w es values reads Trace' _ _ Actual)as[Value Equal]; subst actual.
 destruct(proj1 Model)as[observed[Sub Heap]].
 eapply tagged_read_partition; [rewrite Shape; exact Origin|rewrite Shape; eapply refining_arguments_delta_initialized; exact Member| |exact Seen| | |exact D|exact J|exact Heap].
 - rewrite Shape; intros x Read Own; eapply visible_address_agree; [apply bound_h,Bound|exact Agree|apply Exposure; assumption].
 - apply(@heap_agree pred rho rho' _ (bounded_agreement (@partition_side_bounded n tags true
     (eq_ind_r (fun hs=>below n(flat_map resource_vars hs))(bound_h Bound) Shape)) Agree)),L.
 - apply(@heap_agree pred rho rho' _ (bounded_agreement (@partition_side_bounded n tags false
     (eq_ind_r (fun hs=>below n(flat_map resource_vars hs))(bound_h Bound) Shape)) Agree)),P.
Qed.
Theorem exposed_arguments_fixed_partition es :forall pred nl rho check s w tags env n values reads logical private total,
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
 heap_meaning pred rho'(partition_side true(read_result_tags tags(h(freeze(refined_context path)))))(wmem w)(read_logical_permission logical total reads) /\
 heap_meaning pred rho'(partition_side false(read_result_tags tags(h(freeze(refined_context path)))))(wmem w)private /\
 disjoint(read_logical_permission logical total reads)private /\
 joins(read_logical_permission logical total reads)private(trace_footprint total reads).
Proof.
 intros pred nl rho check s w tags env n values reads logical private total Sound Model Bound Shape Env Vars
 Exposure Locals Trace L P D J Sub.
 destruct(@exposed_arguments_fixed_private es pred nl rho check s w tags env n values reads logical private total
 Sound Model Bound Shape Env Vars Exposure Locals Trace L P D J Sub)
 as[rho'[path[A[Member[Tests[Out[Values[Exact[Seen Rest]]]]]]]]].
 exists rho',path; split; [exact A|]; split; [exact Member|]; split; [exact Tests|]; split; [exact Out|].
 split; [exact Values|]; split; [exact Exact|]; split; [exact Seen|].
 eapply refining_arguments_tagged_partition; eassumption.
Qed.

From HybridQCP Require Import BranchCPS ProduceCPS CheckedArgumentExposure.
Theorem checked_arguments_fixed_partition pred nl rho check s w tags env es start logical private total values reads loc log Q final :
 symcheck_sound check ->models pred nl rho s w ->bounded_state start s ->map snd tags=h(freeze s) ->
 below start(terms_vars env) ->below start(arguments_vars es) ->
 heap_meaning pred rho(partition_side true tags)(wmem w)logical ->
 heap_meaning pred rho(partition_side false tags)(wmem w)private ->disjoint logical private ->joins logical private total ->
 subperm total(wperm w) ->argument_reads rho env w es values reads ->
 preserves_log Q ->check_argument_exposure pred s env es loc log Q=(true,final) ->log_valid pred nl final ->
 exists out ll rho' path,freeze out=freeze s /\Q out ll=(true,final) /\log_valid pred nl ll /\
 agrees_below start rho rho' /\In path(expand_refining_arguments check out env es start) /\refined_arguments_hold rho' path /\
 models pred nl rho'(refined_context path)w /\terms_denote rho'(refined_arguments path)=values /\
 heap_meaning pred rho'(h(freeze(refined_context path)))(wmem w)(trace_footprint total reads) /\
 trace_addresses_visible rho'(h(freeze(refined_context path)))reads /\
 map snd(read_result_tags tags(h(freeze(refined_context path))))=h(freeze(refined_context path)) /\
 heap_meaning pred rho'(partition_side true(read_result_tags tags(h(freeze(refined_context path)))))(wmem w)(read_logical_permission logical total reads) /\
 heap_meaning pred rho'(partition_side false(read_result_tags tags(h(freeze(refined_context path)))))(wmem w)private /\
 disjoint(read_logical_permission logical total reads)private /\
 joins(read_logical_permission logical total reads)private(trace_footprint total reads).
Proof.
 intros Sound Model Bound Shape Env Vars L P D J Sub Trace Keep Run Valid.
 assert(heap_meaning pred rho(h(freeze s))(wmem w)total)as Heap by(rewrite <-Shape; eapply partition_heap_join; eassumption).
 destruct(@check_argument_exposure_sound pred nl rho s w env es loc log Q final Model Keep Run Valid)
 as[out[ll[Freeze[[Locals Coverage][Step Input]]]]].
 destruct(@exposed_arguments_fixed_partition es pred nl rho check out w tags env start values reads logical private total Sound
  ltac:(unfold models; rewrite Freeze; exact Model)ltac:(unfold bounded_state; rewrite Freeze; exact Bound)
  ltac:(rewrite Freeze; exact Shape)Env Vars
  ltac:(rewrite Freeze; exact(Coverage total values reads Heap Trace))ltac:(rewrite Freeze; exact Locals)Trace L P D J Sub)
 as[rho'[path Result]].
 exists out,ll,rho',path; split; [exact Freeze|]; split; [exact Step|]; split; [exact Input|exact Result].
Qed.
