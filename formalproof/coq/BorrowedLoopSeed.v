From Coq Require Import List Arith Lia Bool.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes PredicateConsume ProductionBinders WriteBounds QuantifiedSupport ReadCPS
 ResourceFilter Havoc TaggedHeapPartition BorrowedAccessWrite BorrowedAccessBounds.
Import ListNotations.
Set Implicit Arguments.
Record borrowed_seed := BorrowedSeed {
 borrowed_seed_tags:tagged_resources; borrowed_seed_state:state; borrowed_seed_next:nat
}.
Definition borrowed_loop_seed keep selected tags s n :=
 let '(hs,next):=havoc_heap selected(filter keep(partition_side true tags))n in
 let out_tags:=map(fun r=>(true,r))hs++map(fun r=>(false,r))(partition_side false tags)in
 BorrowedSeed out_tags(State(Snapshot false [] (map snd out_tags) [] (gamma(freeze s))(pi(freeze s)))(vcs s))next.
Theorem borrowed_loop_seed_sound keep selected pred nl rho tags s n w owned borrowed :
 bounded_state n s ->map snd tags=h(freeze s) ->
 havoc_heap_meaning selected pred rho(filter keep(partition_side true tags))(wmem w)owned ->
 heap_meaning pred rho(partition_side false tags)(wmem w)borrowed ->disjoint owned borrowed ->subperm(union_perm owned borrowed)(wperm w) ->
 env_matches rho(gamma(freeze s))(wenv w) ->Forall(fun P=>prop_meaning P rho)(pi(freeze s)) ->
 exists rho',agrees_below n rho rho' /\n<=borrowed_seed_next(borrowed_loop_seed keep selected tags s n) /\
 models pred nl rho'(borrowed_seed_state(borrowed_loop_seed keep selected tags s n))w /\
 heap_wf(freeze(borrowed_seed_state(borrowed_loop_seed keep selected tags s n))) /\
 bounded_state(borrowed_seed_next(borrowed_loop_seed keep selected tags s n))(borrowed_seed_state(borrowed_loop_seed keep selected tags s n)) /\
 tagged_access_model pred rho' w(borrowed_seed_tags(borrowed_loop_seed keep selected tags s n))owned borrowed.
Proof.
 intros Bs Shape Own Borrow Apart Sub Env Path.
 assert(below n(access_vars tags))as Tags by(unfold access_vars; rewrite Shape; apply bound_h,Bs).
 assert(below n(flat_map resource_vars(filter keep(partition_side true tags))))as Bh
 by(apply filtered_resources_bounded,partition_side_bounded,Tags).
 destruct(@havoc_heap_realizes(filter keep(partition_side true tags))selected pred rho n(wmem w)owned Bh Own)as[rho'[Agree Heap]].
 pose proof(@havoc_heap_monotone(filter keep(partition_side true tags))selected n)as Le.
 pose proof(@havoc_heap_bounded(filter keep(partition_side true tags))selected n Bh)as Bound.
 unfold borrowed_loop_seed; destruct(havoc_heap selected(filter keep(partition_side true tags))n)as[hs next]eqn:E; cbn in Heap,Le,Bound|-*.
 set(out_tags:=map(fun r=>(true,r))hs++map(fun r=>(false,r))(partition_side false tags)).
 assert(heap_meaning pred rho'(partition_side false tags)(wmem w)borrowed)as Borrow'.
 { apply(@heap_agree pred rho rho'(partition_side false tags)(bounded_agreement(@partition_side_bounded n tags false Tags)Agree)),Borrow. }
 assert(tagged_access_model pred rho' w out_tags owned borrowed)as Access.
 { unfold tagged_access_model,out_tags; rewrite !partition_side_app,!partition_side_repeated; cbn; rewrite app_nil_r; auto. }
 assert(below next(access_vars out_tags))as TagBound.
 { unfold access_vars,out_tags; rewrite map_app,!map_map; cbn; rewrite !map_id,flat_map_app.
   apply below_app; split; [exact Bound|eapply below_mono; [exact Le|apply partition_side_bounded,Tags]]. }
 assert(env_matches rho'(gamma(freeze s))(wenv w))as Env'.
 { apply Forall_forall; intros xt Member; apply Forall_forall with(x:=xt)in Env; [|exact Member].
   rewrite <-(@term_agree rho rho'(snd xt)); [exact Env|].
   apply bounded_agreement with(n:=n); [exact(@below_flat_member(nat*term)(fun xt=>term_vars(snd xt))n(gamma(freeze s))xt(bound_gamma Bs)Member)|exact Agree]. }
 assert(Forall(fun P=>prop_meaning P rho')(pi(freeze s)))as Path'.
 { apply Forall_forall; intros P Member; apply Forall_forall with(x:=P)in Path; [|exact Member].
   assert(agree_on(prop_vars P)rho rho')as Ap.
   { intros x H; symmetry; apply Agree,Bs; unfold snapshot_vars; repeat rewrite in_app_iff; right; right; right; left; apply in_flat_map; exists P; auto. }
   exact(proj1(prop_stable P Ap)Path). }
 exists rho'; split; [exact Agree|]. split; [exact Le|]. split.
 - split; [exists(union_perm owned borrowed); split; [exact Sub|apply tagged_access_full_heap,Access]|].
   split; [constructor|]. split; [exact Env'|]. split; [exact Path'|constructor].
 - split; [split; [constructor|reflexivity]|]. split; [|exact Access].
   unfold bounded_state,snapshot_vars; cbn. intros x H; repeat rewrite in_app_iff in H; cbn in H.
   destruct H as[Hh|[Hg|[Hp|[]]]]; [exact(TagBound x Hh)| |].
   + assert(x<n)by(apply(bound_gamma Bs); exact Hg); lia.
   + assert(x<n)by(apply Bs; unfold snapshot_vars; repeat rewrite in_app_iff; tauto); lia.
Qed.
Corollary borrowed_loop_seed_entry keep selected pred nl rho tags s n w owned borrowed :
 models pred nl rho s w ->bounded_state n s ->map snd tags=h(freeze s) ->tagged_access_model pred rho w tags owned borrowed ->
 exists retained rho',subperm retained owned /\agrees_below n rho rho' /\n<=borrowed_seed_next(borrowed_loop_seed keep selected tags s n) /\
 models pred nl rho'(borrowed_seed_state(borrowed_loop_seed keep selected tags s n))w /\
 heap_wf(freeze(borrowed_seed_state(borrowed_loop_seed keep selected tags s n))) /\
 bounded_state(borrowed_seed_next(borrowed_loop_seed keep selected tags s n))(borrowed_seed_state(borrowed_loop_seed keep selected tags s n)) /\
 tagged_access_model pred rho' w(borrowed_seed_tags(borrowed_loop_seed keep selected tags s n))retained borrowed.
Proof.
 intros Model Bound Shape[Owned[Borrow[Apart Sub]]].
 destruct(@filter_heap_subperm pred rho keep(partition_side true tags)(wmem w)owned Owned)as[retained[Included Heap]].
 destruct(@borrowed_loop_seed_sound keep selected pred nl rho tags s n w retained borrowed Bound Shape
 (@heap_implies_havoc_shape(filter keep(partition_side true tags))selected pred rho(wmem w)retained Heap)Borrow
 ltac:(intros a H B; apply(Apart a); [apply Included,H|exact B])
 ltac:(intros a[H|B]; apply Sub; [left; apply Included,H|right; exact B])
 (proj1(proj2(proj2 Model)))(proj1(proj2(proj2(proj2 Model)))))as[rho' Result].
 exists retained,rho'; split; assumption.
Qed.
