From Coq Require Import List Bool Arith Lia Sorting.Permutation.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes PredicateConsume ResourceCaseAlgebra IndexedSymbolicUnfold QuantifiedSupport.
Import ListNotations.
Set Implicit Arguments.
Lemma heap_permutation pred rho xs ys :Permutation xs ys ->forall m p,
 heap_meaning pred rho xs m p ->heap_meaning pred rho ys m p.
Proof.
 intro Perm; induction Perm; intros m p Heap; cbn in *.
 - exact Heap.
 - destruct Heap as[pa[pr[D[J[Head Tail]]]]]; exists pa,pr; split; [exact D|]. split; [exact J|]. split; [exact Head|apply IHPerm; exact Tail].
 - destruct Heap as[pa[pt[D[J[Head[pc[pr[Dt[Jt[Second Tail]]]]]]]]]].
   destruct(@frame_reassociate(resource_meaning pred rho y)(resource_meaning pred rho x)(heap_meaning pred rho l)
    m p pa pt pc pr D J Head Dt Jt Second Tail)as[Dr[Jr Rest]].
   exists pc,(union_perm pa pr); auto.
 - apply IHPerm2,IHPerm1,Heap.
Qed.
Definition tagged_resources :=list(bool*resource).
Definition partition_side side (xs:tagged_resources) :=map snd(filter(fun x=>Bool.eqb(fst x)side)xs).
Lemma partition_side_app side a b :partition_side side(a++b)=partition_side side a++partition_side side b.
Proof. unfold partition_side; rewrite filter_app,map_app; reflexivity. Qed.
Lemma partition_side_cons side tag r xs :partition_side side((tag,r)::xs)=
 if Bool.eqb tag side then r::partition_side side xs else partition_side side xs.
Proof. unfold partition_side; cbn; destruct(Bool.eqb tag side); reflexivity. Qed.
Lemma partition_permutation xs :Permutation(map snd xs)(partition_side true xs++partition_side false xs).
Proof.
 induction xs as[|[tag r]xs IH]; [constructor|]. destruct tag; cbn[map]; rewrite !partition_side_cons; cbn.
 - constructor; exact IH.
 - eapply Permutation_trans; [constructor; exact IH|apply Permutation_middle].
Qed.
Theorem partition_heap_join pred rho xs m logical private total :
 heap_meaning pred rho(partition_side true xs)m logical ->heap_meaning pred rho(partition_side false xs)m private ->
 disjoint logical private ->joins logical private total ->heap_meaning pred rho(map snd xs)m total.
Proof.
 intros L P D J; eapply heap_permutation; [apply Permutation_sym,partition_permutation|].
 apply resource_heap_append; exists logical,private; auto.
Qed.
Fixpoint remove_tagged_index index(xs:tagged_resources) :=match index,xs with
 |_,[]=>[]|0,_::rest=>rest|S index,r::rest=>r::remove_tagged_index index rest end.
Lemma remove_tagged_map index xs :map snd(remove_tagged_index index xs)=remove_unfold_index index(map snd xs).
Proof. revert index; induction xs; intros[|index]; cbn; auto; rewrite IHxs; reflexivity. Qed.
Lemma remove_tagged_prefix pre tag r post :remove_tagged_index(length pre)(pre++(tag,r)::post)=pre++post.
Proof. induction pre; cbn; [reflexivity|rewrite IHpre; reflexivity]. Qed.
Lemma partition_side_repeated side tag delta :partition_side side(map(fun r=>(tag,r))delta)=
 if Bool.eqb tag side then delta else [].
Proof. induction delta; [destruct(Bool.eqb tag side); reflexivity|]. cbn[map]; rewrite partition_side_cons,IHdelta; destruct(Bool.eqb tag side); reflexivity. Qed.
Definition replace_tagged_resource index tag delta xs :=map(fun r=>(tag,r))delta++remove_tagged_index index xs.
Lemma replacement_resource_shape index tag delta xs :map snd(replace_tagged_resource index tag delta xs)=
 delta++remove_unfold_index index(map snd xs).
Proof. unfold replace_tagged_resource; rewrite map_app,map_map,remove_tagged_map; cbn; rewrite map_id; reflexivity. Qed.
Lemma replacement_same_side side index delta xs :partition_side side(replace_tagged_resource index side delta xs)=
 delta++partition_side side(remove_tagged_index index xs).
Proof. unfold replace_tagged_resource; rewrite partition_side_app,partition_side_repeated; destruct side; reflexivity. Qed.
Lemma replacement_other_side side index delta xs :partition_side(negb side)(replace_tagged_resource index side delta xs)=
 partition_side(negb side)(remove_tagged_index index xs).
Proof. unfold replace_tagged_resource; rewrite partition_side_app,partition_side_repeated; destruct side; reflexivity. Qed.
Lemma selected_other_side index side r xs :nth_error xs index=Some(side,r) ->
 partition_side(negb side)(remove_tagged_index index xs)=partition_side(negb side)xs.
Proof.
 intro Selected; apply nth_error_split in Selected as[pre[post[Eq Len]]]; subst xs index.
 rewrite remove_tagged_prefix,!partition_side_app,partition_side_cons; destruct side; reflexivity.
Qed.
Lemma selected_same_side index side id args xs :nth_error xs index=Some(side,Predicate id args) ->
 exists position,nth_error(partition_side side xs)position=Some(Predicate id args) /\
 remove_unfold_index position(partition_side side xs)=partition_side side(remove_tagged_index index xs).
Proof.
 intro Selected; apply nth_error_split in Selected as[pre[post[Eq Len]]]; subst xs index.
 rewrite remove_tagged_prefix,!partition_side_app,partition_side_cons.
 exists(length(partition_side side pre)); destruct side; cbn; split.
 - rewrite nth_error_app2; [rewrite Nat.sub_diag; reflexivity|lia].
 - rewrite remove_unfold_prefix; reflexivity.
 - rewrite nth_error_app2; [rewrite Nat.sub_diag; reflexivity|lia].
 - rewrite remove_unfold_prefix; reflexivity.
Qed.
Theorem selected_partition_frame pred rho m xs index side id args owned :
 nth_error xs index=Some(side,Predicate id args) ->heap_meaning pred rho(partition_side side xs)m owned ->
 exists pc rest,pred id(terms_denote rho args)m pc /\heap_meaning pred rho(partition_side side(remove_tagged_index index xs))m rest /\
 disjoint pc rest /\joins pc rest owned.
Proof.
 intros Selected Heap; destruct(@selected_same_side index side id args xs Selected)as[position[At Removed]].
 destruct(@indexed_predicate_frame pred rho(partition_side side xs)position id args m owned At Heap)as[pc[rest[Block[Frame[D J]]]]].
 exists pc,rest; rewrite <-Removed; auto.
Qed.
Lemma partition_side_member side xs r :In r(partition_side side xs) ->In r(map snd xs).
Proof.
 intro Member; apply in_map_iff in Member as[x[Eq In]]; apply filter_In in In as[In Test]; apply in_map_iff; exists x; auto.
Qed.
Lemma partition_side_bounded n xs side :below n(flat_map resource_vars(map snd xs)) ->below n(flat_map resource_vars(partition_side side xs)).
Proof.
 intros Bound x Member; apply in_flat_map in Member as[r[Member Vars]]; apply Bound,in_flat_map; exists r; split; [eapply partition_side_member; exact Member|exact Vars].
Qed.
Theorem partition_heap_join_sides pred rho xs m side target other total :
 heap_meaning pred rho(partition_side side xs)m target ->heap_meaning pred rho(partition_side(negb side)xs)m other ->
 disjoint target other ->joins target other total ->heap_meaning pred rho(map snd xs)m total.
Proof.
 destruct side; cbn; intros T O D J; [eapply partition_heap_join; eassumption|].
 eapply partition_heap_join; [exact O|exact T|intros x A B; exact(D x B A)|intro x; rewrite(J x); tauto].
Qed.
Lemma recover_production_prefix (delta old:list resource) :firstn(length(delta++old)-length old)(delta++old)=delta.
Proof. rewrite length_app,Nat.add_sub,firstn_app,firstn_all,Nat.sub_diag; cbn; apply app_nil_r. Qed.
