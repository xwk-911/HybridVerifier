From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 PredicateConsume ResourceProduction Expand ControlExpansion AliasLoad BoundReadExpressions
 RefiningLoad RefiningExpressions RefiningControl RefiningArguments SourceArgumentCompilation.
Import ListNotations.
Set Implicit Arguments.

(* The old cell may become more informative, but remains the same owner. *)
Inductive resource_refines : resource->resource->Prop :=
 | RRef_same r : resource_refines r r
 | RRef_value a T v : resource_refines(Storage(Cell a T None))(Storage(Cell a T(Some v))).
Lemma resource_refines_trans a b c : resource_refines a b ->resource_refines b c ->resource_refines a c.
Proof. intros A B; inversion A; subst; [exact B|inversion B; subst; constructor]. Qed.
Lemma resource_refines_forget pred rho old new m p :
 resource_refines old new ->resource_meaning pred rho new m p ->resource_meaning pred rho old m p.
Proof.
 intros R; inversion R; subst; [auto|]. intros[N[Read Foot]]; split; [exact N|].
 split; [exists(Some(denote rho v)); exact Read|exact Foot].
Qed.
Lemma resources_refine_refl hs : Forall2 resource_refines hs hs.
Proof. induction hs; constructor; [constructor|assumption]. Qed.
Lemma resources_refine_trans xs ys zs :
 Forall2 resource_refines xs ys ->Forall2 resource_refines ys zs ->Forall2 resource_refines xs zs.
Proof.
 intro A; revert zs; induction A; intros zs B; inversion B; subst; constructor; eauto using resource_refines_trans.
Qed.
Lemma resources_refine_length xs ys : Forall2 resource_refines xs ys ->length xs=length ys.
Proof. intro R; induction R; cbn; congruence. Qed.
Lemma resources_refine_split xs ys out : Forall2 resource_refines(xs++ys)out ->
 exists left right,out=left++right /\Forall2 resource_refines xs left /\Forall2 resource_refines ys right.
Proof.
 revert out; induction xs as[|x xs IH]; intros out R.
 - exists [],out; split; [reflexivity|split; [constructor|exact R]].
 - inversion R; subst; match goal with H:Forall2 _ (xs++ys) ?tail|-_=>
   destruct(IH tail H)as[left[right[-> [A B]]]] end.
   exists(y::left),right; split; [reflexivity|split; [constructor; assumption|exact B]].
Qed.
Lemma resources_refine_forget pred rho old new m p :
 Forall2 resource_refines old new ->heap_meaning pred rho new m p ->heap_meaning pred rho old m p.
Proof.
 intro R; revert p; induction R; intros p Heap; [exact Heap|].
 destruct Heap as[pr[pt[D[J[Head Tail]]]]]; exists pr,pt; split; [exact D|]. split; [exact J|].
 split; [eapply resource_refines_forget; eassumption|apply IHR,Tail].
Qed.
Definition extends_refined_heap old out := exists delta base,out=delta++base /\Forall2 resource_refines old base.
Lemma refined_heap_refl hs : extends_refined_heap hs hs.
Proof. exists [],hs; split; [reflexivity|apply resources_refine_refl]. Qed.
Lemma refined_heap_add delta hs : extends_refined_heap hs(delta++hs).
Proof. exists delta,hs; split; [reflexivity|apply resources_refine_refl]. Qed.
Lemma refined_heap_trans old middle out :
 extends_refined_heap old middle ->extends_refined_heap middle out ->extends_refined_heap old out.
Proof.
 intros[d1[b1[-> R1]]][d2[b2[-> R2]]].
 destruct(@resources_refine_split d1 b1 b2 R2)as[d1'[b1'[-> [Rd Rb]]]].
 exists(d2++d1'),b1'; split; [apply app_assoc|eapply resources_refine_trans; eassumption].
Qed.
Lemma unknown_candidate_refines hs T v b out :
 In(b,out)(unknown_load_candidates hs T v) ->Forall2 resource_refines hs out.
Proof.
 intro Member; destruct(@unknown_candidate_witness hs T v b out Member)as[pre[post[-> ->]]].
 apply Forall2_app; [apply resources_refine_refl|]. constructor; [constructor|apply resources_refine_refl].
Qed.

(* The boundary is computable from list lengths; no symbolic-address equality
   oracle, predicate precision, or arbitrary set subtraction is used. *)
Definition refinement_delta (old out:list resource) := firstn(length out-length old)out.
Definition refinement_base (old out:list resource) := skipn(length out-length old)out.
Theorem refined_heap_partition old out : extends_refined_heap old out ->
 out=refinement_delta old out++refinement_base old out /\
 Forall2 resource_refines old(refinement_base old out).
Proof.
 intros[delta[base[-> R]]]; pose proof(resources_refine_length R)as Len.
 unfold refinement_delta,refinement_base; rewrite length_app.
 replace(length delta+length base-length old)with(length delta)by lia.
 rewrite firstn_app,skipn_app,firstn_all,skipn_all,Nat.sub_diag; cbn; rewrite app_nil_r.
 split; [reflexivity|exact R].
Qed.
Theorem refined_heap_partition_meaning pred rho old out m p :
 extends_refined_heap old out ->heap_meaning pred rho out m p ->
 exists pd pb,heap_meaning pred rho(refinement_delta old out)m pd /\
 heap_meaning pred rho(refinement_base old out)m pb /\heap_meaning pred rho old m pb /\
 disjoint pd pb /\joins pd pb p.
Proof.
 intros Origin Heap; destruct(refined_heap_partition Origin)as[Parts Refines].
 rewrite Parts in Heap.
 destruct(@heap_append_split pred rho(refinement_delta old out)(refinement_base old out)m p Heap)
 as[pd[pb[Delta[Base[Apart Join]]]]].
 exists pd,pb; split; [exact Delta|]. split; [exact Base|].
 split; [eapply resources_refine_forget; eassumption|auto].
Qed.

Lemma refining_load_origin check s a T n p : In p(expand_refining_load check s a T n) ->
 extends_refined_heap(h(freeze s))(h(freeze(refining_state p))).
Proof.
 intro Member; apply in_app_iff in Member as[Old|New].
 - apply in_map_iff in Old as[q[<- Member]]; apply refined_heap_add.
 - apply in_map_iff in New as[[b hs][<- Member]]; exists [],hs; split; [reflexivity|].
   eapply unknown_candidate_refines; eassumption.
Qed.
Theorem refining_expr_origin e : forall check s n p,In p(expand_refining_expr check s e n) ->
 extends_refined_heap(h(freeze s))(h(freeze(refining_state p))).
Proof.
 induction e as[t|x T|e IH T|op e IH|op a IHa b IHb]; intros check s n p Member; cbn in Member.
 - destruct Member as[<-|[]]; apply refined_heap_refl.
 - destruct(get_local x(gamma(freeze s))); [eapply refining_load_origin; eassumption|contradiction].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   eapply refined_heap_trans; [eapply IH; exact Head|cbn; eapply refining_load_origin; exact Tail].
 - apply in_map_iff in Member as[head[<- Head]]; exact(IH check s n head Head).
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   eapply refined_heap_trans; [eapply IHa; exact Head|cbn; eapply IHb; exact Tail].
Qed.
Theorem refining_control_origin e : forall check s n p,In p(expand_refining_control check s e n) ->
 extends_refined_heap(h(freeze s))(h(freeze(refining_state p))).
Proof.
 induction e as[e|g IHg a IHa b IHb|op e IH|op a IHa b IHb|e IH T]; intros check s n p Member; cbn in Member.
 - eapply refining_expr_origin; eassumption.
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_app_iff in Tail as[A|B].
   + apply in_map_iff in A as[tail[<- Tail]]; eapply refined_heap_trans; [eapply IHg; exact Head|cbn; eapply IHa; exact Tail].
   + apply in_map_iff in B as[tail[<- Tail]]; eapply refined_heap_trans; [eapply IHg; exact Head|cbn; eapply IHb; exact Tail].
 - apply in_map_iff in Member as[head[<- Head]]; exact(IH check s n head Head).
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   eapply refined_heap_trans; [eapply IHa; exact Head|cbn; eapply IHb; exact Tail].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   eapply refined_heap_trans; [eapply IH; exact Head|cbn; eapply refining_load_origin; exact Tail].
Qed.
Lemma refining_bound_origin check s env e n p : In p(expand_refining_bound check s env e n) ->
 extends_refined_heap(h(freeze s))(h(freeze(refining_state p))).
Proof.
 unfold expand_refining_bound; destruct(resolve_bound_expr env e); intro Member;
 [eapply refining_control_origin; eassumption|contradiction].
Qed.
Theorem refining_arguments_origin es : forall check s env n p,In p(expand_refining_arguments check s env es n) ->
 extends_refined_heap(h(freeze s))(h(freeze(refined_context p))).
Proof.
 induction es as[|e es IH]; intros check s env n p Member; cbn in Member.
 - destruct Member as[<-|[]]; apply refined_heap_refl.
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   eapply refined_heap_trans; [eapply refining_bound_origin; exact Head|cbn; eapply IH; exact Tail].
Qed.
Theorem refining_arguments_footprints pred rho check s env es n path m owned :
 In path(expand_refining_arguments check s env es n) ->heap_meaning pred rho(h(freeze(refined_context path)))m owned ->
 exists added retained,
 heap_meaning pred rho(refinement_delta(h(freeze s))(h(freeze(refined_context path))))m added /\
 heap_meaning pred rho(refinement_base(h(freeze s))(h(freeze(refined_context path))))m retained /\
 heap_meaning pred rho(h(freeze s))m retained /\disjoint added retained /\joins added retained owned.
Proof.
 intros Member Heap; eapply refined_heap_partition_meaning; [eapply refining_arguments_origin; exact Member|exact Heap].
Qed.
