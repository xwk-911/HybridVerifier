From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 PredicateConsume AllocationFacts Expand ControlExpansion AliasLoad InitializedLoadCoverage BoundReadExpressions
 RefiningLoad RefiningExpressions RefiningControl RefiningArguments RefiningHeapOrigin.
Import ListNotations.
Set Implicit Arguments.
Definition read_heap_origin old out := exists delta base,
 out=delta++base /\initialized_heap delta /\Forall2 resource_refines old base.
Lemma refined_initialized old new : Forall2 resource_refines old new ->initialized_heap old ->initialized_heap new.
Proof.
 intro R; induction R; intro Init; [constructor|]. inversion Init; subst; constructor; [|apply IHR; assumption].
 inversion H; subst; [assumption|contradiction].
Qed.
Lemma read_origin_refl hs : read_heap_origin hs hs.
Proof. exists [],hs; split; [reflexivity|split; [constructor|apply resources_refine_refl]]. Qed.
Lemma read_origin_trans old middle out : read_heap_origin old middle ->read_heap_origin middle out ->read_heap_origin old out.
Proof.
 intros[d1[b1[-> [I1 R1]]]][d2[b2[-> [I2 R2]]]].
 destruct(@resources_refine_split d1 b1 b2 R2)as[d1'[b1'[-> [Rd Rb]]]].
 exists(d2++d1'),b1'; split; [apply app_assoc|]. split.
 - apply Forall_app; split; [exact I2|eapply refined_initialized; eassumption].
 - eapply resources_refine_trans; eassumption.
Qed.
Lemma read_origin_delta_initialized old out : read_heap_origin old out ->initialized_heap(refinement_delta old out).
Proof.
 intros[delta[base[-> [Init Refines]]]]; pose proof(resources_refine_length Refines)as Len.
 unfold refinement_delta; rewrite length_app.
 replace(length delta+length base-length old)with(length delta)by lia.
 rewrite firstn_app,firstn_all,Nat.sub_diag; cbn; rewrite app_nil_r; exact Init.
Qed.
Lemma refining_load_read_origin check s a T n p : In p(expand_refining_load check s a T n) ->
 read_heap_origin(h(freeze s))(h(freeze(refining_state p))).
Proof.
 intro Member; apply in_app_iff in Member as[Old|New].
 - apply in_map_iff in Old as[q[<- Member]]. exists(expanded_delta(path_out q)),(h(freeze s)); split; [reflexivity|].
   split; [eapply alias_load_delta_initialized; exact Member|apply resources_refine_refl].
 - apply in_map_iff in New as[[b hs][<- Member]]; exists [],hs; split; [reflexivity|].
   split; [constructor|eapply unknown_candidate_refines; exact Member].
Qed.
Theorem refining_expr_read_origin e : forall check s n p,In p(expand_refining_expr check s e n) ->
 read_heap_origin(h(freeze s))(h(freeze(refining_state p))).
Proof.
 induction e as[t|x T|e IH T|op e IH|op a IHa b IHb]; intros check s n p Member; cbn in Member.
 - destruct Member as[<-|[]]; apply read_origin_refl.
 - destruct(get_local x(gamma(freeze s))); [eapply refining_load_read_origin; eassumption|contradiction].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   eapply read_origin_trans; [eapply IH; exact Head|cbn; eapply refining_load_read_origin; exact Tail].
 - apply in_map_iff in Member as[head[<- Head]]; exact(IH check s n head Head).
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   eapply read_origin_trans; [eapply IHa; exact Head|cbn; eapply IHb; exact Tail].
Qed.
Theorem refining_control_read_origin e : forall check s n p,In p(expand_refining_control check s e n) ->
 read_heap_origin(h(freeze s))(h(freeze(refining_state p))).
Proof.
 induction e as[e|g IHg a IHa b IHb|op e IH|op a IHa b IHb|e IH T]; intros check s n p Member; cbn in Member.
 - eapply refining_expr_read_origin; eassumption.
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_app_iff in Tail as[A|B].
   + apply in_map_iff in A as[tail[<- Tail]]; eapply read_origin_trans; [eapply IHg; exact Head|cbn; eapply IHa; exact Tail].
   + apply in_map_iff in B as[tail[<- Tail]]; eapply read_origin_trans; [eapply IHg; exact Head|cbn; eapply IHb; exact Tail].
 - apply in_map_iff in Member as[head[<- Head]]; exact(IH check s n head Head).
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   eapply read_origin_trans; [eapply IHa; exact Head|cbn; eapply IHb; exact Tail].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   eapply read_origin_trans; [eapply IH; exact Head|cbn; eapply refining_load_read_origin; exact Tail].
Qed.
Theorem refining_arguments_read_origin es : forall check s env n p,In p(expand_refining_arguments check s env es n) ->
 read_heap_origin(h(freeze s))(h(freeze(refined_context p))).
Proof.
 induction es as[|e es IH]; intros check s env n p Member; cbn in Member.
 - destruct Member as[<-|[]]; apply read_origin_refl.
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   eapply read_origin_trans; [|cbn; eapply IH; exact Tail].
   unfold expand_refining_bound in Head; destruct(resolve_bound_expr env e); [eapply refining_control_read_origin; exact Head|contradiction].
Qed.
Theorem refining_arguments_delta_initialized check s env es n p : In p(expand_refining_arguments check s env es n) ->
 initialized_heap(refinement_delta(h(freeze s))(h(freeze(refined_context p)))).
Proof. intro Member; apply read_origin_delta_initialized; eapply refining_arguments_read_origin; exact Member. Qed.

Lemma initialized_heap_exact pred rho hs m p a : initialized_heap hs ->heap_meaning pred rho hs m p ->
 (p a <->exists b T v,In(Storage(Cell b T(Some v)))hs /\denote rho b=a).
Proof.
 intros Shape Heap; split.
 - intro Own; destruct(@initialized_heap_owns_cell pred rho hs m p a Shape Heap Own)as[b[T[v[Member[Equal Read]]]]].
   exists b,T,v; auto.
 - intros[b[T[v[Member <-]]]].
   destruct(@heap_resource_members pred rho hs m p Heap(Storage(Cell b T(Some v)))Member)as[pr[Sub[N[Read Foot]]]].
   apply Sub,Foot; reflexivity.
Qed.
Theorem initialized_heap_footprint_unique pred rho hs m p q :
 initialized_heap hs ->heap_meaning pred rho hs m p ->heap_meaning pred rho hs m q ->forall a,p a <->q a.
Proof.
 intros Shape Hp Hq a; rewrite(@initialized_heap_exact pred rho hs m p a Shape Hp),(@initialized_heap_exact pred rho hs m q a Shape Hq); reflexivity.
Qed.
