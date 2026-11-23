From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions
 Expand ControlExpansion AliasLoad RefiningLoad RefiningHeapOrigin RefiningDelta.
Import ListNotations.
Set Implicit Arguments.
Definition resource_read_address rho reads r :=match r with
 |Storage c=>In(denote rho(address c))reads|Predicate _ _=>False end.
Definition traced_heap_origin rho old out reads :=exists delta base,
 out=delta++base /\Forall2 resource_refines old base /\Forall(resource_read_address rho reads)delta.
Lemma traced_origin_refl rho hs reads :traced_heap_origin rho hs hs reads.
Proof. exists [],hs; split; [reflexivity|split; [apply resources_refine_refl|constructor]]. Qed.
Lemma refined_read_addresses rho reads old new :Forall2 resource_refines old new ->
 Forall(resource_read_address rho reads)old ->Forall(resource_read_address rho reads)new.
Proof.
 intro Ref; induction Ref; intro Addresses; [constructor|]. inversion Addresses; subst; constructor; [|apply IHRef; assumption].
 inversion H; subst; assumption.
Qed.
Lemma read_addresses_mono rho a b hs : (forall x,In x a ->In x b) ->
 Forall(resource_read_address rho a)hs ->Forall(resource_read_address rho b)hs.
Proof. intros Sub H; induction H; constructor; [destruct x; cbn in *; auto|exact IHForall]. Qed.
Lemma traced_origin_trans rho old middle out head tail :
 traced_heap_origin rho old middle head ->traced_heap_origin rho middle out tail ->
 traced_heap_origin rho old out(head++tail).
Proof.
 intros[d1[b1[-> [R1 A1]]]][d2[b2[-> [R2 A2]]]].
 destruct(@resources_refine_split d1 b1 b2 R2)as[d1'[b1'[-> [Rd Rb]]]].
 exists(d2++d1'),b1'; split; [apply app_assoc|]; split; [eapply resources_refine_trans; eassumption|].
 apply Forall_app; split.
 - eapply read_addresses_mono; [intros; apply in_or_app; right; eassumption|exact A2].
 - eapply read_addresses_mono; [intros; apply in_or_app; left; eassumption|].
   eapply refined_read_addresses; eassumption.
Qed.
Lemma traced_origin_delta rho old out reads :traced_heap_origin rho old out reads ->
 Forall(resource_read_address rho reads)(refinement_delta old out).
Proof.
 intros[d[b[-> [Ref Addr]]]]; pose proof(resources_refine_length Ref)as Len.
 unfold refinement_delta; rewrite length_app; replace(length d+length b-length old)with(length d)by lia.
 rewrite firstn_app,firstn_all,Nat.sub_diag; cbn; rewrite app_nil_r; exact Addr.
Qed.
Theorem refining_load_traced_origin rho check s a T n p :In p(expand_refining_load check s a T n) ->
 traced_heap_origin rho(h(freeze s))(h(freeze(refining_state p)))[denote rho a].
Proof.
 intro Member; apply in_app_iff in Member as[Old|New].
 - apply in_map_iff in Old as[q[<- Member]].
   exists(expanded_delta(path_out q)),(h(freeze s)); split; [reflexivity|]; split; [apply resources_refine_refl|].
   unfold expand_alias_load in Member; destruct(expand_lookup check(pi(freeze s))a T(h(freeze s))).
   + destruct Member as[<-|[]]; constructor.
   + apply in_app_iff in Member as[Reuse|[<-|[]]].
     * destruct(@alias_candidate_witness _ a T n q Reuse)as[b[v[In ->]]]; constructor.
     * constructor; [left; reflexivity|constructor].
 - apply in_map_iff in New as[[b hs][<- Member]]. exists [],hs; split; [reflexivity|]; split.
   + eapply unknown_candidate_refines; exact Member.
   + constructor.
Qed.
