From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS ConditionalEval
 PredicateConsume ResourceProduction ProduceCPS ResourceCaseAlgebra.
Import ListNotations.
Set Implicit Arguments.
Definition partitioned_production pred nl rho w po pc old Q :=exists out pout delta ll lf,
 models pred nl rho out w /\heap_wf(freeze out) /\heap_meaning pred rho(h(freeze out))(wmem w)pout /\joins po pc pout /\
 h(freeze out)=delta++old /\heap_meaning pred rho delta(wmem w)pc /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Lemma pack_partitioned_production pred nl rho w po pc old Q out pout delta ll lf :
 models pred nl rho out w ->heap_wf(freeze out) ->heap_meaning pred rho(h(freeze out))(wmem w)pout ->joins po pc pout ->
 h(freeze out)=delta++old ->heap_meaning pred rho delta(wmem w)pc ->Q out ll=(true,lf) ->log_valid pred nl ll ->log_valid pred nl lf ->
 partitioned_production pred nl rho w po pc old Q.
Proof. intros; exists out,pout,delta,ll,lf; tauto. Qed.
Theorem produce_cps_partition_sound f :forall pred nl rho check s w po pc log Q final,
 symcheck_sound check ->models pred nl rho s w ->heap_wf(freeze s) ->
 heap_meaning pred rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
 production_meaning pred nl rho w f pc ->subperm pc(wperm w) ->disjoint pc po ->
 preserves_log Q ->produce_cps check s f log Q=(true,final) ->log_valid pred nl final ->
 partitioned_production pred nl rho w po pc(h(freeze s))Q.
Proof.
 induction f as[|P|r|n body IH|a IHa b IHb|a IHa b IHb|t a IHa b IHb];
 intros pred nl rho check s w po pc log Q final Sound Model Wf Old Subo Target Subc D Keep Run Valid; cbn in Run,Target.
 - eapply(@pack_partitioned_production pred nl rho w po pc(h(freeze s))Q s po[]log final); try eassumption.
   + intros x; split; [auto|]. intros[H|H]; [exact H|exfalso; exact(Target x H)].
   + reflexivity.
   + eapply continuation_input_valid; eauto.
 - destruct Target as[Pure Empty].
   eapply(@pack_partitioned_production pred nl rho w po pc(h(freeze s))Q(assume s P)po[]log final); try eassumption.
   + apply assume_models; auto.
   + intros x; split; [auto|]. intros[H|H]; [exact H|exfalso; exact(Empty x H)].
   + reflexivity.
   + eapply continuation_input_valid; eauto.
 - eapply(@pack_partitioned_production pred nl rho w po pc(h(freeze s))Q(produce_chunk s r)(union_perm pc po)[r]log final); try eassumption.
   + eapply produce_chunk_sound; [exact Model|]. exists po,pc; tauto.
   + exists pc,po; split; [exact D|]. split; [intro x; reflexivity|auto].
   + intro x; unfold union_perm; tauto.
   + reflexivity.
   + exists pc,(fun _=>False); split; [intros x H F; contradiction|]. split; [intro x; tauto|]. split; [exact Target|intros x F; contradiction].
   + eapply continuation_input_valid; eauto.
 - destruct Target as[N Body]; eapply(IH pred nl rho check(produce_nl s n)w po pc log Q final); eauto using produce_nl_sound,produce_nl_heap_wf.
 - destruct Target as[pa[pb[Dab[J[Ta Tb]]]]].
   assert(subperm pa(wperm w))as Sa by(intros x H; apply Subc,J; auto).
   assert(subperm pb(wperm w))as Sb by(intros x H; apply Subc,J; auto).
   assert(disjoint pa po)as Da by(intros x H; apply D; apply J; auto).
   assert(preserves_log(fun s1 ll=>produce_cps check s1 b ll Q))as Kb by(intros st ll v H; apply produce_cps_keeps_log; auto).
   destruct(IHa _ _ _ _ _ _ _ _ _ _ _ Sound Model Wf Old Subo Ta Sa Da Kb Run Valid)
    as(mid & pm & da & lm & fm & Mm & Wm & Hm & Jm & Em & Ha & Rb & Vlm & Vfm).
   assert(subperm pm(wperm w))as Sm by(intros x H; apply Jm in H; destruct H; auto).
   assert(disjoint pb pm)as Db.
   { intros x Hb Hmid; apply Jm in Hmid as[Ho|Ha']; [apply(D x); [apply J; auto|exact Ho]|exact(Dab x Ha' Hb)]. }
   destruct(IHb _ _ _ _ _ _ _ _ _ _ _ Sound Mm Wm Hm Sm Tb Sb Db Keep Rb Vfm)
    as(out & pout & db & ll & lf & Mo & Wo & Ho & Jo & Eo & Hb & K & Vl & Vf).
   eapply(@pack_partitioned_production pred nl rho w po pc(h(freeze s))Q out pout(db++da)ll lf); try eassumption.
   + intro x; rewrite(Jo x),(Jm x),(J x); tauto.
   + rewrite Eo,Em,app_assoc; reflexivity.
   + apply resource_heap_append; exists pb,pa; split; [intros x B A; exact(Dab x A B)|].
     split; [intro x; rewrite(J x); tauto|auto].
 - pose proof(@produce_cps_keeps_log b check s)as Bkeep.
   destruct(produce_cps check s a log Q)as[ra la]eqn:A; destruct(produce_cps check s b la Q)as[rb lb]eqn:B.
   inversion Run; subst lb; apply andb_true_iff in H0 as[Ra Rb]; subst ra rb.
   destruct Target as[Ta|Tb]; [eapply IHa|eapply IHb]; eauto.
   eapply valid_sublog; [|exact Valid]; intros v H; pose proof(Bkeep la Q Keep v H)as Kept; rewrite B in Kept; exact Kept.
 - destruct(Nat.eqb(denote rho t)0)eqn:Zero.
   + assert(~prop_meaning(truthy t)rho)as FalseGuard by(apply Nat.eqb_eq in Zero; cbn; tauto).
     destruct(@branch_false_sound pred nl rho s w check(truthy t)(fun st ll=>produce_cps check st a ll Q)
      (fun st ll=>produce_cps check st b ll Q)log final Sound Model FalseGuard Run Valid)as[before[after[R[V M]]]].
     exact(IHb pred nl rho check(assume s(sprop_not(truthy t)))w po pc before Q after Sound M Wf Old Subo Target Subc D Keep R V).
   + assert(prop_meaning(truthy t)rho)as TrueGuard by(apply Nat.eqb_neq in Zero; exact Zero).
     assert(preserves_log(fun st ll=>produce_cps check st b ll Q))as Fkeep by(intros st ll v H; apply produce_cps_keeps_log; auto).
     destruct(@branch_true_sound pred nl rho s w check(truthy t)(fun st ll=>produce_cps check st a ll Q)
      (fun st ll=>produce_cps check st b ll Q)log final Sound Model TrueGuard Fkeep Run Valid)as[after[R[V M]]].
     exact(IHa pred nl rho check(assume s(truthy t))w po pc log Q after Sound M Wf Old Subo Target Subc D Keep R V).
Qed.
