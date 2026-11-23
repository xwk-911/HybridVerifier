From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS ConditionalEval
  PredicateConsume ResourceProduction.
Import ListNotations.
Set Implicit Arguments.

(* Resolved assertion layer: pure expressions have no implicit reads here.
   Quantified source binders and expand must be connected separately. *)
Inductive produce_formula := ProdEmp | ProdPure (P : sprop) | ProdResource (r : resource)
  | ProdNL (n : nl_atom) (body : produce_formula)
  | ProdSep (left right : produce_formula) | ProdOr (left right : produce_formula)
  | ProdIf (guard : term) (yes no : produce_formula).
Fixpoint production_meaning pred nl rho w f : permission -> Prop := match f with
  | ProdEmp => emp (wmem w)
  | ProdPure P => pure (prop_meaning P rho) (wmem w)
  | ProdResource r => resource_meaning pred rho r (wmem w)
  | ProdNL n body => fun p => nl_holds nl rho n w /\ production_meaning pred nl rho w body p
  | ProdSep a b => sep (fun _ => production_meaning pred nl rho w a)
      (fun _ => production_meaning pred nl rho w b) (wmem w)
  | ProdOr a b => fun p => production_meaning pred nl rho w a p \/ production_meaning pred nl rho w b p
  | ProdIf t a b => if Nat.eqb (denote rho t) 0 then production_meaning pred nl rho w b else production_meaning pred nl rho w a end.
Fixpoint produce_cps check s f log (Q : continuation) := match f with
  | ProdEmp => Q s log
  | ProdPure P => Q (assume s P) log
  | ProdResource r => Q (produce_chunk s r) log
  | ProdNL n body => produce_cps check (produce_nl s n) body log Q
  | ProdSep a b => produce_cps check s a log (fun s1 log1 => produce_cps check s1 b log1 Q)
  | ProdOr a b => let '(ra,la) := produce_cps check s a log Q in
      let '(rb,lb) := produce_cps check s b la Q in (andb ra rb,lb)
  | ProdIf t a b => BranchCPS.branch check s (truthy t)
      (fun st lt => produce_cps check st a lt Q)
      (fun sf lf => produce_cps check sf b lf Q) log end.
Theorem produce_cps_keeps_log f : forall check s log Q,
  preserves_log Q -> forall v, In v log -> In v (snd (produce_cps check s f log Q)).
Proof.
  induction f as [|P|r|n body IH|a IHa b IHb|a IHa b IHb|t a IHa b IHb];
    intros check s log Q Keep v Hin; cbn; try (apply Keep; exact Hin).
  - apply IH; auto.
  - apply IHa; [|exact Hin]. intros st lt u Hu; apply IHb; auto.
  - pose proof (IHa check s log Q Keep v Hin) as Kept.
    destruct (produce_cps check s a log Q) as [ra la] eqn:A; cbn in Kept.
    pose proof (IHb check s la Q Keep v Kept) as Kept'.
    destruct (produce_cps check s b la Q) as [rb lb]; exact Kept'.
  - apply branch_keeps_log; auto; intros st lt u Hu; [apply IHa|apply IHb]; auto.
Qed.

Definition production_success pred nl rho w po pc (Q : continuation) := exists out pout local_log after_log,
  models pred nl rho out w /\ heap_wf (freeze out) /\
  heap_meaning pred rho (h (freeze out)) (wmem w) pout /\ joins po pc pout /\
  Q out local_log = (true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Lemma pack_production pred nl rho w po pc Q out pout local_log after_log :
  models pred nl rho out w -> heap_wf (freeze out) ->
  heap_meaning pred rho (h (freeze out)) (wmem w) pout -> joins po pc pout ->
  Q out local_log = (true,after_log) -> log_valid pred nl local_log -> log_valid pred nl after_log ->
  production_success pred nl rho w po pc Q.
Proof. intros; exists out,pout,local_log,after_log; tauto. Qed.
Lemma continuation_input_valid pred nl Q s log final :
  preserves_log Q -> Q s log = (true,final) -> log_valid pred nl final -> log_valid pred nl log.
Proof.
  intros Keep Run Valid; eapply valid_sublog; [|exact Valid]. intros v H.
  specialize (Keep s log v H); rewrite Run in Keep; exact Keep.
Qed.

Theorem produce_cps_sound f : forall pred nl rho check s w po pc log Q final,
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) ->
  heap_meaning pred rho (h (freeze s)) (wmem w) po -> subperm po (wperm w) ->
  production_meaning pred nl rho w f pc -> subperm pc (wperm w) -> disjoint pc po ->
  preserves_log Q -> produce_cps check s f log Q = (true,final) -> log_valid pred nl final ->
  production_success pred nl rho w po pc Q.
Proof.
  induction f as [|P|r|n body IH|a IHa b IHb|a IHa b IHb|t a IHa b IHb];
    intros pred nl rho check s w po pc log Q final Sound Model Wf Old Subo Target Subc D Keep Run Valid;
    cbn in Run,Target.
  - eapply (@pack_production pred nl rho w po pc Q s po log final); try eassumption.
    + intros x; split; [auto|]. intros [H|H]; [exact H|exfalso; exact (Target x H)].
    + eapply continuation_input_valid; eauto.
  - destruct Target as [Pure Empty].
    eapply (@pack_production pred nl rho w po pc Q (assume s P) po log final); try eassumption.
    + apply assume_models; auto.
    + intros x; split; [auto|]. intros [H|H]; [exact H|exfalso; exact (Empty x H)].
    + eapply continuation_input_valid; eauto.
  - eapply (@pack_production pred nl rho w po pc Q (produce_chunk s r) (union_perm pc po) log final); try eassumption.
    + eapply produce_chunk_sound; [exact Model|]. exists po,pc; tauto.
    + exists pc,po; split; [exact D|]. split; [intro x; reflexivity|auto].
    + intro x; unfold union_perm; tauto.
    + eapply continuation_input_valid; eauto.
  - destruct Target as [N Body].
    eapply (IH pred nl rho check (produce_nl s n) w po pc log Q final);
      eauto using produce_nl_sound, produce_nl_heap_wf.
  - destruct Target as [pa [pb [Dab [J [Ta Tb]]]]].
    assert (subperm pa (wperm w)) as Sa by (intros x H; apply Subc,J; auto).
    assert (subperm pb (wperm w)) as Sb by (intros x H; apply Subc,J; auto).
    assert (disjoint pa po) as Da by (intros x H; apply D; apply J; auto).
    assert (preserves_log (fun s1 log1 => produce_cps check s1 b log1 Q)) as Kb.
    { intros st lt v H; apply produce_cps_keeps_log; auto. }
    destruct (IHa _ _ _ _ _ _ _ _ _ _ _ Sound Model Wf Old Subo Ta Sa Da Kb Run Valid)
      as [mid [pm [lm [fm [Mm [Wm [Hm [Jm [Rb [Vlm Vfm]]]]]]]]]].
    assert (subperm pm (wperm w)) as Sm by (intros x H; apply Jm in H; destruct H; auto).
    assert (disjoint pb pm) as Db.
    { intros x Hb Hm'; apply Jm in Hm'; destruct Hm' as [Ho|Ha].
      - apply (D x); [apply J; auto|exact Ho].
      - exact (Dab x Ha Hb). }
    destruct (IHb _ _ _ _ _ _ _ _ _ _ _ Sound Mm Wm Hm Sm Tb Sb Db Keep Rb Vfm)
      as [out [pout [local_log [after_log [Mo [Wo [Ho [Jo [K [Vl Va]]]]]]]]]].
    eapply (@pack_production pred nl rho w po pc Q out pout local_log after_log); try eassumption.
    intro x; rewrite (Jo x),(Jm x),(J x); tauto.
  - pose proof (@produce_cps_keeps_log b check s) as Bkeep.
    destruct (produce_cps check s a log Q) as [ra la] eqn:A.
    destruct (produce_cps check s b la Q) as [rb lb] eqn:B.
    inversion Run; subst lb. apply andb_true_iff in H0 as [Ra Rb]; subst ra rb.
    destruct Target as [Ta|Tb].
    + eapply IHa; eauto. eapply valid_sublog; [|exact Valid]. intros v H.
      pose proof (Bkeep la Q Keep v H) as Kept; rewrite B in Kept; exact Kept.
    + eapply IHb; eauto.
  - destruct (Nat.eqb (denote rho t) 0) eqn:Zero.
    + assert (~prop_meaning (truthy t) rho) as FalseGuard by (apply Nat.eqb_eq in Zero; cbn; tauto).
      destruct (@branch_false_sound pred nl rho s w check (truthy t)
        (fun st lt => produce_cps check st a lt Q) (fun sf lf => produce_cps check sf b lf Q)
        log final Sound Model FalseGuard Run Valid) as [before [after [R [V M]]]].
      eapply IHb; eauto.
    + assert (prop_meaning (truthy t) rho) as TrueGuard by (apply Nat.eqb_neq in Zero; exact Zero).
      assert (preserves_log (fun sf lf => produce_cps check sf b lf Q)) as Fkeep.
      { intros st lt v H; apply produce_cps_keeps_log; auto. }
      destruct (@branch_true_sound pred nl rho s w check (truthy t)
        (fun st lt => produce_cps check st a lt Q) (fun sf lf => produce_cps check sf b lf Q)
        log final Sound Model TrueGuard Fkeep Run Valid) as [after [R [V M]]].
      eapply IHa; eauto.
Qed.
