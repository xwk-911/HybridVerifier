From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions
  BranchCPS ConditionalEval ResourceProduction Expand ElaborationClosure ElaborationInterface.
Import ListNotations.
Set Implicit Arguments.

(* Each alternative describes only the resources read on that path. Fresh
   names are local to an alternative; closed alternatives bind them separately.
   This is source elaboration, not execution or optimistic permission recovery. *)
Record path_expansion := PathExpansion {
  path_out : expansion; path_tests : list term }.
Definition path_holds rho p := Forall (fun t => denote rho t <> 0) (path_tests p).
Definition join_path op a b := PathExpansion
  (Expansion (op (expanded_value(path_out a)) (expanded_value(path_out b)))
    (expanded_next(path_out b)) (expanded_delta(path_out b)++expanded_delta(path_out a)))
  (path_tests a++path_tests b).
Definition guard_path (yes : bool) g b := PathExpansion
  (path_out(join_path (fun _ v=>v) g b))
  (path_tests g ++ Unary (if yes then truth_value else fun v=>if Nat.eqb v 0 then 1 else 0)
     (expanded_value(path_out g)) :: path_tests b).
Definition unary_path op a := PathExpansion
  (Expansion (Unary op (expanded_value(path_out a))) (expanded_next(path_out a)) (expanded_delta(path_out a)))
  (path_tests a).
Fixpoint expand_control check s e n : list path_expansion := match e with
  | CAtom e => match expand_expr check s e n with Some a=>[PathExpansion a []] | None=>[] end
  | CIf g y f => flat_map (fun a =>
      map (guard_path true a) (expand_control check (expanded_state s (path_out a)) y (expanded_next(path_out a))) ++
      map (guard_path false a) (expand_control check (expanded_state s (path_out a)) f (expanded_next(path_out a))))
      (expand_control check s g n)
  | CUnary op e => map (unary_path op) (expand_control check s e n)
  | CBinary op a b => flat_map (fun a => map (join_path(Binary op) a)
      (expand_control check (expanded_state s (path_out a)) b (expanded_next(path_out a))))
      (expand_control check s a n)
  | CRead e T => map (fun a=>join_path (fun _ v=>v) a
      (PathExpansion (expand_load check (expanded_state s (path_out a)) (expanded_value(path_out a)) T (expanded_next(path_out a))) []))
      (expand_control check s e n) end.
Lemma truth_value_nonzero v : truth_value v<>0 <-> v<>0.
Proof. unfold truth_value; destruct(Nat.eqb v 0) eqn:E; [apply Nat.eqb_eq in E|apply Nat.eqb_neq in E]; lia. Qed.
Lemma false_value_nonzero v : (if Nat.eqb v 0 then 1 else 0)<>0 <-> v=0.
Proof. destruct(Nat.eqb v 0) eqn:E; [apply Nat.eqb_eq in E|apply Nat.eqb_neq in E]; lia. Qed.
Lemma joined_model pred nl rho s w op a b :
  models pred nl rho (expanded_state s (path_out(join_path op a b))) w ->
  models pred nl rho (expanded_state (expanded_state s (path_out a)) (path_out b)) w.
Proof. unfold expanded_state; cbn; rewrite add_resources_compose; auto. Qed.
Lemma join_tests rho op a b : path_holds rho (join_path op a b) <-> path_holds rho a /\ path_holds rho b.
Proof. unfold path_holds; cbn; apply Forall_app. Qed.
Lemma guard_tests rho yes g b : path_holds rho (guard_path yes g b) ->
  path_holds rho g /\ (if yes then denote rho (expanded_value(path_out g))<>0
    else denote rho (expanded_value(path_out g))=0) /\ path_holds rho b.
Proof.
  unfold path_holds; cbn; rewrite Forall_app; intros [G Rest].
  inversion Rest as [|t ts T B]; subst; split; [exact G|]. split; [|exact B].
  destruct yes; cbn in T; [apply truth_value_nonzero|apply false_value_nonzero]; exact T.
Qed.
Theorem expand_control_correct e : forall pred nl rho check s w n p,
  symcheck_sound check -> In p (expand_control check s e n) -> path_holds rho p ->
  models pred nl rho (expanded_state s (path_out p)) w ->
  cevaluates rho w e (denote rho (expanded_value(path_out p))).
Proof.
  induction e as [e|g IHg y IHy f IHf|op e IH|op a IHa b IHb|e IH T];
    intros pred nl rho check s w n p Sound Member Tests Model; cbn in Member.
  - destruct(expand_expr check s e n) as [a|] eqn:A; [|contradiction].
    destruct Member as [<-|[]]; constructor; eapply expand_expr_correct; eauto.
  - apply in_flat_map in Member as [a [A B]]. apply in_app_iff in B; destruct B as [Y|F];
      apply in_map_iff in Y || apply in_map_iff in F.
    + destruct Y as [b [<- B]]. destruct(@guard_tests rho true a b Tests) as [Ta [G Tb]].
      change (models pred nl rho (expanded_state s (path_out(join_path (fun _ v=>v) a b))) w) in Model.
      apply joined_model in Model. cbn.
      eapply CE_if_true; [eapply IHg; [exact Sound|exact A|exact Ta|eapply models_added_inv; exact Model]|exact G|].
      eapply IHy; eauto.
    + destruct F as [b [<- B]]. destruct(@guard_tests rho false a b Tests) as [Ta [G Tb]].
      change (models pred nl rho (expanded_state s (path_out(join_path (fun _ v=>v) a b))) w) in Model.
      apply joined_model in Model. cbn.
      eapply CE_if_false; [rewrite <-G; eapply IHg; [exact Sound|exact A|exact Ta|eapply models_added_inv; exact Model]|].
      eapply IHf; eauto.
  - apply in_map_iff in Member as [a [<- A]]; cbn; constructor; eapply IH; eauto.
  - apply in_flat_map in Member as [aa [A B]]; apply in_map_iff in B as [ab [<- B]].
    apply join_tests in Tests as [Ta Tb]; apply joined_model in Model; cbn; constructor.
    + eapply IHa; [exact Sound|exact A|exact Ta|eapply models_added_inv; exact Model].
    + eapply IHb; eauto.
  - apply in_map_iff in Member as [a [<- A]]. apply join_tests in Tests as [Ta _].
    apply joined_model in Model.
    pose proof (@expand_load_correct pred nl rho check (expanded_state s (path_out a)) w
      (expanded_value(path_out a)) T (expanded_next(path_out a)) Sound Model) as [Own [NZ Val]].
    cbn; eapply CE_read; [eapply IH; [exact Sound|exact A|exact Ta|eapply models_added_inv; exact Model]|exact Own|exact NZ|exact Val].
Qed.
Definition path_bounded n p :=
  below n (term_vars(expanded_value(path_out p))) /\ below n (flat_map term_vars(path_tests p)).
Lemma join_path_bounded op a b :
  (forall n t u, below n(term_vars t) -> below n(term_vars u) -> below n(term_vars(op t u))) ->
  expanded_next(path_out a)<=expanded_next(path_out b) ->
  path_bounded (expanded_next(path_out a)) a -> path_bounded (expanded_next(path_out b)) b ->
  path_bounded (expanded_next(path_out b)) (join_path op a b).
Proof.
  intros Op Le [Va Ta] [Vb Tb]; split; cbn.
  - apply Op; [eapply below_mono; eauto|exact Vb].
  - rewrite flat_map_app; apply below_app; split; [eapply below_mono; eauto|exact Tb].
Qed.
Lemma guard_path_bounded yes a b : expanded_next(path_out a)<=expanded_next(path_out b) ->
  path_bounded (expanded_next(path_out a)) a -> path_bounded (expanded_next(path_out b)) b ->
  path_bounded (expanded_next(path_out b)) (guard_path yes a b).
Proof.
  intros Le [Va Ta] [Vb Tb]; split; [exact Vb|]. cbn; rewrite flat_map_app; cbn.
  apply below_app; split; [eapply below_mono; eauto|]. apply below_app; split; [eapply below_mono; eauto|exact Tb].
Qed.
Theorem expand_control_bounded e : forall check s n p,
  bounded_state n s -> below n(cexpr_vars e) -> In p(expand_control check s e n) ->
  n<=expanded_next(path_out p) /\ bounded_state (expanded_next(path_out p))(expanded_state s(path_out p)) /\
  path_bounded (expanded_next(path_out p)) p.
Proof.
  induction e as [e|g IHg y IHy f IHf|op e IH|op a IHa b IHb|e IH T];
    intros check s n p Bs Be Member; cbn in Member,Be.
  - destruct(expand_expr check s e n) as [a|] eqn:A; [|contradiction].
    destruct Member as [<-|[]]. destruct(@expand_expr_bounded e check s n a Bs Be A) as [Le [State Value]].
    split; [exact Le|]. split; [exact State|]. split; [exact Value|intros x H; contradiction].
  - apply below_app in Be as [Bg Btail]; apply below_app in Btail as [By Bf].
    apply in_flat_map in Member as [a [A B]].
    destruct(IHg _ _ _ _ Bs Bg A) as [Lea [Sa Ba]].
    apply in_app_iff in B; destruct B as [Y|F].
    + apply in_map_iff in Y as [b [<- B]].
      destruct(IHy _ _ _ _ Sa (@below_mono n _ _ Lea By) B) as [Leb [Sb Bb]].
      split; [cbn; lia|]. split.
      * unfold expanded_state in *; cbn; rewrite <-add_resources_compose; exact Sb.
      * exact (@guard_path_bounded true a b Leb Ba Bb).
    + apply in_map_iff in F as [b [<- B]].
      destruct(IHf _ _ _ _ Sa (@below_mono n _ _ Lea Bf) B) as [Leb [Sb Bb]].
      split; [cbn; lia|]. split.
      * unfold expanded_state in *; cbn; rewrite <-add_resources_compose; exact Sb.
      * exact (@guard_path_bounded false a b Leb Ba Bb).
  - apply in_map_iff in Member as [a [<- A]]. exact(IH _ _ _ _ Bs Be A).
  - apply below_app in Be as [Ba Bb]. apply in_flat_map in Member as [aa [A B]].
    apply in_map_iff in B as [ab [<- B]].
    destruct(IHa _ _ _ _ Bs Ba A) as [Lea [Sa Bounda]].
    destruct(IHb _ _ _ _ Sa (@below_mono n _ _ Lea Bb) B) as [Leb [Sb Boundb]].
    split; [cbn; lia|]. split.
    + unfold expanded_state in *; cbn; rewrite <-add_resources_compose; exact Sb.
    + apply (@join_path_bounded (Binary op) aa ab); auto. intros k t u Bt Bu; apply below_app; auto.
  - apply in_map_iff in Member as [a [<- A]]. destruct(IH _ _ _ _ Bs Be A) as [Lea [Sa [Va Ta]]].
    destruct(@expand_load_bounded check (expanded_state s(path_out a)) (expanded_value(path_out a)) T
      (expanded_next(path_out a)) Sa Va) as [Leb [Sb Vb]].
    split; [cbn; lia|]. split.
    + unfold expanded_state in *; cbn; rewrite <-add_resources_compose; exact Sb.
    + apply (@join_path_bounded (fun _ v=>v) a (PathExpansion (expand_load check (expanded_state s (path_out a)) (expanded_value(path_out a)) T (expanded_next(path_out a))) [])); auto.
      * split; assumption.
      * split; [exact Vb|intros x H; contradiction].
Qed.
