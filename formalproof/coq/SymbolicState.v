From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions.
Import ListNotations.
Set Implicit Arguments.

(* Full source-state components. Predicate/NL interpretations are denotations,
   not assumed soundness of produce, consume, or execution. Recursive predicate
   definitions will instantiate pred_meaning separately. *)
Definition cenv := nat -> option nat.
Record world := World { wmem : memory; wperm : permission; wenv : cenv }.
Definition pred_interpretation := nat -> list nat -> SL.
Definition nl_interpretation := nat -> list nat -> world -> Prop.

Definition agree_on (xs : list nat) (rho rho' : valuation) :=
  forall x, In x xs -> rho x = rho' x.
Record sprop := CertifiedSProp {
  prop_vars : list nat;
  prop_meaning : valuation -> Prop;
  prop_stable : forall rho rho', agree_on prop_vars rho rho' ->
    (prop_meaning rho <-> prop_meaning rho');
  prop_ground : option bool;
  prop_ground_valid : forall b, prop_ground=Some b ->
    forall rho, prop_meaning rho <-> b=true
}.
(* Arbitrary semantic assertions remain supported, with no executable hint. *)
Definition MkSProp xs meaning stable : sprop :=
  @CertifiedSProp xs meaning stable None
    (fun b Impossible => match Impossible with end).
Definition certify_ground (P:sprop) (b:bool)
  (Correct:prop_meaning P (fun _=>0) <-> b=true) : sprop.
Proof.
  refine(@CertifiedSProp (prop_vars P)(prop_meaning P)(prop_stable P)
    (match prop_vars P with []=>Some b | _=>None end) _).
  intros value E rho; destruct(prop_vars P)eqn:Vars; [inversion E; subst value|discriminate].
  rewrite <-Correct; apply prop_stable; intros x Member; rewrite Vars in Member; contradiction.
Defined.
Fixpoint term_vars t := match t with
  | Lit _ => [] | Sym x => [x]
  | Unary _ a => term_vars a | Binary _ a b => term_vars a ++ term_vars b end.
Definition terms_vars ts := flat_map term_vars ts.
Definition terms_denote rho ts := map (denote rho) ts.
Lemma term_agree rho rho' t : agree_on (term_vars t) rho rho' ->
  denote rho t = denote rho' t.
Proof.
  induction t as [n|y|op a IH|op a IH1 b IH2]; simpl; intros H.
  - reflexivity.
  - apply H; simpl; auto.
  - now rewrite IH.
  - rewrite IH1, IH2; auto;
      intros x Hin; apply H; apply in_or_app; auto.
Qed.
Lemma terms_agree rho rho' ts : agree_on (terms_vars ts) rho rho' ->
  terms_denote rho ts = terms_denote rho' ts.
Proof.
  induction ts as [|t ts IH]; simpl; intro H; [reflexivity|].
  f_equal.
  - apply term_agree; intros x Hin; apply H; apply in_or_app; auto.
  - apply IH; intros x Hin; apply H; apply in_or_app; auto.
Qed.
Definition sprop_true : sprop.
Proof. refine (@CertifiedSProp [] (fun _ => True) _ (Some true) _); firstorder congruence. Defined.
Definition sprop_false : sprop.
Proof. refine (@CertifiedSProp [] (fun _ => False) _ (Some false) _); firstorder congruence. Defined.
Definition semantic_sprop_eq (a b : term) : sprop.
Proof.
  refine (@MkSProp (term_vars a ++ term_vars b) (fun rho => denote rho a = denote rho b) _).
  intros rho rho' H.
  assert (denote rho a = denote rho' a) as A by
    (apply term_agree; intros x Hin; apply H; apply in_or_app; auto).
  assert (denote rho b = denote rho' b) as B by
    (apply term_agree; intros x Hin; apply H; apply in_or_app; auto).
  now rewrite A,B.
Defined.
Definition sprop_eq (a b:term) : sprop.
Proof.
  refine(@certify_ground (semantic_sprop_eq a b)
    (Nat.eqb(denote(fun _=>0)a)(denote(fun _=>0)b)) _).
  cbn; symmetry; apply Nat.eqb_eq.
Defined.
Definition sprop_not (P : sprop) : sprop.
Proof.
  refine (@CertifiedSProp (prop_vars P) (fun rho => ~ prop_meaning P rho) _
    (option_map negb(prop_ground P)) _).
  - intros rho rho' H; rewrite (prop_stable P H); reflexivity.
  - intros b E rho; destruct(prop_ground P)as[v|]eqn:Ground; [|discriminate].
    inversion E; subst b; rewrite(prop_ground_valid P Ground rho); destruct v; cbn; intuition discriminate.
Defined.
Definition sprop_and (P Q : sprop) : sprop.
Proof.
  refine (@CertifiedSProp (prop_vars P ++ prop_vars Q)
    (fun rho => prop_meaning P rho /\ prop_meaning Q rho) _
    (match prop_ground P,prop_ground Q with Some a,Some b=>Some(a&&b)|_,_=>None end) _).
  - intros rho rho' H.
  assert (prop_meaning P rho <-> prop_meaning P rho') as A.
  { apply prop_stable; intros x Hin; apply H; apply in_or_app; auto. }
  assert (prop_meaning Q rho <-> prop_meaning Q rho') as B.
  { apply prop_stable; intros x Hin; apply H; apply in_or_app; auto. }
  tauto.
  - intros b E rho; destruct(prop_ground P)as[a|]eqn:Pa; [|discriminate];
      destruct(prop_ground Q)as[c|]eqn:Pc; [|discriminate].
    inversion E; subst b; rewrite(prop_ground_valid P Pa rho),(prop_ground_valid Q Pc rho).
    symmetry; apply andb_true_iff.
Defined.

Inductive resource := Storage (c : cell) | Predicate (id : nat) (args : list term).
Record nl_atom := NLAtom { nl_id : nat; nl_args : list term }.
Definition resource_vars r := match r with
  | Storage c => term_vars (address c) ++
      match contents c with None => [] | Some t => term_vars t end
  | Predicate _ ts => terms_vars ts end.
Definition resource_meaning (pred : pred_interpretation) rho r : SL :=
  match r with
  | Storage c => match contents c with
      Some v => data_at (denote rho (address c)) (ctype c) (denote rho v)
    | None => undef_data_at (denote rho (address c)) (ctype c) end
  | Predicate id ts => pred id (terms_denote rho ts)
  end.
Fixpoint heap_meaning pred rho (h : list resource) : SL :=
  match h with [] => emp | r::h => sep (resource_meaning pred rho r) (heap_meaning pred rho h) end.
Definition subperm (p q : permission) := forall a, p a -> q a.
Definition holds_in (F : SL) (w : world) :=
  exists p, subperm p (wperm w) /\ F (wmem w) p.
Definition nl_holds (nl : nl_interpretation) rho n w :=
  nl (nl_id n) (terms_denote rho (nl_args n)) w.
Definition env_matches rho (gamma : list (nat * term)) (env : cenv) :=
  Forall (fun xt => env (fst xt) = Some (denote rho (snd xt))) gamma.

Record snapshot := Snapshot {
  isHybrid : bool;
  eta : list nl_atom;
  h : list resource;
  hopt : list resource;
  gamma : list (nat * term);
  pi : list sprop
}.
Definition snapshot_models pred nl rho (s : snapshot) w :=
  holds_in (heap_meaning pred rho (h s)) w /\
  Forall (fun r => holds_in (resource_meaning pred rho r) w) (hopt s) /\
  env_matches rho (gamma s) (wenv w) /\
  Forall (fun P => prop_meaning P rho) (pi s) /\
  Forall (fun n => nl_holds nl rho n w) (eta s).

(* A VC freezes the snapshot, NOT a strengthened target state. Shared symbols
   are universally interpreted; existential target bindings live inside goal. *)
Record hybrid_vc := HVC {
  location : nat;
  antecedent : snapshot;
  vc_goal : valuation -> world -> Prop
}.
Record state := State { freeze : snapshot; vcs : list hybrid_vc }.
Definition models pred nl rho s w := snapshot_models pred nl rho (freeze s) w.
Definition vc_valid pred nl v := forall rho w,
  snapshot_models pred nl rho (antecedent v) w -> vc_goal v rho w.
Definition log_valid pred nl log := Forall (vc_valid pred nl) log.
Definition addcheck s loc G log :=
  let v := HVC loc (freeze s) G in (State (freeze s) (v::vcs s),v::log).
Definition with_pi s ps :=
  let f := freeze s in
  State (Snapshot (isHybrid f) (eta f) (h f) (hopt f) (gamma f) ps) (vcs s).
Definition with_mode s b :=
  let f := freeze s in
  State (Snapshot b (eta f) (h f) (hopt f) (gamma f) (pi f)) (vcs s).
Definition with_eta s ns :=
  let f := freeze s in
  State (Snapshot (isHybrid f) ns (h f) (hopt f) (gamma f) (pi f)) (vcs s).

Theorem mode_does_not_change_meaning pred nl rho s w b :
  models pred nl rho (with_mode s b) w <-> models pred nl rho s w.
Proof. destruct s as [[b0 ns hs os gs ps] vs]; reflexivity. Qed.
Theorem addcheck_preserves_state pred nl rho s w loc G log :
  models pred nl rho (fst (addcheck s loc G log)) w <-> models pred nl rho s w.
Proof. reflexivity. Qed.
Theorem addcheck_keeps_old_log s loc G log v :
  In v log -> In v (snd (addcheck s loc G log)).
Proof. simpl; auto. Qed.
Theorem addcheck_log_requires_frozen_goal pred nl s loc G log :
  log_valid pred nl (snd (addcheck s loc G log)) ->
  forall rho w, models pred nl rho s w -> G rho w.
Proof. intros H; inversion H; subst; exact H2. Qed.

(* The source consume'-pure update, after expression evaluation. *)
Definition consume_pure s P loc log :=
  let '(s',log') := addcheck s loc (fun rho _ => prop_meaning P rho) log in
  (with_pi s' (P :: pi (freeze s')),log').
Theorem consume_pure_preserves_full_state pred nl rho s w P loc log :
  models pred nl rho s w ->
  log_valid pred nl (snd (consume_pure s P loc log)) ->
  models pred nl rho (fst (consume_pure s P loc log)) w.
Proof.
  intros H L.
  pose proof (@addcheck_log_requires_frozen_goal pred nl s loc
    (fun rho _ => prop_meaning P rho) log L rho w H) as Goal.
  destruct s as [[b ns hs os gs ps] vs].
  unfold models, snapshot_models in *; simpl in *.
  destruct H as [Hh [Ho [Hg [Hp Hn]]]].
  repeat split; auto.
Qed.

Definition checker_sound pred nl (checker : hybrid_vc -> bool) :=
  forall v, checker v = true -> vc_valid pred nl v.
Theorem accepted_log_valid pred nl checker log :
  checker_sound pred nl checker -> forallb checker log = true -> log_valid pred nl log.
Proof.
  intros Sound Accepted. apply Forall_forall; intros v Hin; apply Sound.
  rewrite forallb_forall in Accepted; auto.
Qed.

(* The interpretation itself has finite symbolic support; this is needed for
   fresh symbols to preserve gamma, pi, NL, and predicates, not just cells. *)
Definition snapshot_vars s :=
  flat_map resource_vars (h s) ++ flat_map resource_vars (hopt s) ++
  flat_map (fun xt => term_vars (snd xt)) (gamma s) ++
  flat_map prop_vars (pi s) ++ flat_map (fun n => terms_vars (nl_args n)) (eta s).

Lemma resource_agree pred rho rho' r :
  agree_on (resource_vars r) rho rho' ->
  forall m p, resource_meaning pred rho r m p <-> resource_meaning pred rho' r m p.
Proof.
  destruct r as [[a T [v|]]|id ts]; simpl; intros H m p.
  - assert (denote rho a = denote rho' a) as A.
    { apply term_agree; intros x Hin; apply H; apply in_or_app; auto. }
    assert (denote rho v = denote rho' v) as V.
    { apply term_agree; intros x Hin; apply H; apply in_or_app; auto. }
    now rewrite A,V.
  - assert (denote rho a = denote rho' a) as A.
    { apply term_agree; intros x Hin; apply H; apply in_or_app; auto. }
    now rewrite A.
  - rewrite (@terms_agree rho rho' ts H); reflexivity.
Qed.
Lemma holds_in_ext F G w : (forall m p, F m p <-> G m p) ->
  (holds_in F w <-> holds_in G w).
Proof. unfold holds_in; intros E; setoid_rewrite E; reflexivity. Qed.
Lemma heap_agree pred rho rho' hs : agree_on (flat_map resource_vars hs) rho rho' ->
  forall m p, heap_meaning pred rho hs m p <-> heap_meaning pred rho' hs m p.
Proof.
  induction hs as [|r hs IH]; simpl; intros H m p; [reflexivity|].
  assert (forall m p, resource_meaning pred rho r m p <-> resource_meaning pred rho' r m p) as R.
  { apply resource_agree; intros x Hin; apply H; apply in_or_app; auto. }
  assert (forall m p, heap_meaning pred rho hs m p <-> heap_meaning pred rho' hs m p) as K.
  { apply IH; intros x Hin; apply H; apply in_or_app; auto. }
  unfold sep; setoid_rewrite R; setoid_rewrite K; reflexivity.
Qed.
Lemma agree_flat_map {A : Type} (f : A -> list nat) xs rho rho' a :
  agree_on (flat_map f xs) rho rho' -> In a xs -> agree_on (f a) rho rho'.
Proof. intros H Hin x Hx; apply H; apply in_flat_map; eauto. Qed.
Theorem snapshot_agree pred nl rho rho' s w :
  agree_on (snapshot_vars s) rho rho' ->
  (snapshot_models pred nl rho s w <-> snapshot_models pred nl rho' s w).
Proof.
  intro A.
  assert (agree_on (flat_map resource_vars (h s)) rho rho') as Ah.
  { intros x Hin; apply A; unfold snapshot_vars; repeat rewrite in_app_iff; tauto. }
  assert (agree_on (flat_map resource_vars (hopt s)) rho rho') as Ao.
  { intros x Hin; apply A; unfold snapshot_vars; repeat rewrite in_app_iff; tauto. }
  assert (agree_on (flat_map (fun xt => term_vars (snd xt)) (gamma s)) rho rho') as Ag.
  { intros x Hin; apply A; unfold snapshot_vars; repeat rewrite in_app_iff; tauto. }
  assert (agree_on (flat_map prop_vars (pi s)) rho rho') as Ap.
  { intros x Hin; apply A; unfold snapshot_vars; repeat rewrite in_app_iff; tauto. }
  assert (agree_on (flat_map (fun n => terms_vars (nl_args n)) (eta s)) rho rho') as An.
  { intros x Hin; apply A; unfold snapshot_vars; repeat rewrite in_app_iff; tauto. }
  unfold snapshot_models.
  assert (holds_in (heap_meaning pred rho (h s)) w <->
    holds_in (heap_meaning pred rho' (h s)) w) as Hh.
  { apply holds_in_ext; apply heap_agree; exact Ah. }
  assert (Forall (fun r => holds_in (resource_meaning pred rho r) w) (hopt s) <->
    Forall (fun r => holds_in (resource_meaning pred rho' r) w) (hopt s)) as Ho.
  { rewrite !Forall_forall; split; intros H r Hin;
    pose proof (@resource_agree pred rho rho' r (@agree_flat_map resource resource_vars (hopt s) rho rho' r Ao Hin)) as E;
    apply (@holds_in_ext _ _ w E); auto. }
  assert (env_matches rho (gamma s) (wenv w) <-> env_matches rho' (gamma s) (wenv w)) as Hg.
  { unfold env_matches; rewrite !Forall_forall; split; intros H xt Hin;
    pose proof (@term_agree rho rho' (snd xt) (@agree_flat_map (nat*term) (fun xt => term_vars (snd xt)) (gamma s) rho rho' xt Ag Hin)) as E; rewrite <- E || rewrite E; auto. }
  assert (Forall (fun P => prop_meaning P rho) (pi s) <->
    Forall (fun P => prop_meaning P rho') (pi s)) as Hp.
  { rewrite !Forall_forall; split; intros H P Hin;
    pose proof (prop_stable P (@agree_flat_map sprop prop_vars (pi s) rho rho' P Ap Hin)) as E; apply E; auto. }
  assert (Forall (fun n => nl_holds nl rho n w) (eta s) <->
    Forall (fun n => nl_holds nl rho' n w) (eta s)) as Hn.
  { rewrite !Forall_forall; split; intros H n Hin;
    pose proof (@terms_agree rho rho' (nl_args n) (@agree_flat_map nl_atom (fun n => terms_vars (nl_args n)) (eta s) rho rho' n An Hin)) as E;
    specialize (H n Hin); unfold nl_holds in *; rewrite E in *; auto. }
  tauto.
Qed.

Theorem fresh_preserves_full_snapshot pred nl rho s w x v :
  ~ In x (snapshot_vars s) -> snapshot_models pred nl rho s w ->
  snapshot_models pred nl (assign_symbol rho x v) s w.
Proof.
  intros Fresh H.
  assert (agree_on (snapshot_vars s) rho (assign_symbol rho x v)) as A.
  { intros y Hin; unfold assign_symbol; destruct (Nat.eq_dec y x); subst; congruence. }
  exact (proj1 (@snapshot_agree pred nl rho (assign_symbol rho x v) s w A) H).
Qed.

(* NL update has a transition-specific trust contract. It need not preserve
   ownership facts across consume; the intermediate symbolic relation is
   intentionally stated without NL below. *)
Definition symbolic_models pred rho s w :=
  holds_in (heap_meaning pred rho (h s)) w /\
  Forall (fun r => holds_in (resource_meaning pred rho r) w) (hopt s) /\
  env_matches rho (gamma s) (wenv w) /\ Forall (fun P => prop_meaning P rho) (pi s).
Theorem reattach_updated_nl pred nl rho s w ns :
  symbolic_models pred rho (freeze s) w ->
  Forall (fun n => nl_holds nl rho n w) ns -> models pred nl rho (with_eta s ns) w.
Proof.
  destruct s as [[b old hs os gs ps] vs];
    unfold symbolic_models, models, snapshot_models; simpl; tauto.
Qed.

Lemma holds_in_sep_left P Q w : holds_in (sep P Q) w -> holds_in P w.
Proof.
  intros [p [Sub [p1 [p2 [_ [Join [HP HQ]]]]]]].
  exists p1; split; auto. intros a Ha; apply Sub; apply Join; auto.
Qed.
Lemma holds_in_sep_right P Q w : holds_in (sep P Q) w -> holds_in Q w.
Proof.
  intros [p [Sub [p1 [p2 [_ [Join [HP HQ]]]]]]].
  exists p2; split; auto. intros a Ha; apply Sub; apply Join; auto.
Qed.
Lemma ordinary_member_holds pred rho hs w r :
  holds_in (heap_meaning pred rho hs) w -> In r hs ->
  holds_in (resource_meaning pred rho r) w.
Proof.
  induction hs as [|c hs IH]; simpl; intros H Hin; [contradiction|].
  destruct Hin as [<-|Hin].
  - eapply holds_in_sep_left; exact H.
  - apply IH; auto. eapply holds_in_sep_right; exact H.
Qed.
Theorem snapshot_resource_holds pred nl rho s w r :
  snapshot_models pred nl rho s w -> In r (h s) \/ In r (hopt s) ->
  holds_in (resource_meaning pred rho r) w.
Proof.
  intros [Hh [Ho _]] [Hin|Hin].
  - eapply ordinary_member_holds; eauto.
  - rewrite Forall_forall in Ho; auto.
Qed.
Lemma storage_holds_cell pred rho w c :
  holds_in (resource_meaning pred rho (Storage c)) w ->
  models_cell rho (wmem w) (wperm w) c.
Proof.
  destruct c as [a T [v|]]; unfold holds_in, resource_meaning, data_at, undef_data_at,
    models_cell, addr; simpl; intros [p [Sub [N [M Own]]]];
    repeat split; auto; apply Sub; apply Own; reflexivity.
Qed.
Lemma cell_holds_storage pred rho w c :
  models_cell rho (wmem w) (wperm w) c ->
  holds_in (resource_meaning pred rho (Storage c)) w.
Proof.
  intro C. unfold holds_in.
  exists (fun b => b = addr rho c); split.
  - intros b E; subst. exact (proj1 C).
  - destruct c as [a T [v|]];
      unfold resource_meaning, data_at, undef_data_at, models_cell, addr in *;
      simpl in *; tauto.
Qed.

Definition add_optimistic s a T t :=
  let f := freeze s in
  State (Snapshot (isHybrid f) (eta f) (h f) (Storage (Cell a T (Some t)) :: hopt f)
    (gamma f) (sprop_not (sprop_eq a (Lit 0)) :: pi f)) (vcs s).
Theorem add_optimistic_sound pred nl rho s w a T t :
  models pred nl rho s w ->
  models_cell rho (wmem w) (wperm w) (Cell a T (Some t)) ->
  models pred nl rho (add_optimistic s a T t) w.
Proof.
  intros H C. pose proof (@cell_holds_storage pred rho w _ C) as Cell.
  destruct C as [Own [Nonzero Value]].
  destruct s as [[b ns hs os gs ps] vs].
  unfold models, snapshot_models in *; simpl in *.
  destruct H as [Hh [Ho [Hg [Hp Hn]]]].
  repeat split; auto.
Qed.
