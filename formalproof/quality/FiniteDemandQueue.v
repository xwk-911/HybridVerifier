From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import DemandPrefix.
Import ListNotations.
Set Implicit Arguments.

(* Seed marks on enqueue, then appends to the pending suffix of the native
   queue tape. The tape prefix has already been scanned. seen is exactly the
   stamped/enqueued set; it is NOT just the set of processed vertices. *)
Definition queue_state := (list nat * list nat)%type.
Definition push (x:nat) (st:queue_state) : queue_state :=
  if in_dec Nat.eq_dec x (fst st) then st
  else (x::fst st,snd st++[x]).
Fixpoint pushes (xs:list nat) (st:queue_state) : queue_state :=
  match xs with []=>st | x::rest=>pushes rest (push x st) end.
Definition extends (a b:queue_state) :=
  incl (fst a) (fst b) /\ incl (snd a) (snd b) /\
  (forall x,In x (fst b)->In x (fst a) \/ In x (snd b)) /\
  (forall x,In x (fst a)->In x (snd b)->In x (snd a)) /\
  length(fst b)+length(snd a)=length(fst a)+length(snd b).

Lemma extends_refl st : extends st st.
Proof. unfold extends,incl; repeat split; auto. Qed.
Lemma extends_trans a b c : extends a b -> extends b c -> extends a c.
Proof.
  intros [AS [AQ [AN [AR AL]]]] [BS [BQ [BN [BR BL]]]].
  unfold extends; repeat split.
  - intros x X; auto.
  - intros x X; auto.
  - intros x X; destruct(BN x X) as [Mid|Q]; [destruct(AN x Mid);auto|auto].
  - intros x X Q; apply (AR x X); apply (BR x);auto.
  - lia.
Qed.
Lemma push_extends x st : extends st (push x st).
Proof.
  destruct st as [seen todo];unfold push;cbn [fst snd].
  destruct(in_dec Nat.eq_dec x seen) as [Old|Fresh];[apply extends_refl|].
  unfold extends;cbn;repeat split.
  - intros y Y;right;exact Y.
  - intros y Y;apply in_or_app;left;exact Y.
  - intros y [Y|Y];[subst;right;apply in_or_app;right;now left|now left].
  - intros y Y Q;apply in_app_or in Q;destruct Q as [Q|Tail];[exact Q|].
    destruct Tail as [E|E];[subst;contradiction|inversion E].
  - rewrite length_app;cbn;lia.
Qed.
Lemma pushes_extends xs st : extends st (pushes xs st).
Proof.
  revert st;induction xs as [|x xs IH];intro st;cbn;[apply extends_refl|].
  eapply extends_trans;[apply push_extends|apply IH].
Qed.
Lemma push_contains x st : In x (fst(push x st)).
Proof. unfold push;destruct(in_dec Nat.eq_dec x (fst st));cbn;auto. Qed.
Lemma pushes_contains xs st : incl xs (fst(pushes xs st)).
Proof.
  revert st;induction xs as [|x xs IH];intros st y Y;[contradiction|].
  cbn in *;destruct Y as [E|Y];[subst|apply IH;exact Y].
  destruct(pushes_extends xs (push y st)) as [Seen _].
  apply Seen,push_contains.
Qed.

Section FiniteGraph.
Variable vertices:list nat.
Variable successors:nat->list nat.
Variable target:nat->bool.
Hypothesis successors_inside : forall x,In x vertices->incl(successors x) vertices.
Definition edge x y := In y (successors x).
Definition well_formed (st:queue_state) :=
  NoDup(fst st) /\ incl(fst st) vertices /\ incl(snd st)(fst st).
Definition scanned_safe (st:queue_state) :=
  (forall x,In x (fst st)->~In x (snd st)->target x=false) /\
  (forall x,In x (fst st)->~In x (snd st)->incl(successors x)(fst st)).
Definition potential (st:queue_state) :=
  length vertices-length(fst st)+length(snd st).

Lemma push_well_formed x st : well_formed st->In x vertices->well_formed(push x st).
Proof.
  destruct st as [seen todo];intros [Unique [Domain Queue]] Inside.
  unfold push;cbn [fst snd];destruct(in_dec Nat.eq_dec x seen) as [Old|Fresh].
  - repeat split;assumption.
  - unfold well_formed;cbn;repeat split.
    + constructor;assumption.
    + intros y [E|Y];[now subst|now apply Domain].
    + intros y Y;apply in_app_or in Y;destruct Y as [Y|Tail].
      * right;now apply Queue.
      * destruct Tail as [E|E];[subst;now left|inversion E].
Qed.
Lemma pushes_well_formed xs st : well_formed st->incl xs vertices->well_formed(pushes xs st).
Proof.
  revert st;induction xs as [|x xs IH];intros st WF Domain;cbn;[exact WF|].
  apply IH;[apply push_well_formed;auto;apply Domain;now left|].
  intros y Y;apply Domain;now right.
Qed.
Lemma stamped_queue_capacity st : well_formed st->length(fst st)<=length vertices.
Proof. intros [Unique [Domain _]];now apply NoDup_incl_length. Qed.
Lemma advance_well_formed seen p todo : well_formed(seen,p::todo)->
  well_formed(pushes(successors p)(seen,todo)).
Proof.
  intros WF;destruct WF as [Unique [Domain Queue]].
  apply pushes_well_formed.
  - repeat split;auto;intros x X;apply Queue;now right.
  - apply successors_inside,Domain,Queue;now left.
Qed.
Lemma advance_scanned_safe seen p todo : scanned_safe(seen,p::todo)->target p=false->
  scanned_safe(pushes(successors p)(seen,todo)).
Proof.
  intros [Answers Closed] Negative.
  destruct(pushes_extends (successors p)(seen,todo)) as [Seen [Queue [New [Reflect Balance]]]].
  split;intros x Member NotQueued.
  - assert(In x seen) as Old by (destruct(New x Member);[assumption|contradiction]).
    destruct(Nat.eq_dec x p) as [E|Different];[now subst|].
    apply Answers;[exact Old|].
    intros [E|Rest];[congruence|apply NotQueued,Queue;exact Rest].
  - assert(In x seen) as Old by (destruct(New x Member);[assumption|contradiction]).
    destruct(Nat.eq_dec x p) as [E|Different].
    + subst;apply pushes_contains.
    + intros y Next;apply Seen,Closed with x;auto.
      intros [E|Rest];[congruence|apply NotQueued,Queue;exact Rest].
Qed.
Lemma advancing_consumes_exactly_one_slot seen p todo : well_formed(seen,p::todo)->
  S(potential(pushes(successors p)(seen,todo)))=potential(seen,p::todo).
Proof.
  intro WF;pose proof(advance_well_formed WF) as NextWF.
  pose proof(stamped_queue_capacity WF) as Bound.
  pose proof(stamped_queue_capacity NextWF) as NextBound.
  destruct(pushes_extends (successors p)(seen,todo)) as [_ [_ [_ [_ Balance]]]].
  unfold potential;cbn in *;lia.
Qed.

Fixpoint scan (fuel:nat) (st:queue_state) : option bool :=
  match snd st with
  | []=>Some false
  | p::todo=>if target p then Some true else
      match fuel with
      | 0=>None
      | S rest=>scan rest (pushes(successors p)(fst st,todo))
      end
  end.
Lemma scan_terminates fuel st : well_formed st->potential st<=fuel->exists b,scan fuel st=Some b.
Proof.
  revert st;induction fuel as [|fuel IH];intros [seen todo] WF Enough.
  - destruct todo as [|p todo];[exists false;reflexivity|].
    unfold potential in Enough;cbn in Enough;lia.
  - destruct todo as [|p todo];[exists false;reflexivity|].
    cbn [scan fst snd];destruct(target p);[exists true;reflexivity|].
    apply IH;[now apply advance_well_formed|].
    pose proof(advancing_consumes_exactly_one_slot WF);lia.
Qed.
Lemma closed_set_retains_paths seen :
  (forall x,In x seen->incl(successors x) seen)->
  forall x last,demand_path edge x last->In x seen->In last seen.
Proof. intros Closed x last Run;induction Run;intro Member;auto;apply IHRun,Closed with s;assumption. Qed.
Theorem false_scan_excludes_every_target_path fuel st : well_formed st->scanned_safe st->
  scan fuel st=Some false->forall x last,In x (fst st)->demand_path edge x last->target last<>true.
Proof.
  revert st;induction fuel as [|fuel IH];intros [seen todo] WF Safe Result x last Member Run.
  - destruct todo as [|p todo].
    + destruct Safe as [Answers Closed].
      assert(In last seen) as Last by (eapply closed_set_retains_paths;[intros;apply Closed;auto|exact Run|exact Member]).
      rewrite (Answers last Last) by apply in_nil;discriminate.
    + cbn [scan fst snd] in Result;destruct(target p);discriminate.
  - destruct todo as [|p todo].
    + destruct Safe as [Answers Closed].
      assert(In last seen) as Last by (eapply closed_set_retains_paths;[intros;apply Closed;auto|exact Run|exact Member]).
      rewrite (Answers last Last) by apply in_nil;discriminate.
    + cbn [scan fst snd] in Result;destruct(target p)eqn:Negative;[discriminate|].
      eapply IH;[apply advance_well_formed;exact WF|apply advance_scanned_safe;assumption|exact Result| |exact Run].
      destruct(pushes_extends (successors p)(seen,todo)) as [Seen _];now apply Seen.
Qed.
Definition initial seeds := pushes seeds ([],[]).
Lemma initial_well_formed seeds : incl seeds vertices->well_formed(initial seeds).
Proof.
  intro Domain;apply pushes_well_formed;[|exact Domain].
  unfold well_formed;cbn;split;[constructor|split;intros x Bad;inversion Bad].
Qed.
Lemma initial_scanned_safe seeds : scanned_safe(initial seeds).
Proof.
  destruct(pushes_extends seeds ([],[])) as [_ [_ [New _]]].
  assert(incl(fst(initial seeds))(snd(initial seeds))) as Pending.
  { intros x Member;destruct(New x Member) as [Bad|Queued];[inversion Bad|exact Queued]. }
  split;intros x Member NotQueued;exfalso;apply NotQueued,Pending;exact Member.
Qed.
Lemma initial_covers_all_seeds seeds : incl seeds (fst(initial seeds)).
Proof. apply pushes_contains. Qed.
Theorem finite_vertex_budget_suffices seeds : incl seeds vertices->exists b,scan(length vertices)(initial seeds)=Some b.
Proof.
  intro Domain;pose proof(initial_well_formed Domain) as WF;apply scan_terminates;[exact WF|].
  pose proof(stamped_queue_capacity WF) as Bound.
  destruct(pushes_extends seeds ([],[])) as [_ [_ [_ [_ Balance]]]].
  unfold potential,initial in *;cbn in Balance;lia.
Qed.
Definition keep x := match scan(length vertices)(initial[x]) with Some false=>false|_=>true end.
Theorem target_relevance_implies_native_queue_keeps x last : In x vertices->
  demand_path edge x last->target last=true->keep x=true.
Proof.
  intros Inside Run Target;unfold keep.
  destruct(scan(length vertices)(initial[x])) as [[|]|]eqn:Result;auto.
  exfalso;eapply false_scan_excludes_every_target_path;[|apply initial_scanned_safe|exact Result| |exact Run|exact Target].
  - apply initial_well_formed;intros y [E|E];[now subst|contradiction].
  - apply initial_covers_all_seeds;now left.
Qed.
Theorem native_queue_filter_retains_all_pending_contexts
    (S:Type)(step:S->S->Prop)(location:S->nat)
    (locations_inside:forall s,In(location s) vertices)
    (simulate:forall s next,step s next->demand_path edge(location s)(location next))
    pending s last : In s pending->demand_path step s last->target(location last)=true->
    In s (filter(fun state=>keep(location state)) pending).
Proof.
  intros Member Run Target;apply filter_In;split;[exact Member|].
  eapply target_relevance_implies_native_queue_keeps;[apply locations_inside| |exact Target].
  exact (@concrete_prefix_in_graph S nat step edge location simulate s last Run).
Qed.
End FiniteGraph.

Theorem next_positive_epoch_has_no_old_mark previous mark : mark<=previous->mark<>S previous.
Proof. lia. Qed.
Theorem reset_zero_marks_are_not_fresh_epoch mark : mark=0->mark<>1.
Proof. lia. Qed.

Print Assumptions extends_refl.
Print Assumptions extends_trans.
Print Assumptions push_extends.
Print Assumptions pushes_extends.
Print Assumptions push_contains.
Print Assumptions pushes_contains.
Print Assumptions push_well_formed.
Print Assumptions pushes_well_formed.
Print Assumptions stamped_queue_capacity.
Print Assumptions advance_well_formed.
Print Assumptions advance_scanned_safe.
Print Assumptions advancing_consumes_exactly_one_slot.
Print Assumptions scan_terminates.
Print Assumptions closed_set_retains_paths.
Print Assumptions false_scan_excludes_every_target_path.
Print Assumptions initial_well_formed.
Print Assumptions initial_scanned_safe.
Print Assumptions initial_covers_all_seeds.
Print Assumptions finite_vertex_budget_suffices.
Print Assumptions target_relevance_implies_native_queue_keeps.
Print Assumptions native_queue_filter_retains_all_pending_contexts.
Print Assumptions next_positive_epoch_has_no_old_mark.
Print Assumptions reset_zero_marks_are_not_fresh_epoch.
