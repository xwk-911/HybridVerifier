From Coq Require Import Arith Bool List.
From HybridQCP Require Import SymbolicState.

(* Exact full-request identities, abstracting native string equality (not a
   hash-collision assumption). Payload origin covers prompt, response, reason
   and decision provenance together. Native construction/extraction and
   checker soundness are separate interfaces. A cache answer is not vc_valid. *)
Inductive checker_answer := Unresolved | Supported | Rejected.
Record checker_record := CheckerRecord {
  checked_request : option nat;
  payload_origin : option nat;
  answer : checker_answer
}.
Definition cleared_record := CheckerRecord None None Unresolved.
Definition terminal record :=
  match answer record with Unresolved=>false | _=>true end.
Definition matches current record :=
  match checked_request record with Some key=>Nat.eqb key current | None=>false end.
Definition choose_incoming current allow old incoming :=
  allow && matches current incoming &&
    (terminal incoming || negb(matches current old) || negb(terminal old)).
Definition merge_record current allow old incoming :=
  if choose_incoming current allow old incoming then incoming
  else if matches current old then old else cleared_record.
Definition coherent record := match checked_request record with
  | None=>payload_origin record=None /\ answer record=Unresolved
  | Some key=>payload_origin record=Some key end.

Theorem cleared_record_is_coherent : coherent cleared_record.
Proof. split; reflexivity. Qed.
Theorem merge_selects_one_whole_record current allow old incoming :
  merge_record current allow old incoming=old \/
  merge_record current allow old incoming=incoming \/
  merge_record current allow old incoming=cleared_record.
Proof.
  unfold merge_record; destruct(choose_incoming current allow old incoming);
  [right;left;reflexivity|destruct(matches current old);auto].
Qed.
Theorem merge_preserves_payload_binding current allow old incoming :
  coherent old -> coherent incoming -> coherent(merge_record current allow old incoming).
Proof.
  intros Old Incoming.
  destruct(merge_selects_one_whole_record current allow old incoming) as [E|[E|E]];
  rewrite E; auto using cleared_record_is_coherent.
Qed.
Theorem retagging_an_old_payload_is_incoherent old_key new_key result :
  old_key<>new_key -> ~coherent(CheckerRecord (Some new_key) (Some old_key) result).
Proof. cbn; intros Different Equal; inversion Equal; contradiction. Qed.
Lemma incoming_selection_requires_current_binding current allow old incoming :
  choose_incoming current allow old incoming=true -> matches current incoming=true.
Proof. unfold choose_incoming; repeat rewrite andb_true_iff; intuition. Qed.
Theorem terminal_merge_has_current_binding current allow old incoming :
  answer(merge_record current allow old incoming)<>Unresolved ->
  matches current (merge_record current allow old incoming)=true.
Proof.
  unfold merge_record; destruct(choose_incoming current allow old incoming)eqn:New.
  - intros _; now apply incoming_selection_requires_current_binding in New.
  - destruct(matches current old)eqn:Old; [auto|cbn;tauto].
Qed.
Theorem unknown_new_request_cannot_inherit_stale_support current allow old incoming :
  matches current old=false -> answer incoming=Unresolved ->
  answer(merge_record current allow old incoming)=Unresolved.
Proof.
  intros Old Incoming; unfold merge_record; rewrite Old.
  destruct(choose_incoming current allow old incoming); cbn; assumption || reflexivity.
Qed.
Theorem same_request_placeholder_keeps_terminal current allow old incoming :
  matches current old=true -> terminal old=true -> answer incoming=Unresolved ->
  merge_record current allow old incoming=old.
Proof.
  intros Match Terminal Incoming; unfold merge_record,choose_incoming.
  rewrite Match,Terminal; unfold terminal at 1; rewrite Incoming.
  cbn; rewrite andb_false_r; reflexivity.
Qed.
Theorem stale_incoming_never_overwrites_current current allow old incoming :
  matches current old=true -> matches current incoming=false ->
  merge_record current allow old incoming=old.
Proof.
  intros Old Incoming; unfold merge_record,choose_incoming; rewrite Old,Incoming.
  destruct allow; reflexivity.
Qed.
Theorem current_terminal_incoming_is_adopted current old incoming :
  matches current incoming=true -> terminal incoming=true ->
  merge_record current true old incoming=incoming.
Proof.
  intros Match Terminal; unfold merge_record,choose_incoming; rewrite Match,Terminal.
  reflexivity.
Qed.
Theorem unbound_incoming_cannot_authorize current allow old incoming :
  checked_request incoming=None -> matches current old=false ->
  merge_record current allow old incoming=cleared_record.
Proof.
  intros Unbound Old; unfold merge_record,choose_incoming.
  assert(matches current incoming=false) as New by (unfold matches;now rewrite Unbound).
  rewrite Old,New; destruct allow; reflexivity.
Qed.
Theorem disabled_incoming_and_stale_old_are_cleared current old incoming :
  matches current old=false -> merge_record current false old incoming=cleared_record.
Proof. intro Old; unfold merge_record,choose_incoming; cbn;now rewrite Old. Qed.
Theorem same_request_rejection_is_not_lost current allow old incoming :
  matches current old=true -> answer old=Rejected -> answer incoming=Unresolved ->
  answer(merge_record current allow old incoming)=Rejected.
Proof.
  intros Match Old Incoming.
  rewrite same_request_placeholder_keeps_terminal; auto.
  unfold terminal; now rewrite Old.
Qed.

Definition merge_vc_metadata (goal:hybrid_vc) current allow old incoming :=
  (goal,merge_record current allow old incoming).
Theorem metadata_merge_retains_original_vc goal current allow old incoming :
  fst(merge_vc_metadata goal current allow old incoming)=goal.
Proof. reflexivity. Qed.
Definition checked_vc_valid pred nl (view:hybrid_vc*checker_record) :=
  vc_valid pred nl (fst view) /\ coherent(snd view) /\ answer(snd view)=Supported.
Theorem no_record_merge_validates_false_original_vc pred nl goal current allow old incoming :
  ~vc_valid pred nl goal ->
  ~checked_vc_valid pred nl (merge_vc_metadata goal current allow old incoming).
Proof. intros Invalid [Goal _]; exact (Invalid Goal). Qed.

Print Assumptions cleared_record_is_coherent.
Print Assumptions merge_selects_one_whole_record.
Print Assumptions merge_preserves_payload_binding.
Print Assumptions retagging_an_old_payload_is_incoherent.
Print Assumptions incoming_selection_requires_current_binding.
Print Assumptions terminal_merge_has_current_binding.
Print Assumptions unknown_new_request_cannot_inherit_stale_support.
Print Assumptions same_request_placeholder_keeps_terminal.
Print Assumptions stale_incoming_never_overwrites_current.
Print Assumptions current_terminal_incoming_is_adopted.
Print Assumptions unbound_incoming_cannot_authorize.
Print Assumptions disabled_incoming_and_stale_old_are_cleared.
Print Assumptions same_request_rejection_is_not_lost.
Print Assumptions metadata_merge_retains_original_vc.
Print Assumptions no_record_merge_validates_false_original_vc.
