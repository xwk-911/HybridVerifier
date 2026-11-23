From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import SymbolicState ReadCPS BranchCPS SourceExec PointResultReuse
  ContinuationReuse CheckpointCache EditedCheckpointFork LiteralEditBytes.
Import ListNotations.

(* ASCII byte refinement contract for the native suffix scanner. The replaced
   range contains ONLY the parsed if-header. Native parser/type/coordinate and
   C implementation correspondence remain interfaces, not extraction axioms. *)
Fixpoint if_header_tail (seen_brace:bool) (bytes:list nat) :=
  match bytes with
  | [] => true
  | b::rest => if edit_space b then if_header_tail seen_brace rest
      else if seen_brace then false
      else if b =? 123 then if_header_tail true rest else false
  end.

Lemma seen_brace_requires_only_spaces bytes :
  if_header_tail true bytes = forallb edit_space bytes.
Proof.
  induction bytes as [|b rest IH]; cbn; [reflexivity|].
  destruct (edit_space b); cbn; [exact IH|reflexivity].
Qed.
Lemma whitespace_prefix_is_ignored seen spaces tail :
  Forall (fun b=>edit_space b=true) spaces ->
  if_header_tail seen (spaces++tail)=if_header_tail seen tail.
Proof. intro Spaces; induction Spaces; cbn; [reflexivity|now rewrite H,IHSpaces]. Qed.
Lemma whitespace_only_is_accepted seen spaces :
  Forall (fun b=>edit_space b=true) spaces -> if_header_tail seen spaces=true.
Proof.
  intro Spaces; rewrite <- (app_nil_r spaces).
  rewrite whitespace_prefix_is_ignored by exact Spaces; reflexivity.
Qed.
Theorem one_unchanged_brace_is_accepted leading trailing :
  Forall (fun b=>edit_space b=true) leading ->
  Forall (fun b=>edit_space b=true) trailing ->
  if_header_tail false (leading++123::trailing)=true.
Proof.
  intros Leading Trailing; rewrite whitespace_prefix_is_ignored by exact Leading.
  cbn [if_header_tail edit_space]; now apply whitespace_only_is_accepted.
Qed.
Theorem a_second_brace_is_rejected leading tail :
  Forall (fun b=>edit_space b=true) leading ->
  if_header_tail true (leading++123::tail)=false.
Proof. intro Spaces; rewrite whitespace_prefix_is_ignored by exact Spaces; reflexivity. Qed.
Theorem nonlayout_body_token_is_rejected seen leading token tail :
  Forall (fun b=>edit_space b=true) leading -> edit_space token=false -> token<>123 ->
  if_header_tail seen (leading++token::tail)=false.
Proof.
  intros Leading Space Brace; rewrite whitespace_prefix_is_ignored by exact Leading.
  cbn; rewrite Space; destruct seen; [reflexivity|].
  apply Nat.eqb_neq in Brace; now rewrite Brace.
Qed.
Example CR_tabs_and_one_brace_are_layout : if_header_tail false [9;32;123;9;13]=true.
Proof. reflexivity. Qed.
Example closing_brace_is_not_layout : if_header_tail false [125]=false.
Proof. reflexivity. Qed.

Theorem raw_splice_leaves_brace_and_body_outside prefix old new tail :
  edit_splice (length prefix) (length old) new (prefix++old++123::tail)=
  prefix++new++123::tail.
Proof. apply edit_splice_exact_token. Qed.
Theorem every_prefix_byte_is_unchanged (prefix old new tail:list nat) k :
  k<length prefix -> nth_error (prefix++old++tail) k=nth_error (prefix++new++tail) k.
Proof. apply edit_preserves_prefix_bytes. Qed.
Theorem every_suffix_byte_is_unchanged (prefix old new tail:list nat) k :
  nth_error (prefix++old++tail) (length(prefix++old)+k)=
  nth_error (prefix++new++tail) (length(prefix++new)+k).
Proof. apply edit_preserves_suffix_bytes. Qed.
Theorem following_body_line_coordinates_are_unchanged prefix old new layout body line column :
  Forall (fun b=>b<>10) prefix -> Forall (fun b=>b<>10) old ->
  Forall (fun b=>b<>10) new -> Forall (fun b=>b<>10) layout ->
  edit_advance (line,column) ((prefix++old++layout)++10::body)=
  edit_advance (line,column) ((prefix++new++layout)++10::body).
Proof.
  intros Prefix Old New Layout.
  assert (A:Forall (fun b=>b<>10) (prefix++old++layout)).
  { rewrite !Forall_app; auto. }
  assert (B:Forall (fun b=>b<>10) (prefix++new++layout)).
  { rewrite !Forall_app; auto. }
  rewrite !edit_line_reset by assumption; reflexivity.
Qed.

(* Layout support grants no state or verdict. Reuse is still an actual source
   cut with the existing SourceExec residual, current model and prefix log.
   Calls/larger native control require their separate existing interfaces. *)
Theorem current_if_retains_original_cut saved code guard yes no :
  cache_input(resume_context(replace_source_suffix saved code (SIf guard yes no)))=
    cache_input(resume_context saved) /\
  cache_log(resume_context(replace_source_suffix saved code (SIf guard yes no)))=
    cache_log(resume_context saved).
Proof.
  destruct (@edited_fork_retains_actual_cut saved code (SIf guard yes no)) as [Input [Next [Log Return]]].
  split; assumption.
Qed.
Theorem current_if_executes_new_guard pred check upd saved code guard yes no :
  resume_source pred check upd (replace_source_suffix saved code (SIf guard yes no))=
  source_exec pred check upd code (cache_input(resume_context saved)) (SIf guard yes no)
    (cache_next(resume_context saved)) (cache_log(resume_context saved)) (resume_return saved).
Proof. apply edited_fork_executes_current_residual. Qed.
Theorem layout_cannot_discharge_invalid_prefix pred nl check upd saved code guard yes no vc :
  (forall next,preserves_log(resume_return saved next)) ->
  In vc (cache_log(resume_context saved)) -> ~vc_valid pred nl vc ->
  ~log_valid pred nl (snd(resume_source pred check upd
    (replace_source_suffix saved code (SIf guard yes no)))).
Proof. apply published_edit_cannot_discharge_invalid_prefix. Qed.

Print Assumptions seen_brace_requires_only_spaces.
Print Assumptions whitespace_prefix_is_ignored.
Print Assumptions whitespace_only_is_accepted.
Print Assumptions one_unchanged_brace_is_accepted.
Print Assumptions a_second_brace_is_rejected.
Print Assumptions nonlayout_body_token_is_rejected.
Print Assumptions CR_tabs_and_one_brace_are_layout.
Print Assumptions closing_brace_is_not_layout.
Print Assumptions raw_splice_leaves_brace_and_body_outside.
Print Assumptions every_prefix_byte_is_unchanged.
Print Assumptions every_suffix_byte_is_unchanged.
Print Assumptions following_body_line_coordinates_are_unchanged.
Print Assumptions current_if_retains_original_cut.
Print Assumptions current_if_executes_new_guard.
Print Assumptions layout_cannot_discharge_invalid_prefix.
