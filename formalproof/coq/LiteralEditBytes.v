From Coq Require Import List Arith Bool Lia ZArith.
From HybridQCP Require Import Memory SymbolicState ReadCPS EvalModes Expressions
  BranchCPS ConditionalEval AssignmentCPS SourceExec PointResultReuse ContinuationReuse.
Import ListNotations.
Set Implicit Arguments.

(* Byte-level specification of edit5, below the existing semantic cut theorem.
   Bytes are natural ASCII codes, so positions count bytes, not Unicode glyphs.
   The unchanged, already parsed LHS header and its native name/type binding
   remain an interface. This is not a verified parser for arbitrary C. *)
Definition edit_digit b := (48 <=? b) && (b <=? 57).
Definition edit_space b := (b =? 9) || (b =? 13) || (b =? 32).
Fixpoint edit_decimal acc bytes := match bytes with
  | [] => acc
  | b::rest => edit_decimal (10*acc+(b-48)) rest end.
Fixpoint edit_scan_decimal acc bytes := match bytes with
  | [] => (acc,[])
  | b::rest => if edit_digit b then edit_scan_decimal (10*acc+(b-48)) rest
               else (acc,bytes) end.
Fixpoint edit_skip_space bytes := match bytes with
  | [] => []
  | b::rest => if edit_space b then edit_skip_space rest else bytes end.
Definition edit_terminator bytes :=
  match edit_skip_space bytes with [59] => true | _ => false end.
Definition edit_parse_rhs limit bytes := match bytes with
  | [] => None
  | b::_ => if edit_digit b then
      let '(value,tail) := edit_scan_decimal 0 bytes in
      if (value <=? limit) && edit_terminator tail then Some value else None
    else None end.

Record edit_canonical digits value := EditCanonical {
  edit_nonempty : digits <> [];
  edit_digits : Forall (fun b => edit_digit b = true) digits;
  edit_no_octal : hd 48 digits <> 48 \/ digits = [48];
  edit_value : edit_decimal 0 digits = value
}.

Lemma edit_space_not_digit b : edit_space b = true -> edit_digit b = false.
Proof.
  unfold edit_space; repeat rewrite orb_true_iff; repeat rewrite Nat.eqb_eq.
  intros [[Eq|Eq]|Eq]; subst b; reflexivity.
Qed.
Lemma edit_digit_not_newline b : edit_digit b = true -> b <> 10.
Proof. unfold edit_digit; rewrite andb_true_iff, !Nat.leb_le; lia. Qed.
Lemma edit_space_not_newline b : edit_space b = true -> b <> 10.
Proof.
  unfold edit_space; repeat rewrite orb_true_iff; repeat rewrite Nat.eqb_eq; lia.
Qed.
Lemma edit_skip_space_prefix spaces suffix :
  Forall (fun b => edit_space b = true) spaces ->
  edit_skip_space (spaces++suffix) = edit_skip_space suffix.
Proof. intro H; induction H; cbn; [reflexivity|now rewrite H,IHForall]. Qed.
Lemma edit_space_terminator spaces :
  Forall (fun b => edit_space b = true) spaces ->
  edit_terminator (spaces++[59]) = true.
Proof. intro H; unfold edit_terminator; rewrite edit_skip_space_prefix by exact H; reflexivity. Qed.
Lemma edit_stopping_suffix spaces :
  Forall (fun b => edit_space b = true) spaces ->
  match spaces++[59] with [] => True | b::_ => edit_digit b = false end.
Proof. destruct spaces as [|b rest]; cbn; [reflexivity|]. inversion 1; now apply edit_space_not_digit. Qed.
Lemma edit_scan_digits digits : forall acc tail,
  Forall (fun b => edit_digit b = true) digits ->
  (match tail with [] => True | b::_ => edit_digit b = false end) ->
  edit_scan_decimal acc (digits++tail) = (edit_decimal acc digits,tail).
Proof.
  induction digits as [|b rest IH]; intros acc tail Digits Stop.
  - destruct tail as [|x xs]; cbn in *; [reflexivity|now rewrite Stop].
  - inversion Digits; subst; cbn; rewrite H1; apply IH; assumption.
Qed.
Theorem edited_decimal_parses_new_value digits value limit spaces :
  edit_canonical digits value -> value <= limit ->
  Forall (fun b => edit_space b = true) spaces ->
  edit_parse_rhs limit (digits++spaces++[59]) = Some value.
Proof.
  intros [Nonempty Digits Leading Value] Bound Spaces.
  pose proof (@edit_scan_digits digits 0 (spaces++[59]) Digits
    (edit_stopping_suffix Spaces)) as Scan.
  rewrite Value in Scan.
  destruct digits as [|b rest]; [contradiction|].
  pose proof (Forall_inv Digits) as Digit.
  change ((if edit_digit b then
    let '(parsed,tail) := edit_scan_decimal 0 ((b::rest)++spaces++[59]) in
    if (parsed <=? limit) && edit_terminator tail then Some parsed else None
    else None) = Some value).
  rewrite Digit,Scan,edit_space_terminator by exact Spaces.
  apply Nat.leb_le in Bound. now rewrite Bound.
Qed.

(* Immutable original slices: the native buffer builder must read every edit
   offset from the old private buffer, never from the partially resized one. *)
Definition edit_splice prefix width (replacement original:list nat) :=
  firstn prefix original ++ replacement ++ skipn (prefix+width) original.
Theorem edit_splice_exact_token header old new tail :
  edit_splice (length header) (length old) new (header++old++tail) = header++new++tail.
Proof.
  unfold edit_splice.
  rewrite firstn_app,firstn_all,Nat.sub_diag; cbn.
  rewrite app_nil_r,skipn_app,skipn_all2 by lia.
  replace (length header+length old-length header) with (length old) by lia.
  rewrite skipn_app,skipn_all,Nat.sub_diag; reflexivity.
Qed.
Lemma edit_suffix_index (prefix suffix:list nat) k :
  nth_error (prefix++suffix) (length prefix+k) = nth_error suffix k.
Proof. rewrite nth_error_app2 by lia; f_equal; lia. Qed.
Theorem edit_preserves_suffix_bytes (header old new tail:list nat) k :
  nth_error (header++old++tail) (length (header++old)+k) =
  nth_error (header++new++tail) (length (header++new)+k).
Proof. rewrite !app_assoc,!edit_suffix_index; reflexivity. Qed.
Theorem edit_preserves_prefix_bytes (header old new tail:list nat) k :
  k < length header ->
  nth_error (header++old++tail) k = nth_error (header++new++tail) k.
Proof. intro Bound; now rewrite !nth_error_app1 by exact Bound. Qed.

(* A finite batch uses old absolute offsets. The checked plan lists disjoint,
   ordered ranges; gaps and the final tail are copied from the original source.
   This is the shape of InputSnapshotPrepareLiterals's two-cursor copy loop. *)
Record edit_chunk := EditChunk {
  edit_gap : list nat; edit_old : list nat; edit_new : list nat
}.
Record edit_patch := EditPatch {
  edit_offset : nat; edit_width : nat; edit_replacement : list nat
}.
Fixpoint edit_old_chunks chunks tail := match chunks with
  | [] => tail
  | c::rest => edit_gap c ++ edit_old c ++ edit_old_chunks rest tail end.
Fixpoint edit_new_chunks chunks tail := match chunks with
  | [] => tail
  | c::rest => edit_gap c ++ edit_new c ++ edit_new_chunks rest tail end.
Fixpoint edit_chunk_plan cursor chunks := match chunks with
  | [] => []
  | c::rest => EditPatch (cursor+length (edit_gap c)) (length (edit_old c)) (edit_new c) ::
      edit_chunk_plan (cursor+length (edit_gap c)+length (edit_old c)) rest end.
Fixpoint edit_copy_plan original cursor patches := match patches with
  | [] => Some (skipn cursor original)
  | p::rest =>
      if (cursor <=? edit_offset p) && (edit_offset p+edit_width p <=? length original) then
        match edit_copy_plan original (edit_offset p+edit_width p) rest with
        | Some remaining => Some (firstn (edit_offset p-cursor) (skipn cursor original) ++
                                   edit_replacement p ++ remaining)
        | None => None end
      else None end.
Theorem edit_batch_copies_immutable_original chunks : forall prefix tail,
  edit_copy_plan (prefix++edit_old_chunks chunks tail) (length prefix)
    (edit_chunk_plan (length prefix) chunks) = Some (edit_new_chunks chunks tail).
Proof.
  induction chunks as [|[gap old new] rest IH]; intros prefix tail.
  - cbn; rewrite skipn_app,skipn_all,Nat.sub_diag; reflexivity.
  - cbn [edit_copy_plan edit_chunk_plan edit_old_chunks edit_new_chunks edit_gap edit_old edit_new
         edit_offset edit_width edit_replacement].
    assert (Bounds: ((length prefix <=? length prefix+length gap) &&
       (length prefix+length gap+length old <=? length (prefix++gap++old++edit_old_chunks rest tail)))=true).
    { apply andb_true_iff; split; apply Nat.leb_le; repeat rewrite length_app; lia. }
    rewrite Bounds.
    assert (Slice:firstn (length prefix+length gap-length prefix)
      (skipn (length prefix) (prefix++gap++old++edit_old_chunks rest tail)) = gap).
    { replace (length prefix+length gap-length prefix) with (length gap) by lia.
      rewrite skipn_app,skipn_all,Nat.sub_diag; cbn.
      rewrite firstn_app,firstn_all,Nat.sub_diag; cbn; now rewrite app_nil_r. }
    rewrite Slice.
    pose proof (IH (prefix++gap++old) tail) as Remaining.
    repeat rewrite length_app in Remaining.
    repeat rewrite <- app_assoc in Remaining.
    replace (length prefix+(length gap+length old)) with
      (length prefix+length gap+length old) in Remaining by lia.
    now rewrite Remaining.
Qed.

(* The actual ASCII LF transition. CR is an ordinary column byte, matching
   InputSnapshotSourceOffset's search for '\n'. *)
Definition edit_position := (nat*nat)%type.
Definition edit_byte_position (p:edit_position) b :=
  if b =? 10 then (S (fst p),0) else (fst p,S (snd p)).
Fixpoint edit_advance (p:edit_position) bytes := match bytes with
  | [] => p | b::rest => edit_advance (edit_byte_position p b) rest end.
Lemma edit_advance_append a b p : edit_advance p (a++b) = edit_advance (edit_advance p a) b.
Proof. revert p; induction a; intros p; cbn; auto. Qed.
Lemma edit_advance_without_newline bytes :
  Forall (fun b => b <> 10) bytes -> forall line column,
  edit_advance (line,column) bytes = (line,column+length bytes).
Proof.
  intro H; induction H; intros line column; cbn; [f_equal; lia|].
  unfold edit_byte_position; cbn; apply Nat.eqb_neq in H; rewrite H,IHForall.
  f_equal; lia.
Qed.
Lemma edit_digits_without_newline digits value :
  edit_canonical digits value -> Forall (fun b => b <> 10) digits.
Proof.
  intros [_ Digits _ _]; eapply Forall_impl; [|exact Digits].
  intros b Digit; now apply edit_digit_not_newline.
Qed.
Lemma edit_line_reset line column bytes rest :
  Forall (fun b => b <> 10) bytes ->
  edit_advance (line,column) (bytes++10::rest) = edit_advance (S line,0) rest.
Proof.
  intro NoLF; rewrite edit_advance_append,edit_advance_without_newline by exact NoLF.
  reflexivity.
Qed.
Theorem edit_preserves_following_line_positions header old new tail rest line column oldv newv :
  Forall (fun b => b <> 10) header -> Forall (fun b => b <> 10) tail ->
  edit_canonical old oldv -> edit_canonical new newv ->
  edit_advance (line,column) ((header++old++tail)++10::rest) =
  edit_advance (line,column) ((header++new++tail)++10::rest).
Proof.
  intros Header Tail Old New.
  assert (A:Forall (fun b => b<>10) (header++old++tail)).
  { repeat rewrite Forall_app; split; [exact Header|].
    split; [eapply edit_digits_without_newline; exact Old|exact Tail]. }
  assert (B:Forall (fun b => b<>10) (header++new++tail)).
  { repeat rewrite Forall_app; split; [exact Header|].
    split; [eapply edit_digits_without_newline; exact New|exact Tail]. }
  rewrite !edit_line_reset by assumption; reflexivity.
Qed.
Theorem edit_end_column_delta (header old new tail:list nat) column :
  Z.sub (Z.of_nat (column+length (header++new++tail)))
    (Z.of_nat (column+length (header++old++tail))) =
  Z.sub (Z.of_nat (length new)) (Z.of_nat (length old)).
Proof. rewrite !length_app,!Nat2Z.inj_add; lia. Qed.

(* A local assignment's header is checked byte-for-byte. Mapping its already
   parsed identifier to the unchanged native variable/type remains explicit.
   The RHS parser above checks actual ASCII digits, spaces and semicolon. *)
Definition edit_source_assignment loc variable ty value :=
  SAssign loc (LocalLvalue variable) (CAtom (EValue (Lit value))) ty.
Definition edit_parse_assignment limit loc variable ty header bytes :=
  if list_eq_dec Nat.eq_dec (firstn (length header) bytes) header then
    match edit_parse_rhs limit (skipn (length header) bytes) with
    | Some value => Some (edit_source_assignment loc variable ty value)
    | None => None end
  else None.
Theorem edit_bytes_decode_current_assignment header old new spaces value limit loc variable ty :
  edit_canonical new value -> value <= limit ->
  Forall (fun b => edit_space b = true) spaces ->
  edit_parse_assignment limit loc variable ty header
    (edit_splice (length header) (length old) new (header++old++spaces++[59])) =
  Some (edit_source_assignment loc variable ty value).
Proof.
  intros Canon Bound Spaces; rewrite edit_splice_exact_token.
  unfold edit_parse_assignment.
  rewrite firstn_app,firstn_all,Nat.sub_diag; cbn; rewrite app_nil_r.
  destruct (list_eq_dec Nat.eq_dec header header); [|contradiction].
  rewrite skipn_app,skipn_all,Nat.sub_diag; cbn.
  now rewrite (@edited_decimal_parses_new_value new value limit spaces).
Qed.
Theorem edit_decoded_assignment_executes_current_rhs pred check upd saved code
    header old new spaces value limit loc variable ty body :
  edit_canonical new value -> value <= limit ->
  Forall (fun b => edit_space b = true) spaces ->
  edit_parse_assignment limit loc variable ty header
    (edit_splice (length header) (length old) new (header++old++spaces++[59])) = Some body ->
  resume_source pred check upd (replace_source_suffix saved code body) =
  source_exec pred check upd code (cache_input (resume_context saved))
    (edit_source_assignment loc variable ty value)
    (cache_next (resume_context saved)) (cache_log (resume_context saved)) (resume_return saved).
Proof.
  intros Canon Bound Spaces Parsed.
  rewrite (@edit_bytes_decode_current_assignment header old new spaces value limit loc variable ty Canon Bound Spaces) in Parsed.
  inversion Parsed; subst body; apply edited_suffix_executes_current_statement.
Qed.
Theorem edit_decoded_assignment_retains_prefix_debt pred check upd saved code body :
  (forall next, preserves_log (resume_return saved next)) ->
  forall vc, In vc (cache_log (resume_context saved)) ->
  In vc (snd (resume_source pred check upd (replace_source_suffix saved code body))).
Proof. apply edited_suffix_keeps_prefix_vcs. Qed.
Theorem edit_decoded_assignment_cannot_discharge_invalid_prefix pred nl check upd saved code body vc :
  (forall next, preserves_log (resume_return saved next)) ->
  In vc (cache_log (resume_context saved)) -> ~ vc_valid pred nl vc ->
  ~ log_valid pred nl (snd (resume_source pred check upd (replace_source_suffix saved code body))).
Proof. apply edited_suffix_does_not_discharge_old_invalid_vc. Qed.

(* Negative witnesses for the guards, using executable byte definitions. *)
Theorem edit_same_line_successor_column_moves :
  edit_advance (5,0) ([50]++[59;32;120]) <>
  edit_advance (5,0) ([49;50;51]++[59;32;120]).
Proof. cbn; discriminate. Qed.
Theorem edit_leading_zero_is_not_canonical_decimal :
  ~ edit_canonical [48;49] 1.
Proof. intros [_ _ Choice _]; destruct Choice as [Leading|Zero];
  [apply Leading; reflexivity|discriminate]. Qed.
Theorem edit_changed_newline_moves_later_line :
  edit_advance (5,0) [50;59;10;120] <> edit_advance (5,0) [49;50;51;59;120].
Proof. cbn; discriminate. Qed.
Theorem edit_two_old_offsets_must_not_index_resized_prefix :
  nth_error [50;59;51;59] 2 = Some 51 /\
  nth_error [57;56;55;59;51;59] 4 = Some 51 /\
  nth_error [57;56;55;59;51;59] 2 <> Some 51.
Proof. cbn; repeat split; discriminate || reflexivity. Qed.

Theorem edit_local_literal_introduces_no_symbolic_variables loc variable ty value :
  statement_vars (edit_source_assignment loc variable ty value) = [].
Proof. reflexivity. Qed.

Print Assumptions edit_space_not_digit.
Print Assumptions edit_digit_not_newline.
Print Assumptions edit_space_not_newline.
Print Assumptions edit_skip_space_prefix.
Print Assumptions edit_space_terminator.
Print Assumptions edit_stopping_suffix.
Print Assumptions edit_scan_digits.
Print Assumptions edited_decimal_parses_new_value.
Print Assumptions edit_splice_exact_token.
Print Assumptions edit_suffix_index.
Print Assumptions edit_preserves_suffix_bytes.
Print Assumptions edit_preserves_prefix_bytes.
Print Assumptions edit_batch_copies_immutable_original.
Print Assumptions edit_advance_append.
Print Assumptions edit_advance_without_newline.
Print Assumptions edit_digits_without_newline.
Print Assumptions edit_line_reset.
Print Assumptions edit_preserves_following_line_positions.
Print Assumptions edit_end_column_delta.
Print Assumptions edit_bytes_decode_current_assignment.
Print Assumptions edit_decoded_assignment_executes_current_rhs.
Print Assumptions edit_decoded_assignment_retains_prefix_debt.
Print Assumptions edit_decoded_assignment_cannot_discharge_invalid_prefix.
Print Assumptions edit_same_line_successor_column_moves.
Print Assumptions edit_leading_zero_is_not_canonical_decimal.
Print Assumptions edit_changed_newline_moves_later_line.
Print Assumptions edit_two_old_offsets_must_not_index_resized_prefix.
Print Assumptions edit_local_literal_introduces_no_symbolic_variables.
