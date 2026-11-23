From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes QuantifiedAssertions
 BoundReadExpressions ReadArguments ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 SupportedPredicateDeclarations.
Import ListNotations.
Set Implicit Arguments.
Fixpoint bound_term_scopedb depth t :=match t with
 |QFree _=>true|QBound i=>i<?depth|QUnary _ a=>bound_term_scopedb depth a
 |QBinary _ a b=>bound_term_scopedb depth a && bound_term_scopedb depth b end.
Fixpoint bound_expr_scopedb depth e :=match e with
 |BValue t=>bound_term_scopedb depth t|BLocal _ _=>true
 |BRead a _|BUnary _ a=>bound_expr_scopedb depth a
 |BBinary _ a b=>bound_expr_scopedb depth a && bound_expr_scopedb depth b
 |BIf g a b=>bound_expr_scopedb depth g && (bound_expr_scopedb depth a && bound_expr_scopedb depth b)end.
Definition arguments_scopedb depth args :=forallb(bound_expr_scopedb depth)args.
Fixpoint read_formula_scopedb depth f :=match f with
 |ReadAtom _ args=>arguments_scopedb depth args
 |ReadNL _ args body=>arguments_scopedb depth args && read_formula_scopedb depth body
 |ReadSep a b|ReadOr a b=>read_formula_scopedb depth a && read_formula_scopedb depth b
 |ReadExists body=>read_formula_scopedb(S depth)body
 |ReadIf g a b=>bound_expr_scopedb depth g && (read_formula_scopedb depth a && read_formula_scopedb depth b)end.
Lemma bound_term_scopedb_correct t :forall depth,bound_term_scopedb depth t=true <->bound_term_scoped depth t.
Proof. induction t; intro depth; cbn; try tauto; try apply Nat.ltb_lt; try apply IHt; rewrite andb_true_iff,IHt1,IHt2; tauto. Qed.
Lemma bound_expr_scopedb_correct e :forall depth,bound_expr_scopedb depth e=true <->bound_expr_scoped depth e.
Proof.
 induction e; intro depth; cbn; try tauto; try apply bound_term_scopedb_correct; try apply IHe.
 - rewrite andb_true_iff,IHe1,IHe2; tauto.
 - repeat rewrite andb_true_iff; rewrite IHe1,IHe2,IHe3; tauto.
Qed.
Lemma arguments_scopedb_correct depth args :arguments_scopedb depth args=true <->arguments_scoped depth args.
Proof.
 unfold arguments_scopedb,arguments_scoped; induction args; cbn; [split; constructor|].
 rewrite andb_true_iff,bound_expr_scopedb_correct,IHargs,Forall_cons_iff; tauto.
Qed.
Theorem read_formula_scopedb_correct f :forall depth,read_formula_scopedb depth f=true <->read_formula_scoped depth f.
Proof.
 induction f; intro depth; cbn.
 - apply arguments_scopedb_correct.
 - rewrite andb_true_iff,arguments_scopedb_correct,IHf; tauto.
 - rewrite andb_true_iff,IHf1,IHf2; tauto.
 - rewrite andb_true_iff,IHf1,IHf2; tauto.
 - apply IHf.
 - repeat rewrite andb_true_iff; rewrite bound_expr_scopedb_correct,IHf1,IHf2; tauto.
Qed.
Definition symbols_belowb n xs :=forallb(fun x=>x<?n)xs.
Lemma symbols_belowb_correct n xs :symbols_belowb n xs=true <->below n xs.
Proof.
 unfold symbols_belowb,below; rewrite forallb_forall; split; intros H x Member; [apply Nat.ltb_lt,H,Member|apply Nat.ltb_lt,H,Member].
Qed.
Definition read_declaration_syntaxb d :=read_formula_scopedb(read_predicate_arity d)(read_predicate_body d) &&
 symbols_belowb 0(read_formula_vars(read_predicate_body d)).
Theorem read_declaration_syntaxb_correct d :read_declaration_syntaxb d=true <->
 read_predicate_scoped d /\below 0(read_formula_vars(read_predicate_body d)).
Proof. unfold read_declaration_syntaxb,read_predicate_scoped; rewrite andb_true_iff,read_formula_scopedb_correct,symbols_belowb_correct; tauto. Qed.
Definition verify_scoped_declaration_raw check table nl demand id log :=
 if read_declaration_syntaxb(table id) then verify_supported_declaration_raw check table nl demand id log else(false,log).
Definition verify_scoped_declaration check table nl demand id checker :=
 let '(ok,log):=verify_scoped_declaration_raw check table nl demand id[]in ok &&forallb checker log.
Theorem verify_scoped_declaration_raw_sound check table nl demand id log final :
 verify_scoped_declaration_raw check table nl demand id log=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 read_predicate_scoped(table id) /\below 0(read_formula_vars(read_predicate_body(table id))) /\
 read_predicate_id(table id)=id /\declaration_supported check table nl demand id.
Proof.
 unfold verify_scoped_declaration_raw; destruct(read_declaration_syntaxb(table id))eqn:Syntax; [|discriminate].
 intros Run Valid; apply read_declaration_syntaxb_correct in Syntax.
 pose proof(@verify_supported_declaration_raw_certificate check table nl demand id log final Run Valid); tauto.
Qed.
Theorem verify_scoped_declaration_sound check table nl demand id checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->verify_scoped_declaration check table nl demand id checker=true ->
 read_predicate_scoped(table id) /\below 0(read_formula_vars(read_predicate_body(table id))) /\
 read_predicate_id(table id)=id /\declaration_supported check table nl demand id.
Proof.
 intros Checker Accepted; unfold verify_scoped_declaration in Accepted.
 destruct(verify_scoped_declaration_raw check table nl demand id[])as[ok log]eqn:Run.
 apply andb_true_iff in Accepted as[-> Accepted].
 eapply verify_scoped_declaration_raw_sound; [exact Run|eapply accepted_log_valid; eassumption].
Qed.
