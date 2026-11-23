From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions QuantifiedSupport ProductionBinders
 BoundReadExpressions ReadArguments MixedAssertions ReadBindingPreparation ReadSourceAssertions ReadSourcePreparation ReadSourceEmbedding
 RefiningLoadExamples SourceExamples NormalizedMixedExamples.
Import ListNotations.
Definition nested_read i :=BRead(BValue(QBound i))0.
Definition nested_nl :nl_interpretation :=fun id values _=>if Nat.eq_dec id 0 then values=[7]else values=[7;9].
Definition nested_rho :valuation :=fun x=>if Nat.eq_dec x 0 then 1 else 0.
Definition nested_read_source :=ReadExists(ReadNL 0[nested_read 0]
 (ReadSep(ReadAtom(ReadData 0)[BValue(QBound 0);nested_read 0])
 (ReadExists(ReadIf(nested_read 1)
  (ReadNL 1[nested_read 1;BValue(QBound 0)]
   (ReadAtom(ReadPure(fun vs=>vs=[1;7;9]))[BValue(QFree(Sym 0));nested_read 1;BValue(QBound 0)]))
  (ReadAtom ReadEmp[]))))).
Definition prepared_outer_read :=BRead(BValue(QFree(Sym 1)))0.
Definition nested_read_prepared :=ReadNL 0[prepared_outer_read]
 (ReadSep(ReadAtom(ReadData 0)[BValue(QFree(Sym 1));prepared_outer_read])
 (ReadIf prepared_outer_read
  (ReadNL 1[prepared_outer_read;BValue(QFree(Sym 2))]
   (ReadAtom(ReadPure(fun vs=>vs=[1;7;9]))[BValue(QFree(Sym 0));prepared_outer_read;BValue(QFree(Sym 2))]))
  (ReadAtom ReadEmp[]))).
Example nested_preparation_exact :prepare_read_source[]nested_read_source 1=Some(nested_read_prepared,3).
Proof. reflexivity. Qed.
Lemma nested_source_scoped :read_formula_scoped 0 nested_read_source.
Proof. repeat constructor; cbn; lia. Qed.
Lemma nested_source_bound :below 1(read_formula_vars nested_read_source).
Proof. intros x Member; cbn in Member; destruct Member as[<-|[]]; lia. Qed.
Lemma nested_read_actual rho env i :nth_error env i=Some 1 ->bound_evaluates rho env initialized_unknown_world(nested_read i)7.
Proof.
 intro Lookup; eapply BE_read with(p:=1); [constructor; exact Lookup|reflexivity|discriminate|reflexivity].
Qed.
Lemma nested_source_model :read_source_meaning no_pred nested_nl nested_rho[]initialized_unknown_world nested_read_source(fun a=>a=1).
Proof.
 exists 1,[7]; split; [constructor; [apply nested_read_actual; reflexivity|constructor]|]. split; [reflexivity|].
 exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; tauto|]. split.
 - exists[1;7]; split.
   + constructor; [constructor; reflexivity|constructor; [apply nested_read_actual; reflexivity|constructor]].
   + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
 - exists 9,7; split; [apply nested_read_actual; reflexivity|]. exists[7;9]; split.
   + constructor; [apply nested_read_actual; reflexivity|constructor; [constructor; reflexivity|constructor]].
   + split; [reflexivity|]. exists[1;7;9]; split.
     * constructor; [constructor; reflexivity|constructor; [apply nested_read_actual; reflexivity|constructor; [constructor; reflexivity|constructor]]].
     * split; [reflexivity|intros a F; contradiction].
Qed.
Theorem nested_prepared_has_same_model :exists rho',agrees_below 1 nested_rho rho' /\
 read_source_meaning no_pred nested_nl rho'[]initialized_unknown_world nested_read_prepared(fun a=>a=1).
Proof.
 apply(@prepare_read_source_realizes nested_read_source no_pred nested_nl nested_rho[]1 nested_read_prepared 3 initialized_unknown_world(fun a=>a=1)
 ltac:(intros x F; contradiction)nested_source_bound nested_preparation_exact),nested_source_model.
Qed.
Example nested_preparation_closes_bindings :read_formula_scoped 0 nested_read_prepared /\read_binder_free nested_read_prepared /\
 below 3(read_formula_vars nested_read_prepared).
Proof.
 destruct(@prepared_read_source_closed nested_read_source[]1 nested_read_prepared 3 nested_preparation_exact)as[Scope Free].
 split; [exact Scope|]. split; [exact Free|].
 exact(@prepare_read_source_bounded nested_read_source[]1 nested_read_prepared 3 ltac:(intros x F; contradiction)nested_source_bound nested_preparation_exact).
Qed.
Example sibling_binders_have_distinct_names :prepare_read_source[]
 (ReadSep(ReadExists(ReadAtom(ReadPredicate 77)[BValue(QBound 0)]))
          (ReadExists(ReadAtom(ReadPredicate 88)[BValue(QBound 0)])))4=
 Some(ReadSep(ReadAtom(ReadPredicate 77)[BValue(QFree(Sym 4))])
             (ReadAtom(ReadPredicate 88)[BValue(QFree(Sym 5))]),6).
Proof. reflexivity. Qed.
Example read_address_and_predicate_parameters_are_prepared :prepare_read_source[Sym 0]
 (ReadExists(ReadSep(ReadAtom(ReadUndef 0)[BRead(BValue(QBound 1))0])
 (ReadAtom(ReadPredicate 77)[BValue(QBound 0);BRead(BValue(QBound 1))0])))1=
 Some(ReadSep(ReadAtom(ReadUndef 0)[BRead(BValue(QFree(Sym 0)))0])
 (ReadAtom(ReadPredicate 77)[BValue(QFree(Sym 1));BRead(BValue(QFree(Sym 0)))0]),2).
Proof. reflexivity. Qed.
Example escaping_source_binder_is_rejected :prepare_read_source[](ReadExists(ReadAtom(ReadData 0)[BValue(QBound 1);BValue(QBound 0)]))0=None.
Proof. reflexivity. Qed.
Example conditional_expression_is_not_eagerly_evaluated :prepare_bound_read[Lit 1]
 (BIf(BValue(QFree(Lit 1)))(BValue(QBound 0))(BRead(BValue(QFree(Lit 0)))0))=
 Some(BIf(BValue(QFree(Lit 1)))(BValue(QFree(Lit 1)))(BRead(BValue(QFree(Lit 0)))0)).
Proof. reflexivity. Qed.
Lemma prepared_conditional_ignores_unselected_invalid_read rho :bound_evaluates rho[]initialized_unknown_world
 (BIf(BValue(QFree(Lit 1)))(BValue(QFree(Lit 1)))(BRead(BValue(QFree(Lit 0)))0))1.
Proof. eapply BE_true with(v:=1); [constructor; reflexivity|discriminate|constructor; reflexivity]. Qed.
Theorem previous_mixed_model_is_preserved rho :read_source_meaning no_pred paired_nl rho[]initialized_unknown_world
 (embed_read_mixed paired_source)(fun a=>a=1).
Proof. apply embed_read_mixed_meaning,paired_source_meaning. Qed.
