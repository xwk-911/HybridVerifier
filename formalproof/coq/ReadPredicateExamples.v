From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders BoundReadExpressions ReadArguments MixedAssertions RefiningLoad RefiningArguments ReadCaseArguments SeededReadCaseExpansion SeededReadCompilation SeededReadConsume
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases AutomaticSeededSource SourceAssertionWellFormed ReadPredicateDeclarations
 SourceExamples RefiningLoadExamples.
Import ListNotations.
Definition self_read_body :=ReadAtom(ReadData 0)[BValue(QBound 0);BRead(BValue(QBound 0))0].
Definition self_read_declaration :=ReadPredicateDeclaration 0 1 self_read_body.
Definition self_read_pred :pred_interpretation :=fun _ args m p=>match args with [a]=>exists v,data_at a 0 v m p|_=>False end.
Theorem self_read_declaration_agrees nl :read_predicate_agreement self_read_pred nl self_read_declaration.
Proof.
 intros rho args w p Arity Sub; destruct args as[|a[|b rest]]; cbn in Arity; try discriminate.
 split.
 - intros[v[NZ[Mem Foot]]]; exists[a;v]; split.
   + constructor; [constructor; reflexivity|]. constructor; [|constructor].
     eapply BE_read with(p:=a); [constructor; reflexivity|apply Sub,Foot; reflexivity|exact NZ|exact Mem].
   + split; [exact NZ|auto].
 - intros[values[Eval Atom]]. inversion Eval as[|e addr es values1 Ha Tail]; subst.
   inversion Tail as[|e v es values2 Hv End]; subst; inversion End; subst.
   inversion Ha; subst; cbn in *.
   match goal with H:Some a=Some ?x|-_=>inversion H; subst end.
   exists v; exact Atom.
Qed.
Definition predicate_empty_context :=State(Snapshot false[][][][][])[] .
Lemma predicate_empty_model nl rho w :models self_read_pred nl rho predicate_empty_context w.
Proof.
 split; [exists(fun _=>False); split; intros a F; contradiction|].
 split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Definition self_predicate_verification :=verify_read_predicate_raw no_solver predicate_empty_context self_read_declaration[Lit 1]0[].
Example self_predicate_verification_success :self_predicate_verification=(true,[]).
Proof. reflexivity. Qed.
Example predicate_arity_rejected :verify_read_predicate_raw no_solver predicate_empty_context self_read_declaration[]0[]=(false,[]).
Proof. reflexivity. Qed.
Lemma self_predicate_concrete :self_read_pred 0[1](wmem initialized_unknown_world)(fun a=>a=1).
Proof. exists 7; split; [discriminate|split; [reflexivity|intro a; reflexivity]]. Qed.
Theorem self_predicate_verified_model :exists rho' next out,
 agrees_below 0 zero_valuation rho' /\bounded_state next out /\models self_read_pred read_nl rho' out initialized_unknown_world /\heap_wf(freeze out).
Proof.
 destruct(@verify_read_predicate_raw_sound self_read_pred read_nl zero_valuation no_solver predicate_empty_context initialized_unknown_world self_read_declaration[Lit 1]0
 (fun a=>a=1)(fun _=>False)[][](self_read_declaration_agrees read_nl)ltac:(repeat constructor; cbn; lia)no_solver_sound
 (predicate_empty_model _ _ _)ltac:(split; [constructor|reflexivity])ltac:(intros x F; contradiction)
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)ltac:(constructor)
 ltac:(repeat constructor; intros resolved Eq; cbn in Eq; inversion Eq; subst; exact I)
 self_predicate_concrete ltac:(intros a H; exact H)ltac:(intros a F; contradiction)ltac:(intros a F; contradiction)
 ltac:(intros a H F; contradiction)self_predicate_verification_success ltac:(constructor))
 as(rho' & next & out & Agree & Le & Bound & Model & Wf).
 exists rho',next,out; tauto.
Qed.
(* A pure borrowed read has empty logical footprint and depends on permission
   outside it. No memory/footprint-only predicate can represent this body at its
   original empty footprint; elaboration must add the read ownership. *)
Definition borrowed_read_body :=ReadAtom(ReadPure(fun vs=>vs=[7]))[BRead(BValue(QFree(Lit 1)))0].
Definition borrowed_read_declaration :=ReadPredicateDeclaration 1 0 borrowed_read_body.
Definition denied_read_world :=World m_entry(fun _=>False)(fun _=>None).
Lemma borrowed_read_available pred nl rho :read_source_meaning pred nl rho[]initialized_unknown_world borrowed_read_body(fun _=>False).
Proof.
 exists[7]; split.
 - constructor; [|constructor]. eapply BE_read with(p:=1); [constructor; reflexivity|reflexivity|discriminate|reflexivity].
 - split; [reflexivity|intros a F; contradiction].
Qed.
Lemma borrowed_read_denied pred nl rho p :~read_source_meaning pred nl rho[]denied_read_world borrowed_read_body p.
Proof.
 intros[values[Eval Atom]]; inversion Eval as[|e v es rest Head Tail]; subst.
 inversion Head; subst; contradiction.
Qed.
Theorem borrowed_read_has_no_exact_footprint_interpretation pred nl :~read_predicate_agreement pred nl borrowed_read_declaration.
Proof.
 intro Agreement.
 assert(pred 1[](wmem initialized_unknown_world)(fun _=>False))as Block.
 { apply(Agreement zero_valuation[]initialized_unknown_world(fun _=>False));
   [reflexivity|intros a F; contradiction|apply borrowed_read_available]. }
 apply(@borrowed_read_denied pred nl zero_valuation(fun _=>False)).
 apply(Agreement zero_valuation[]denied_read_world(fun _=>False)); [reflexivity|intros a F; contradiction|exact Block].
Qed.
Definition borrowed_check_context :=State(Snapshot true[][][][][])[] .
Example borrowed_body_symbolic_check_succeeds :verify_read_predicate_raw no_solver borrowed_check_context borrowed_read_declaration[]0[]=(true,[]).
Proof. reflexivity. Qed.
Theorem symbolic_body_check_does_not_certify_agreement pred nl :
 verify_read_predicate_raw no_solver borrowed_check_context borrowed_read_declaration[]0[]=(true,[]) /\
 ~read_predicate_agreement pred nl borrowed_read_declaration.
Proof. split; [exact borrowed_body_symbolic_check_succeeds|apply borrowed_read_has_no_exact_footprint_interpretation]. Qed.
Definition borrowed_case :=ReadSourceCase(ReadLeaf(ReadPure(fun vs=>vs=[7]))[BRead(BValue(QFree(Lit 1)))0])[].
Definition borrowed_path :=Eval cbv in snd(nth 0(expand_seeded_read_case no_solver borrowed_check_context borrowed_case 0)
 ([],RefiningArgumentPath[]0 borrowed_check_context[])).
Lemma borrowed_path_member :In([],borrowed_path)(expand_seeded_read_case no_solver borrowed_check_context borrowed_case 0).
Proof. left; reflexivity. Qed.
Lemma borrowed_expanded_heap :heap_meaning no_pred(fun _=>7)(h(freeze(refined_context borrowed_path)))(wmem initialized_unknown_world)(fun a=>a=1).
Proof.
 exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; tauto|].
 split; [split; [discriminate|split; [reflexivity|intro a; reflexivity]]|intros a F; contradiction].
Qed.
Theorem borrowed_read_compiles_with_ownership :
 mixed_meaning no_pred read_nl zero_valuation[]initialized_unknown_world
 (compile_seeded_source no_solver borrowed_check_context[]borrowed_read_body 0)(fun a=>a=1).
Proof.
 apply(@compiled_seeded_source_cases no_pred read_nl zero_valuation initialized_unknown_world no_solver borrowed_check_context[]borrowed_read_body 0[borrowed_case]0(fun a=>a=1)
 ltac:(intros x F; contradiction)ltac:(intros x F; cbn in F; contradiction)eq_refl).
 exists zero_valuation; split; [intros x H; reflexivity|]. exists borrowed_case; split; [left; reflexivity|].
 apply close_seeded_paths_member; exists[],borrowed_path; split; [exact borrowed_path_member|].
 apply(@closed_seeded_path_meaning no_pred read_nl zero_valuation initialized_unknown_world no_solver borrowed_check_context borrowed_case 0[]borrowed_path(fun a=>a=1)
 ltac:(intros x F; contradiction)ltac:(intros x F; cbn in F; contradiction)borrowed_path_member).
 exists(fun _=>7); split; [intros x H; lia|]. split; [exact borrowed_expanded_heap|].
 split; [repeat split; reflexivity|]. split; [reflexivity|repeat constructor; discriminate].
Qed.
Theorem pure_read_logical_and_expanded_footprints_differ :
 read_source_meaning no_pred read_nl zero_valuation[]initialized_unknown_world borrowed_read_body(fun _=>False) /\
 mixed_meaning no_pred read_nl zero_valuation[]initialized_unknown_world
 (compile_seeded_source no_solver borrowed_check_context[]borrowed_read_body 0)(fun a=>a=1) /\
 ~((fun _ :nat=>False)1 <->(fun a=>a=1)1).
Proof. split; [apply borrowed_read_available|]. split; [exact borrowed_read_compiles_with_ownership|tauto]. Qed.
