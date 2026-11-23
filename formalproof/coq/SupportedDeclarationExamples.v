From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions BoundReadExpressions ReadArguments RefiningLoad RefiningArguments
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadResourceSeeds ReadSeedParameters
 SeededReadCaseExpansion SeededReadConsume SeededReadCompilation AutomaticSeededSource
 ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality NLFootprintSupport SupportedRecursiveConsume SupportedPredicateDeclarations
 SourceExamples RefiningLoadExamples.
Import ListNotations.
Definition owned_nl_body :=ReadNL 0[BValue(QBound 0)]
 (ReadAtom(ReadData 0)[BValue(QBound 0);BValue(QFree(Lit 7))]).
Definition owned_nl_table id :=ReadPredicateDeclaration id 1 owned_nl_body.
Definition owned_nl_case a :=ReadSourceCase(ReadLeaf(ReadData 0)[BValue(QFree(Lit a));BValue(QFree(Lit 7))])
 [ReadNLCondition 0[BValue(QFree(Lit a))]].
Definition owned_nl_path a :=Eval cbv in snd(nth 0(expand_seeded_read_case no_solver owned_predicate_context(owned_nl_case a)0)
 ([],RefiningArgumentPath[]0 owned_predicate_context[])).
Lemma owned_nl_expansion a :expand_seeded_read_case no_solver owned_predicate_context(owned_nl_case a)0=
 [([Storage(Cell(Sym 0)0(Some(Sym 1)))],owned_nl_path a)].
Proof. reflexivity. Qed.
Lemma owned_nl_member a :In([Storage(Cell(Sym 0)0(Some(Sym 1)))],owned_nl_path a)
 (expand_seeded_read_case no_solver owned_predicate_context(owned_nl_case a)0).
Proof. left; reflexivity. Qed.
Lemma owned_nl_compilation_supported pred rho w a p :
 mixed_meaning pred read_nl rho[]w(compile_seeded_source no_solver owned_predicate_context[Lit a]owned_nl_body 0)p ->
 mixed_supported pred read_nl read_nl_demand rho[]w(compile_seeded_source no_solver owned_predicate_context[Lit a]owned_nl_body 0)p.
Proof.
 intro Body; unfold mixed_supported.
 apply(@compiled_seeded_source_cases pred read_nl rho w no_solver owned_predicate_context[Lit a]owned_nl_body 0[owned_nl_case a]0 p
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)eq_refl)in Body.
 destruct Body as[r1[A1[c[[<-|F]Body]]]]; [|contradiction].
 apply close_seeded_paths_member in Body as[rs[path[Member Body]]]. rewrite owned_nl_expansion in Member.
 destruct Member as[Eq|F]; [inversion Eq; subst rs path|contradiction].
 apply(@closed_seeded_path_meaning pred read_nl r1 w no_solver owned_predicate_context(owned_nl_case a)0
 [Storage(Cell(Sym 0)0(Some(Sym 1)))](owned_nl_path a)p
 ltac:(intros x F; contradiction)ltac:(intros x F; cbn in F; contradiction)(owned_nl_member a))in Body.
 destruct Body as[r2[A2[Heap Checks]]].
 apply(@compiled_seeded_source_cases pred(supported_nl read_nl read_nl_demand p)rho w no_solver owned_predicate_context[Lit a]owned_nl_body 0[owned_nl_case a]0 p
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)eq_refl).
 exists r1; split; [exact A1|]. exists(owned_nl_case a); split; [left; reflexivity|].
 apply close_seeded_paths_member; exists[Storage(Cell(Sym 0)0(Some(Sym 1)))],(owned_nl_path a); split; [apply owned_nl_member|].
 apply(@closed_seeded_path_meaning pred(supported_nl read_nl read_nl_demand p)r1 w no_solver owned_predicate_context(owned_nl_case a)0
 [Storage(Cell(Sym 0)0(Some(Sym 1)))](owned_nl_path a)p
 ltac:(intros x F; contradiction)ltac:(intros x F; cbn in F; contradiction)(owned_nl_member a)).
 exists r2; split; [exact A2|]. split; [exact Heap|].
 destruct Checks as[Conditions[Match Tests]].
 cbn in Match; injection Match as Eq0 Eq1 Eq2.
 cbn in Conditions|-*.
 split.
 - change(True /\ ((read_nl 0[r2 2]w /\Forall p[r2 2]) /\ ([]:list nat)=[])).
   change(True /\ (read_nl 0[r2 2]w /\ ([]:list nat)=[]))in Conditions.
   destruct Conditions as[Spine[NL Done]]. split; [exact I|]. split; [|reflexivity]. split; [exact NL|].
   constructor; [|constructor].
   destruct Heap as[pc[pe[D[J[[Nonzero[Cell Own]]Empty]]]]].
   apply J; left; apply Own; change(r2 2=r2 0); congruence.
 - split; [cbn; congruence|exact Tests].
Qed.
Theorem owned_nl_declaration_supported id :declaration_supported no_solver owned_nl_table read_nl read_nl_demand id.
Proof.
 intros rho w args Arity p Sub Body; destruct args as[|a[|b rest]]; cbn in Arity; try discriminate.
 change(mixed_supported(recursive_read_predicates no_solver owned_nl_table read_nl)read_nl read_nl_demand rho[]w
 (compile_seeded_source no_solver owned_predicate_context[Lit a]owned_nl_body 0)p).
 apply owned_nl_compilation_supported; exact Body.
Qed.
Definition owned_nl_verification :=verify_supported_declaration_raw no_solver owned_nl_table read_nl read_nl_demand 0[].
Definition owned_nl_verification_log :=Eval cbv -[declaration_support_goal] in snd owned_nl_verification.
Example owned_nl_verification_runs :owned_nl_verification=(true,owned_nl_verification_log) /\length owned_nl_verification_log=1.
Proof. split; reflexivity. Qed.
Theorem owned_nl_verification_valid :log_valid(recursive_read_predicates no_solver owned_nl_table read_nl)read_nl owned_nl_verification_log.
Proof. constructor; [intros rho w Model; exact(owned_nl_declaration_supported 0 rho w)|constructor]. Qed.
Theorem owned_nl_verified_certificate :declaration_supported no_solver owned_nl_table read_nl read_nl_demand 0.
Proof.
 exact(proj2(@verify_supported_declaration_raw_certificate no_solver owned_nl_table read_nl read_nl_demand 0[]owned_nl_verification_log
 (proj1 owned_nl_verification_runs)owned_nl_verification_valid)).
Qed.
Definition wrong_id_table id :=ReadPredicateDeclaration(S id)1 owned_nl_body.
Example declaration_id_mismatch_rejected :verify_supported_declaration_raw no_solver wrong_id_table read_nl read_nl_demand 0[]=(false,[]).
Proof. reflexivity. Qed.
Definition unsupported_nl_body :=ReadNL 0[BValue(QBound 0)](ReadAtom ReadEmp[]).
Definition unsupported_nl_table id :=ReadPredicateDeclaration id 1 unsupported_nl_body.
Lemma unsupported_nl_compiled_model pred :mixed_meaning pred read_nl predicate_zero_valuation[]initialized_unknown_world
 (compile_seeded_source no_solver owned_predicate_context[Lit 1]unsupported_nl_body 0)(fun _=>False).
Proof.
 left; left; exists 1; exists(fun _=>False),(fun _=>False).
 split; [intros a F; contradiction|]. split; [intro a; tauto|]. split.
 - split; [split; [reflexivity|split; [discriminate|exists 7; reflexivity]]|intros a F; contradiction].
 - exists(fun _=>False),(fun _=>False); split; [intros a F; contradiction|]. split; [intro a; tauto|]. split.
   + split; [repeat split; constructor|intros a F; contradiction].
   + split; [constructor|intros a F; contradiction].
Qed.
Lemma unsupported_nl_compiled_not_supported pred :~mixed_supported pred read_nl read_nl_demand predicate_zero_valuation[]initialized_unknown_world
 (compile_seeded_source no_solver owned_predicate_context[Lit 1]unsupported_nl_body 0)(fun _=>False).
Proof.
 intros[Body|[F E]]; [|contradiction]. destruct Body as[Body|[F E]]; [|contradiction].
 destruct Body as[v[pa[pb[D[J[[[NL Support]Empty]Rest]]]]]].
 inversion Support; contradiction.
Qed.
Theorem unsupported_nl_declaration_not_certified :~declaration_supported no_solver unsupported_nl_table read_nl read_nl_demand 0.
Proof.
 intro Certified; pose proof(Certified predicate_zero_valuation initialized_unknown_world[1]eq_refl(fun _=>False)
 ltac:(intros a F; contradiction)(unsupported_nl_compiled_model(recursive_read_predicates no_solver unsupported_nl_table read_nl)))as Supported.
 apply(@unsupported_nl_compiled_not_supported(recursive_read_predicates no_solver unsupported_nl_table read_nl)); exact Supported.
Qed.
Definition unsupported_nl_verification :=verify_supported_declaration_raw no_solver unsupported_nl_table read_nl read_nl_demand 0[].
Definition unsupported_nl_verification_log :=Eval cbv -[declaration_support_goal] in snd unsupported_nl_verification.
Example unsupported_nl_verification_runs :unsupported_nl_verification=(true,unsupported_nl_verification_log).
Proof. reflexivity. Qed.
Theorem unsupported_nl_verification_invalid :~log_valid(recursive_read_predicates no_solver unsupported_nl_table read_nl)read_nl unsupported_nl_verification_log.
Proof.
 intro Valid; apply unsupported_nl_declaration_not_certified.
 exact(proj2(@verify_supported_declaration_raw_certificate no_solver unsupported_nl_table read_nl read_nl_demand 0[]unsupported_nl_verification_log
 unsupported_nl_verification_runs Valid)).
Qed.
From HybridQCP Require Import ReadSourceWorldExamples.
Theorem owned_nl_verified_fold rho w a p :subperm p(wperm w) ->
 mixed_meaning(recursive_read_predicates no_solver owned_nl_table read_nl)read_nl rho[]w
 (compile_seeded_source no_solver owned_predicate_context[Lit a]owned_nl_body 0)p ->
 recursive_read_predicates no_solver owned_nl_table read_nl 0[a](wmem w)p.
Proof.
 intros Sub Body; eapply(@certified_recursive_body_folds no_solver owned_nl_table read_nl read_nl_demand 0[a]rho w p).
 - apply read_nl_owned_local.
 - apply read_nl_demand_sound.
 - exact owned_nl_verified_certificate.
 - reflexivity.
 - exact Sub.
 - exact Body.
Qed.
