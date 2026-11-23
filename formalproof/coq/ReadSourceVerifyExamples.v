From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
 PredicateConsume PredicatePrecision StorageConsume QuantifiedAssertions QuantifiedSupport ProductionBinders MemoryFrame WriteCPS ReturnCall AssignmentCPS
 TemplateCall SourceCall ProgramExec HybridContracts HybridProgram DeclarationCPS ScopeExitCPS FiniteExecution StructuredProgram
 MixedAssertions MixedMatching MixedProgram MixedTree MixedTreeSoundness MixedVerify MixedVerifyExamples MixedProgramExamples HybridTemplateExamples HybridProgramExamples
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments BoundReadExpressions ReadArguments RefiningLoad RefiningArguments RefiningContextNL
 ReadSeedParameters SeededReadCaseExpansion SeededReadCompilation AutomaticSeededSource AutomaticSeededConsume AutomaticSeededEvidence SourceAssertionWellFormed ReadSourceVerify
 SourceExamples RefiningLoadExamples ScopedExamples ReadResourceSeeds.
Import ListNotations.
Definition read_verify_initial :=State(Snapshot true[][Storage(Cell(Lit 1)0(Some(Lit 7)))][][][])[] .
Definition read_verify_post :=ReadAtom(ReadPure(fun values=>values=[9]))[BRead(BValue(QFree(Lit 1)))0].
Definition read_verify_selection :state->nat->source_assertion_match :=fun _ _=>
 SourceAssertionMatch 0 0[Lit 9;Lit 9](PlanSep PlanAtom(PlanSep PlanAtom PlanAtom)).
Definition read_verify_example :=ReadSourceFunction(ReadAtom ReadEmp[])read_verify_post
 (MProgram(PAssign 0(DerefLvalue(CAtom(EValue(Lit 1))))(CAtom(EValue(Lit 9)))0))read_verify_selection.
Definition read_verify_attempt :=read_verify_function_raw no_pred parameter_nl(fun _ _=>false)no_solver
 empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater mixed_bit_specs 0 full_config
 read_verify_initial read_verify_example 0[].
Definition read_verify_log :=Eval cbv in snd read_verify_attempt.
Example read_verify_actual_success :read_verify_attempt=(true,read_verify_log).
Proof. reflexivity. Qed.
Example read_verify_actual_log_length :length read_verify_log=72.
Proof. reflexivity. Qed.
Definition verify_post_case :=Eval cbv in nth 0(match automatic_read_source_cases[]read_verify_post 0 with Some(cases,_)=>cases|None=>[]end)(ReadSourceCase(ReadLeaf ReadEmp[])[]).
Definition verify_post_path :=Eval cbv in snd(nth 0(expand_seeded_read_case no_solver(clear_ordinary_context read_verify_initial)verify_post_case 0)([],RefiningArgumentPath[]0 read_verify_initial[])).
Lemma verify_full_read_certificate loc snap :In(Storage(Cell(Lit 1)0(Some(Lit 9))))(h snap) ->
 vc_valid no_pred parameter_nl(HVC loc snap(mixed_goal no_pred parameter_nl(source_seed_open verify_post_case 0 0 verify_post_path[Lit 9;Lit 9]))).
Proof.
 intros Member rho w Model; destruct(@snapshot_resource_holds no_pred parameter_nl rho snap w(Storage(Cell(Lit 1)0(Some(Lit 9))))Model(or_introl Member))as[p[Sub Cell]].
 exists p; split; [exact Sub|]. apply open_seeded_path_meaning; split.
 - exists p,(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; tauto|split; [exact Cell|intros a F; contradiction]].
 - split; [repeat split; reflexivity|]. split; [reflexivity|repeat constructor; discriminate].
Qed.
Lemma verify_transfer_certificate loc snap :In(Storage(Cell(Lit 1)0(Some(Lit 9))))(h snap) ->
 vc_valid no_pred parameter_nl(HVC loc snap(mixed_goal no_pred parameter_nl
 (source_seed_transfer(clear_ordinary_context read_verify_initial)verify_post_case 0 0 verify_post_path[Lit 9;Lit 9]))).
Proof.
 intros Member rho w Model; destruct(@snapshot_resource_holds no_pred parameter_nl rho snap w(Storage(Cell(Lit 1)0(Some(Lit 9))))Model(or_introl Member))as[p[Sub Cell]].
 exists p; split; [exact Sub|]. apply source_seed_transfer_meaning; split; [|constructor].
 exists p,(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; tauto|split; [exact Cell|intros a F; contradiction]].
Qed.
Ltac verify_unreachable :=intros rho w Model; exfalso;
 destruct Model as[_[_[_[Ps _]]]]; cbn in Ps; repeat rewrite Forall_cons_iff in Ps; cbn in Ps; tauto.
Ltac verify_source_vc :=lazymatch goal with
 |- vc_valid _ _ (HVC ?loc ?snap _) =>first[
 exact(verify_full_read_certificate loc snap(or_introl eq_refl))|
 exact(verify_transfer_certificate loc snap(or_introl eq_refl))]end.
Ltac verify_owned_cell :=intros rho w Model;
 lazymatch type of Model with snapshot_models no_pred parameter_nl ?r ?snap ?world =>
 let hs:=eval cbv in(h snap)in lazymatch hs with ?cell::_ =>
 exact(@snapshot_resource_holds no_pred parameter_nl r snap world cell Model(or_introl(or_introl eq_refl)))end end.
Lemma read_verify_log_valid :log_valid no_pred parameter_nl read_verify_log.
Proof.
 repeat(constructor; [first[solve[verify_unreachable]|solve[ordinary_vc]|solve[verify_owned_cell]|solve[verify_source_vc]|solve[intros rho w Model; repeat constructor; discriminate]]|]); constructor.
Qed.
Lemma read_verify_initial_heap rho :heap_meaning no_pred rho(h(freeze read_verify_initial))(wmem initialized_unknown_world)(fun a=>a=1).
Proof.
 exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; tauto|].
 split; [split; [discriminate|split; [reflexivity|intro a; reflexivity]]|intros a F; contradiction].
Qed.
Lemma read_verify_initial_model rho :models no_pred parameter_nl rho read_verify_initial initialized_unknown_world.
Proof.
 split; [exists(fun a=>a=1); split; [intros a H; exact H|apply read_verify_initial_heap]|].
 split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Lemma read_verify_world_finite :finite_world initialized_unknown_world.
Proof.
 exists 2; intros a Bound; split.
 - cbn; unfold m_entry; destruct(Nat.eq_dec a 1); [exfalso; lia|reflexivity].
 - change(a<>1); lia.
Qed.
Local Opaque read_verify_function_raw read_verify_log.
Theorem read_verify_function_correct :read_source_function_correct no_pred parameter_nl hybrid_bit_impl zero_valuation initialized_unknown_world read_verify_example.
Proof.
 eapply(@read_verify_function_raw_sound no_pred parameter_nl mixed_bit_specs hybrid_bit_impl zero_valuation(fun _ _=>false)no_solver
 empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater 0 full_config read_verify_initial read_verify_example 0[]read_verify_log
 initialized_unknown_world(fun a=>a=1)(fun _=>False));
 [exact full_function_interfaces|exact I|apply read_verify_initial_model|split; [constructor|discriminate]|
 intros x F; cbn in F; contradiction|intros x F; cbn in F; contradiction|exact read_verify_world_finite|
 constructor|constructor; [exact I|constructor]|repeat constructor|apply read_verify_initial_heap|intros a H; exact H|
 exists[]; split; [constructor|split; [reflexivity|intros a F; contradiction]]|
 intros a F; contradiction|intros a F H; contradiction|exact read_verify_actual_success|exact read_verify_log_valid].
Qed.
Definition read_verify_after :=written_world initialized_unknown_world 1 0 9.
Lemma read_verify_concrete_run :mixed_tree_runs hybrid_bit_impl zero_valuation initialized_unknown_world(read_function_body read_verify_example)read_verify_after.
Proof.
 constructor; constructor; exists 1,9; split.
 - constructor; constructor; constructor.
 - split; [constructor; constructor|]. econstructor; [reflexivity|discriminate|reflexivity].
Qed.
Theorem read_verify_original_post_after_write :exists owned,subperm owned(wperm read_verify_after) /\
 read_source_meaning no_pred parameter_nl zero_valuation[]read_verify_after read_verify_post owned.
Proof. exact(proj2(proj2 read_verify_function_correct read_verify_after read_verify_concrete_run)). Qed.
Definition read_verify_bad_post :=ReadAtom(ReadPure(fun values=>values=[8]))[BRead(BValue(QFree(Lit 1)))0].
Definition read_verify_bad_function :=ReadSourceFunction(ReadAtom ReadEmp[])read_verify_bad_post(read_function_body read_verify_example)read_verify_selection.
Local Transparent read_verify_function_raw.
Definition read_verify_bad_attempt :=read_verify_function_raw no_pred parameter_nl(fun _ _=>false)no_solver
 empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater mixed_bit_specs 0 full_config
 read_verify_initial read_verify_bad_function 0[].
Definition read_verify_bad_log :=Eval cbv in snd read_verify_bad_attempt.
Example read_verify_bad_symbolically_continues :read_verify_bad_attempt=(true,read_verify_bad_log).
Proof. reflexivity. Qed.
Local Opaque read_verify_function_raw read_verify_bad_log.
Lemma read_verify_after_read :bound_evaluates zero_valuation[]read_verify_after(BRead(BValue(QFree(Lit 1)))0)9.
Proof. eapply BE_read with(p:=1); [constructor; reflexivity|reflexivity|discriminate|reflexivity]. Qed.
Theorem read_verify_bad_log_invalid :~log_valid no_pred parameter_nl read_verify_bad_log.
Proof.
 intro Valid.
 assert(read_source_function_correct no_pred parameter_nl hybrid_bit_impl zero_valuation initialized_unknown_world read_verify_bad_function)as Correct.
 { eapply(@read_verify_function_raw_sound no_pred parameter_nl mixed_bit_specs hybrid_bit_impl zero_valuation(fun _ _=>false)no_solver
 empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater 0 full_config read_verify_initial read_verify_bad_function 0[]read_verify_bad_log
 initialized_unknown_world(fun a=>a=1)(fun _=>False));
 [exact full_function_interfaces|exact I|apply read_verify_initial_model|split; [constructor|discriminate]|
 intros x F; cbn in F; contradiction|intros x F; cbn in F; contradiction|exact read_verify_world_finite|
 constructor|constructor; [exact I|constructor]|repeat constructor|apply read_verify_initial_heap|intros a H; exact H|
 exists[]; split; [constructor|split; [reflexivity|intros a F; contradiction]]|
 intros a F; contradiction|intros a F H; contradiction|exact read_verify_bad_symbolically_continues|exact Valid]. }
 destruct(proj2(proj2 Correct read_verify_after read_verify_concrete_run))as[owned[Sub[values[Eval[Values Empty]]]]].
 change(values=[8])in Values; subst values; inversion Eval as[|e v es vs Head Tail]; subst.
 pose proof read_verify_after_read as Nine.
 apply(@resolved_bound_evaluation(BRead(BValue(QFree(Lit 1)))0)[](CRead(CAtom(EValue(Lit 1)))0)zero_valuation read_verify_after 8 eq_refl)in Head.
 apply(@resolved_bound_evaluation(BRead(BValue(QFree(Lit 1)))0)[](CRead(CAtom(EValue(Lit 1)))0)zero_valuation read_verify_after 9 eq_refl)in Nine.
 assert(8=9)by(eapply cevaluates_deterministic; eassumption); discriminate.
Qed.
