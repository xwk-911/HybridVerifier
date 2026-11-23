From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
 QuantifiedAssertions BoundReadExpressions ReadArguments ReadSourceAssertions ReadSourceInstantiation ReadInstantiationProperties
 MixedAssertions MixedMatching GroundChecker RefiningLoad RefiningArguments ReadSourceCases SeededReadCaseExpansion SeededReadCompilation
 AutomaticSeededConsume InstantiatedSourceConsume RecursiveReadPredicates SourceExamples RefiningLoadExamples.
Import ListNotations.
Definition binder_read_template :=ReadExists(ReadSep
 (ReadAtom(ReadPure(fun vs=>vs=[7]))[BValue(QBound 0)])
 (ReadNL 0[BValue(QBound 1)](ReadAtom(ReadData 0)[BValue(QBound 1);BRead(BValue(QBound 1))0]))).
Definition binder_read_instance :=ReadExists(ReadSep
 (ReadAtom(ReadPure(fun vs=>vs=[7]))[BValue(QBound 0)])
 (ReadNL 0[BValue(QFree(Sym 0))](ReadAtom(ReadData 0)[BValue(QFree(Sym 0));BRead(BValue(QFree(Sym 0)))0]))).
Example symbolic_argument_not_captured :instantiate_read_source[Sym 0]binder_read_template=Some binder_read_instance.
Proof. reflexivity. Qed.
Example missing_formal_argument_rejected :instantiate_read_source[]binder_read_template=None.
Proof. reflexivity. Qed.
Theorem binder_read_instance_equivalent pred nl rho w p :
 read_source_meaning pred nl rho[]w binder_read_instance p <->
 read_source_meaning pred nl rho[rho 0]w binder_read_template p.
Proof. apply(@instantiate_read_formula_meaning binder_read_template 0[Sym 0]binder_read_instance pred nl rho[]w p eq_refl symbolic_argument_not_captured). Qed.
Definition parameter_cell_template :=ReadAtom(ReadData 0)[BValue(QBound 0);BValue(QFree(Lit 7))].
Definition parameter_cell_input :=State(Snapshot true[][Storage(Cell(Sym 0)0(Some(Lit 7)))][][][])[] .
Definition parameter_cell_case :=ReadSourceCase(ReadLeaf(ReadData 0)[BValue(QFree(Sym 0));BValue(QFree(Lit 7))])[] .
Definition parameter_cell_path :=Eval cbv in snd(nth 0(expand_seeded_read_case ground_checker owned_predicate_context parameter_cell_case 1)
 ([],RefiningArgumentPath[]0 owned_predicate_context[])).
Definition parameter_cell_plan :=PlanSep PlanAtom(PlanSep PlanAtom PlanAtom).
Definition parameter_cell_consume :=consume_instantiated_source no_pred read_nl conservative_policy ground_checker 0
 owned_predicate_context[Sym 0]parameter_cell_template 1 0 0[Sym 0;Lit 7]parameter_cell_input parameter_cell_plan[](fun _ log=>(true,log)).
Definition parameter_cell_log :=Eval cbv in snd parameter_cell_consume.
Example parameter_cell_run :parameter_cell_consume=(true,parameter_cell_log).
Proof. reflexivity. Qed.
Example parameter_cell_log_count :length parameter_cell_log=6.
Proof. reflexivity. Qed.

Lemma parameter_cell_full_certificate :vc_valid no_pred read_nl
 (source_seed_vc no_pred read_nl 0 parameter_cell_input parameter_cell_case 1 1 parameter_cell_path[Sym 0;Lit 7]).
Proof.
 intros rho w Model; destruct(proj1 Model)as[p[Sub Heap]]; exists p; split; [exact Sub|].
 apply open_seeded_path_meaning; split; [exact Heap|].
 split; [split; [exact I|reflexivity]|]. split; [reflexivity|constructor].
Qed.
Lemma parameter_cell_transfer_certificate :vc_valid no_pred read_nl(HVC 0(freeze parameter_cell_input)
 (mixed_goal no_pred read_nl(source_seed_transfer owned_predicate_context parameter_cell_case 1 1 parameter_cell_path[Sym 0;Lit 7]))).
Proof.
 intros rho w Model; destruct(proj1 Model)as[p[Sub Heap]]; exists p; split; [exact Sub|].
 apply source_seed_transfer_meaning; split; [exact Heap|constructor].
Qed.
Theorem parameter_cell_log_valid :log_valid no_pred read_nl parameter_cell_log.
Proof.
 constructor; [intros rho w Model; constructor|].
 constructor.
 - intros rho w Model; exact(@snapshot_resource_holds no_pred read_nl rho _ w(Storage(Cell(Sym 0)0(Some(Lit 7))))Model
   ltac:(left; left; reflexivity)).
 - constructor; [intros rho w Model; exact I|].
   constructor; [exact parameter_cell_transfer_certificate|].
   constructor; [exact parameter_cell_transfer_certificate|].
   constructor; [exact parameter_cell_full_certificate|constructor].
Qed.
Definition parameter_cell_valuation :valuation :=fun _=>1.
Lemma parameter_cell_input_model :models no_pred read_nl parameter_cell_valuation parameter_cell_input initialized_unknown_world.
Proof.
 split.
 - exists(fun a=>a=1); split; [intros a H; exact H|]. exists(fun a=>a=1),(fun _=>False).
   split; [intros a H F; contradiction|]. split; [intro a; tauto|]. split.
   + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
   + intros a F; contradiction.
 - split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Local Opaque consume_instantiated_source parameter_cell_log.
Theorem parameter_cell_original_template :exists logical_owned pc out ll lf,
 read_source_meaning no_pred read_nl parameter_cell_valuation[1]initialized_unknown_world parameter_cell_template logical_owned /\
 subperm logical_owned(wperm initialized_unknown_world) /\subperm pc(wperm initialized_unknown_world) /\
 symbolic_models no_pred parameter_cell_valuation(freeze out)(transfer initialized_unknown_world pc) /\heap_wf(freeze out) /\
 (fun _ log=>(true,log))out ll=(true,lf) /\log_valid no_pred read_nl ll /\log_valid no_pred read_nl lf.
Proof.
 eapply(@consume_instantiated_source_reflects no_pred read_nl parameter_cell_valuation conservative_policy ground_checker 0
 owned_predicate_context[Sym 0]parameter_cell_template 1 0 0[Sym 0;Lit 7]parameter_cell_input initialized_unknown_world
 parameter_cell_plan[](fun _ log=>(true,log))parameter_cell_log).
 - apply ground_checker_sound.
 - apply conservative_policy_sound.
 - exact parameter_cell_input_model.
 - split; [constructor|reflexivity].
 - apply owned_predicate_context_model.
 - intros x F; contradiction.
 - intros x[<-|F]; [lia|contradiction].
 - intros x F; contradiction.
 - intros s log vc Member; exact Member.
 - exact parameter_cell_run.
 - exact parameter_cell_log_valid.
Qed.
Lemma binder_read_template_model :read_source_meaning no_pred read_nl parameter_cell_valuation[1]initialized_unknown_world binder_read_template(fun a=>a=1).
Proof.
 exists 7; exists(fun _=>False),(fun a=>a=1).
 split; [intros a F; contradiction|]. split; [intro a; tauto|]. split.
 - exists[7]; split; [repeat constructor|]. split; [reflexivity|intros a F; contradiction].
 - exists[1]; split; [repeat constructor|]. split.
   + split; [reflexivity|]. split; [discriminate|exists 7; reflexivity].
   + exists[1;7]; split.
     * constructor; [constructor; reflexivity|]. constructor; [|constructor].
       eapply BE_read; [constructor; reflexivity|reflexivity|discriminate|reflexivity].
     * split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
Qed.
Theorem binder_read_instance_model :read_source_meaning no_pred read_nl parameter_cell_valuation[]initialized_unknown_world binder_read_instance(fun a=>a=1).
Proof. apply binder_read_instance_equivalent; exact binder_read_template_model. Qed.
