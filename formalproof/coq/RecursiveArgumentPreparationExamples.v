From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS PredicateConsume
 QuantifiedAssertions BoundReadExpressions ReadArguments ArgumentCoverage ReadSourceAssertions ReadPredicateDeclarations
 RecursiveReadPredicates RefiningLoad RefiningArguments ArgumentReadFootprint ReadAddressExposure CheckedArgumentExposure
 RecursiveArgumentPreparation SourceExamples RefiningLoadExamples RefiningExplicitExamples RefiningPredicateExamples
 ExposedFootprintExamples SupportedDeclarationExamples CheckedExposureExamples AutomaticPredicateExposureExamples ReadCaseArguments ExposedSeededExamples SourceExposureExamples ControlReadFootprint ExpressionReadFootprint GuardedResourceViews.
Import ListNotations.
Definition nested_argument_read :=BRead(BValue(QBound 0))0.
Definition nested_argument_preparation :=prepare_recursive_arguments 2 no_solver no_solver nested_exposure_table nine_nl
 unfolding_cached_state[Sym 0][nested_argument_read;nested_argument_read]17 75[]
 (fun _ out paths ll=>(Nat.eqb(length(hopt(freeze out)))1,ll)).
Example nested_argument_preparation_runs :fst nested_argument_preparation=true.
Proof. reflexivity. Qed.
Theorem nested_argument_preparation_log_valid :log_valid(recursive_read_predicates no_solver nested_exposure_table nine_nl)nine_nl
 (snd nested_argument_preparation).
Proof.
 unfold log_valid,nested_argument_preparation.
 cbv -[vc_valid argument_exposure_goal recursive_read_predicates].
 repeat apply Forall_cons; try apply Forall_nil.
 all: intros rho w Model; apply storage_arguments_exposure.
 all: try solve[repeat constructor].
 all: repeat constructor; intros resolved E; inversion E; cbn; exact I.
Qed.
Lemma opaque_private_heap_excludes_two rho w owned :heap_meaning opaque_pred rho(h(freeze opaque_only_state))(wmem w)owned ->~owned 2.
Proof.
 intros[pc[pe[D[J[Pred Empty]]]]]Own; apply J in Own as[Own|Own].
 - destruct Pred as[[_[_ Foot]]|[_[_ Foot]]]; apply Foot in Own; discriminate Own.
 - exact(Empty 2 Own).
Qed.
Theorem opaque_outside_argument_goal rho w :argument_exposure_goal opaque_pred opaque_only_state[](read_case_arguments opaque_outside_case)rho w.
Proof.
 split; [repeat constructor; intros resolved E; inversion E; cbn; exact I|].
 intros owned values reads Heap Trace; apply opaque_outside_trace_addresses in Trace; subst reads.
 intros a[Eq|[]]Own; subst a; exfalso; exact(@opaque_private_heap_excludes_two rho w owned Heap Own).
Qed.
Definition opaque_outside_argument_check :=check_argument_exposure opaque_pred opaque_only_state[](read_case_arguments opaque_outside_case)76[]
 (fun _ ll=>(true,ll)).
Example opaque_outside_argument_check_runs :fst opaque_outside_argument_check=true.
Proof. reflexivity. Qed.
Theorem opaque_outside_argument_check_valid :log_valid opaque_pred nine_nl(snd opaque_outside_argument_check).
Proof. constructor; [intros rho w Model; apply opaque_outside_argument_goal|constructor]. Qed.
Definition opaque_hidden_argument :=BRead(BValue(QFree(Lit 1)))0.
Lemma opaque_hidden_argument_trace rho :argument_reads rho[]explicit_world[opaque_hidden_argument][7][1].
Proof.
 change(argument_reads rho[]explicit_world[opaque_hidden_argument][7]([1]++[])); constructor; [|constructor].
 eexists; split; [reflexivity|].
 change(control_reads rho explicit_world(CRead(CAtom(EValue(Lit 1)))0)7([]++[1])).
 eapply CR_read; [constructor; constructor|left; reflexivity|discriminate|reflexivity].
Qed.
Definition opaque_hidden_argument_check :=check_argument_exposure opaque_pred opaque_only_state[][opaque_hidden_argument]77[]
 (fun _ ll=>(true,ll)).
Theorem opaque_hidden_argument_check_invalid :~log_valid opaque_pred nine_nl(snd opaque_hidden_argument_check).
Proof.
 intro Valid; inversion Valid as[|vc rest First Tail]; subst.
 specialize(First(fun _=>0)explicit_world(opaque_only_model(fun _=>0))).
 destruct First as[Locals Coverage].
 apply(@hidden_predicate_read_not_exposed(fun _=>0)).
 exact(Coverage(fun x=>x=1)[7][1](opaque_only_heap(fun _=>0))(opaque_hidden_argument_trace(fun _=>0))).
Qed.
Definition dependent_read_world :=World
 (fun a=>if Nat.eqb a 1 then Some(0,Some 2)else if Nat.eqb a 2 then Some(0,Some 9)else None)
 (fun a=>a=1 \/a=2)(fun _=>None).
Definition dependent_read_state :=State(Snapshot true[][Storage(Cell(Lit 1)0(Some(Lit 2)))][][][])[] .
Definition dependent_read_argument :=BRead(BRead(BValue(QFree(Lit 1)))0)0.
Lemma dependent_read_heap rho :heap_meaning no_pred rho(h(freeze dependent_read_state))(wmem dependent_read_world)(fun a=>a=1).
Proof.
 exists(fun a=>a=1),(fun _=>False); split; [intros a Own F; contradiction|].
 split; [intro a; tauto|]. split; [split; [discriminate|]; split; [reflexivity|intro a; reflexivity]|intros a F; contradiction].
Qed.
Lemma dependent_read_model rho :models no_pred nine_nl rho dependent_read_state dependent_read_world.
Proof.
 split; [exists(fun a=>a=1); split; [intros a Own; left; exact Own|apply dependent_read_heap]|].
 split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Lemma dependent_read_trace rho :argument_reads rho[]dependent_read_world[dependent_read_argument][9][1;2].
Proof.
 change(argument_reads rho[]dependent_read_world[dependent_read_argument][9]([1;2]++[])); constructor; [|constructor].
 eexists; split; [reflexivity|].
 change(control_reads rho dependent_read_world(CRead(CRead(CAtom(EValue(Lit 1)))0)0)9([1]++[2])).
 eapply CR_read; [|right; reflexivity|discriminate|reflexivity].
 change(control_reads rho dependent_read_world(CRead(CAtom(EValue(Lit 1)))0)2([]++[1])).
 eapply CR_read; [constructor; constructor|left; reflexivity|discriminate|reflexivity].
Qed.
Definition dependent_argument_log :=snd(check_argument_exposure no_pred dependent_read_state[][dependent_read_argument]78[](fun _ ll=>(true,ll))).
Lemma dependent_argument_log_valid :log_valid no_pred nine_nl dependent_argument_log.
Proof.
 constructor; [|constructor]; intros rho w Model; apply storage_arguments_exposure.
 - repeat constructor.
 - repeat constructor; intros resolved E; inversion E; cbn; exact I.
Qed.
Theorem dependent_read_checked_exact (rho:valuation) :exists out rho' path,
 In path(expand_refining_arguments no_solver out[][dependent_read_argument]0) /\refined_arguments_hold rho' path /\
 models no_pred nine_nl rho'(refined_context path)dependent_read_world /\terms_denote rho'(refined_arguments path)=[9] /\
 heap_meaning no_pred rho'(h(freeze(refined_context path)))(wmem dependent_read_world)(fun a=>a=1 \/a=2) /\
 trace_addresses_visible rho'(h(freeze(refined_context path)))[1;2].
Proof.
 destruct(@checked_arguments_exact no_pred nine_nl rho no_solver dependent_read_state dependent_read_world[][dependent_read_argument]0
 (fun a=>a=1)[9][1;2]78[](fun _ ll=>(true,ll))dependent_argument_log no_solver_sound(dependent_read_model rho)
 ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)(dependent_read_heap rho)
 ltac:(intros a Own; left; exact Own)(dependent_read_trace rho)ltac:(intros s ll v Member; exact Member)eq_refl dependent_argument_log_valid)
 as[out[ll[rho'[path[Freeze[Step[Input[Agree[Member[Tests[Model[Values[Heap Seen]]]]]]]]]]]]].
 exists out,rho',path; split; [exact Member|]. split; [exact Tests|]. split; [exact Model|]. split; [exact Values|]. split; [|exact Seen].
 eapply heap_footprint_equivalent; [|exact Heap]. intro a; unfold trace_footprint; cbn; intuition congruence.
Qed.
