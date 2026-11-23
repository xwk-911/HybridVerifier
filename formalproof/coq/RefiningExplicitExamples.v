From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions MixedMatching
 ReadArguments ArgumentCoverage AliasLoad SourceArgumentCompilation GroundChecker RefiningLoad RefiningArguments RefiningHeapOrigin
 RefiningContextNL RefiningPathConsume RefiningWitnesses RefiningExplicitResources RefiningExplicitConsume
 RefiningArgumentExamples RefiningContextExamples RefiningLoadExamples SourceExamples.
Import ListNotations.
Definition private_two := Storage(Cell(Lit 2)1(Some(Lit 9))).
Definition explicit_one := [Storage(Cell(Lit 1)0 None)].
Definition explicit_private_context := State(Snapshot false[][private_two][][][])[] .
Definition explicit_world := World
 (fun a=>if Nat.eq_dec a 1 then Some(0,Some 7)else if Nat.eq_dec a 2 then Some(1,Some 9)else None)
 (fun a=>a=1 \/a=2)(fun _=>None).
Definition explicit_raw_path := RefiningArgumentPath[Sym 0;Sym 0]1
 (with_heaps explicit_private_context[Storage(Cell(Lit 1)0(Some(Sym 0)));private_two][])[alias_guard(Lit 1)(Lit 1)].
Definition explicit_literal_path := witness_path 0[Lit 7]explicit_raw_path.
Definition explicit_runtime := State(Snapshot true[NLAtom 0[Lit 7;Lit 7]]
 [Storage(Cell(Lit 1)0(Some(Lit 7)));private_two][][][])[] .
Example explicit_selected_path :
 nth_error(expand_refining_arguments ground_checker(add_resources explicit_private_context explicit_one)[Lit 1]shared_bound_arguments 0)2=Some explicit_raw_path.
Proof. reflexivity. Qed.
Example explicit_sharing_partition :
 refinement_delta(h(freeze(add_resources explicit_private_context explicit_one)))(h(freeze(refined_context explicit_literal_path)))=[] /\
 refinement_delta(h(freeze explicit_private_context))(h(freeze(refined_context explicit_literal_path)))=[Storage(Cell(Lit 1)0(Some(Lit 7)))] /\
 refinement_base(h(freeze explicit_private_context))(h(freeze(refined_context explicit_literal_path)))=[private_two].
Proof. split; [reflexivity|split; reflexivity]. Qed.
Definition explicit_consume_run := consume_refining_resources no_pred same_pair_nl(fun _ _=>false)ground_checker 0
 explicit_private_context explicit_one[Lit 1]shared_bound_arguments 0 0 2[Lit 7]explicit_runtime(PlanSep PlanAtom PlanAtom)[]
 (fun _ log=>(true,log)).
Definition explicit_consume_log := Eval cbv in snd explicit_consume_run.
Example explicit_consume_success : explicit_consume_run=(true,explicit_consume_log).
Proof. reflexivity. Qed.
Lemma explicit_read_certificate : vc_valid no_pred same_pair_nl
 (refining_path_vc no_pred same_pair_nl 0 explicit_runtime 0 explicit_literal_path).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub Heap]].
 exists owned; split; [exact Sub|]. apply open_refining_context_meaning; split; [reflexivity|].
 split; [exact Heap|constructor; [cbn; discriminate|constructor]].
Qed.
Lemma explicit_transfer_certificate : vc_valid no_pred same_pair_nl
 (HVC 0(freeze explicit_runtime)(mixed_goal no_pred same_pair_nl(open_refining_transfer explicit_private_context 0 explicit_literal_path))).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub Heap]].
 destruct Heap as[pe[po[D[J[Cell Tail]]]]].
 exists pe; split; [intros a H; apply Sub,J; left; exact H|].
 apply open_refining_transfer_meaning; split; [reflexivity|]. split.
 - exists pe,(fun _=>False); split; [intros a H F; contradiction|].
   split; [intro a; tauto|split; [exact Cell|intros a F; contradiction]].
 - constructor; [cbn; discriminate|constructor].
Qed.
Lemma explicit_consume_log_valid : log_valid no_pred same_pair_nl explicit_consume_log.
Proof.
 constructor; [intros rho w Model; constructor; [discriminate|constructor]|].
 constructor; [exact explicit_transfer_certificate|].
 constructor; [exact explicit_transfer_certificate|].
 constructor; [exact explicit_read_certificate|constructor].
Qed.
Lemma explicit_private_heap rho :
 heap_meaning no_pred rho[private_two](wmem explicit_world)(fun a=>a=2).
Proof.
 exists(fun a=>a=2),(fun _=>False); split; [intros a H F; contradiction|].
 split; [intro a; tauto|]. split.
 - split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
 - intros a F; contradiction.
Qed.
Lemma explicit_private_model rho : models no_pred same_pair_nl rho explicit_private_context explicit_world.
Proof.
 split; [exists(fun a=>a=2); split; [intros a H; right; exact H|apply explicit_private_heap]|].
 split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Lemma explicit_runtime_model rho : models no_pred same_pair_nl rho explicit_runtime explicit_world.
Proof.
 split.
 - exists(fun a=>a=1 \/a=2); split; [intros a H; exact H|].
   exists(fun a=>a=1),(fun a=>a=2); split; [intros a A B; congruence|].
   split; [intro a; reflexivity|]. split.
   + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
   + apply explicit_private_heap.
 - split; [constructor|]. split; [constructor|]. split; [constructor|].
   constructor; [reflexivity|constructor].
Qed.
Example explicit_consume_retains_only_private_cell :
 consume_refining_resources no_pred same_pair_nl(fun _ _=>false)ground_checker 0
 explicit_private_context explicit_one[Lit 1]shared_bound_arguments 0 0 2[Lit 7]explicit_runtime(PlanSep PlanAtom PlanAtom)[]
 (fun out log=>(match h(freeze out)with [Storage(Cell(Lit 2)1(Some(Lit 9)))]=>true|_=>false end,log))
 =(true,explicit_consume_log).
Proof. reflexivity. Qed.
Local Opaque consume_refining_resources explicit_consume_log.
Theorem explicit_consumption_transfers_one_preserves_two : exists pc out,
 symbolic_models no_pred zero_valuation(freeze out)(transfer explicit_world pc) /\
 ~wperm(transfer explicit_world pc)1 /\wperm(transfer explicit_world pc)2.
Proof.
 destruct(@consume_refining_resources_sound no_pred same_pair_nl zero_valuation(fun _ _=>false)ground_checker 0
 explicit_private_context explicit_one[Lit 1]shared_bound_arguments 0 0 2[Lit 7]explicit_runtime explicit_world
 (PlanSep PlanAtom PlanAtom)[](fun _ log=>(true,log))explicit_consume_log
 ground_checker_sound ltac:(intros id args F; discriminate)(explicit_runtime_model _)
 ltac:(split; [constructor|discriminate])(explicit_private_model _)
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)
 ltac:(constructor; [exact I|constructor])ltac:(intros x F; cbn in F; contradiction)
 ltac:(intros x F; cbn in F; contradiction)shared_bound_arguments_scoped
 ltac:(intros s log vc Member; exact Member)explicit_consume_success explicit_consume_log_valid)
 as[owned[pc[retained[pe[out[ll[lf[Closed[Frame[Source[Sub[Explicit[Sube[Old[Retained[After Rest]]]]]]]]]]]]]]]].
 exists pc,out; split; [exact After|]. split.
 - intros[Own NotTaken]; apply NotTaken,Sube.
   destruct Explicit as[pr[pt[D[J[[NZ[Memory Foot]]Tail]]]]]; apply J; left; apply Foot; reflexivity.
 - apply Retained; destruct Old as[pr[pt[D[J[[NZ[Memory Foot]]Tail]]]]]; apply J; left; apply Foot; reflexivity.
Qed.
