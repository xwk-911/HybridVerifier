From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS PredicateConsume PredicatePrecision
 ResourceProduction QuantifiedAssertions BoundReadExpressions ReadArguments MixedAssertions MixedMatching MixedReadExpansion
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningPathConsume CheckedArgumentExposure
 RefiningFixedFrameConsume TaggedHeapPartition TaggedHeapRefinement
 SourceExamples RefiningPredicateExamples RefiningExplicitExamples ExposedFootprintExamples ExposedSeededExamples
 ReadCaseArguments RecursiveArgumentPreparationExamples.
Import ListNotations.
Definition opaque_fresh_path :=RefiningArgumentPath[Sym 0]1
 (add_resources opaque_only_state[Storage(Cell(Lit 2)1(Some(Sym 0)))])[].
Example opaque_fresh_path_member :In opaque_fresh_path
 (expand_refining_arguments no_solver opaque_only_state[](read_case_arguments opaque_outside_case)0).
Proof. cbn; auto. Qed.
Definition opaque_fresh_runtime :=with_eta(refined_context opaque_fresh_path)[NLAtom 0[Sym 0]].
Definition opaque_fixed_attempt :=consume_tagged_refining_frame opaque_pred nine_nl(fun _ _=>false)no_solver 80
 opaque_only_state[(false,Predicate 0[])][](read_case_arguments opaque_outside_case)0 opaque_fresh_path opaque_fresh_runtime
 (PlanSep PlanAtom PlanAtom)[](fun out tags ll=>(Nat.eqb(length(h(freeze out)))1 && Nat.eqb(length(partition_side false tags))1,ll)).
Example opaque_fixed_attempt_runs :fst opaque_fixed_attempt=true.
Proof. reflexivity. Qed.
Definition opaque_fixed_log :=Eval cbv in snd opaque_fixed_attempt.
Lemma opaque_fresh_runtime_nl rho w :models opaque_pred nine_nl rho opaque_fresh_runtime w ->nine_nl 0[rho 0]w.
Proof. intros[_[_[_[_ NL]]]]; inversion NL; assumption. Qed.
Theorem opaque_fixed_log_valid :log_valid opaque_pred nine_nl opaque_fixed_log.
Proof.
 constructor.
 - intros rho w Model; constructor.
 - constructor.
   + intros rho w[[owned[Sub[pr[pt[D[J[Cell Rest]]]]]]]Other].
     exists pr; split; [intros a Own; apply Sub,J; left; exact Own|exact Cell].
   + constructor.
     * intros rho w Model; pose proof(opaque_fresh_runtime_nl rho w Model)as NL.
       destruct(proj1 Model)as[owned[Sub[pr[pt[D[J[Cell Rest]]]]]]].
       exists pr; split; [intros x Own; apply Sub,J; left; exact Own|]; split; [exact NL|].
       exists pr,(fun _=>False); split; [intros x H F; contradiction|]; split; [intro x; tauto|].
       split; [exact Cell|]; split; [constructor|intros x F; contradiction].
     * constructor.
       -- intros rho w Model; pose proof(opaque_fresh_runtime_nl rho w Model)as NL.
          destruct(proj1 Model)as[owned[Sub[pr[pt[D[J[Cell Rest]]]]]]].
          exists pr; split; [intros x Own; apply Sub,J; left; exact Own|]; split; [exact NL|].
          exists pr,(fun _=>False); split; [intros x H F; contradiction|]; split; [intro x; tauto|].
          split; [exact Cell|]; split; [constructor|intros x F; contradiction].
       -- constructor.
          ++ intros rho w Model; destruct(proj1 Model)as[owned[Sub Heap]].
             exists owned; split; [exact Sub|]. apply (proj2 (@open_refining_context_meaning opaque_pred nine_nl rho [] w 0 opaque_fresh_path owned)); split; [apply opaque_fresh_runtime_nl,Model|]. split; [exact Heap|constructor].
          ++ constructor; [intros rho w Model; apply opaque_outside_argument_goal|constructor].
Qed.
Definition nine_valuation :valuation :=fun _=>9.
Lemma opaque_fresh_runtime_model :models opaque_pred nine_nl nine_valuation opaque_fresh_runtime explicit_world.
Proof.
 split.
 - exists(fun a=>a=2 \/a=1); split; [intros a[H|H]; [right|left]; exact H|].
   exists(fun a=>a=2),(fun a=>a=1); split; [intros a A B; congruence|]; split; [intro a; reflexivity|].
   split; [split; [discriminate|]; split; [reflexivity|intro a; reflexivity]|apply opaque_only_heap].
 - split; [constructor|]; split; [constructor|]; split; [constructor|]; constructor; [reflexivity|constructor].
Qed.
Theorem opaque_fixed_restores_original_private :exists pc out tags,
 symbolic_models opaque_pred nine_valuation(freeze out)(transfer explicit_world pc) /\
 wperm(transfer explicit_world pc)1 /\
 heap_meaning opaque_pred nine_valuation(partition_side false tags)(wmem explicit_world)(fun a=>a=1) /\
 map snd tags=h(freeze out).
Proof.
 destruct(@consume_tagged_refining_frame_sound opaque_pred nine_nl nine_valuation(fun _ _=>false)no_solver 80
 opaque_only_state[(false,Predicate 0[])][](read_case_arguments opaque_outside_case)0 0 opaque_fresh_path opaque_fresh_runtime explicit_world
 (fun _=>False)(fun a=>a=1)(fun a=>a=1)(PlanSep PlanAtom PlanAtom)[]
 (fun out tags ll=>(Nat.eqb(length(h(freeze out)))1 && Nat.eqb(length(partition_side false tags))1,ll))opaque_fixed_log
 no_solver_sound ltac:(intros id args F; discriminate)opaque_fresh_runtime_model
 ltac:(split; [constructor|discriminate])(opaque_only_model nine_valuation)opaque_fresh_path_member eq_refl
 ltac:(intros x F; contradiction)(opaque_only_heap nine_valuation)ltac:(intros x F; contradiction)
 ltac:(intro x; cbn; tauto)ltac:(intros x H; left; exact H)ltac:(intros out tags ll v H; exact H)eq_refl opaque_fixed_log_valid)
 as(pc & out & tags & ll & lf & Eval & NL & Sub & Apart & Retained & Shape & L & P & After & Wf & Run & VL & VF).
 exists pc,out,tags; split; [exact After|]; split; [apply Retained; reflexivity|]; split; assumption.
Qed.
