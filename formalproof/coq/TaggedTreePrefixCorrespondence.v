From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS Expressions ConditionalEval
 TemplateCall ProgramExec DeclarationCPS ScopeExitCPS RecursiveLoopPrefixes TaggedSourceTree.
From HybridQCP Require Import CallPrefixSafety ProgramPrefixMachine ProgramPrefixCorrespondence TaggedTreePrefixSafety TaggedTreePrefixMachine.
Import ListNotations.
Set Implicit Arguments.
Fixpoint tree_stack_runs M rho before(todo:list tree_frame)after :Prop :=match todo with
 |[]=>before=after
 |TF_next p::rest=>exists middle,tagged_tree_runs(machine_returns M)rho before p middle /\tree_stack_runs M rho middle rest after
 |TF_leave address T saved::rest=>exists middle,concrete_leave before address T saved middle /\tree_stack_runs M rho middle rest after end.
Definition tree_configuration_finishes M rho(c:tree_configuration M)after :=match c with
 |TC_run p before todo=>exists middle,tagged_tree_runs(machine_returns M)rho before p middle /\tree_stack_runs M rho middle todo after
 |TC_program p c todo=>exists n reached value middle,
   call_prefix(program_operational_machine M rho p)n c reached /\call_outcome(program_operational_machine M rho p)reached=Some(value,middle) /\
   tree_stack_runs M rho middle todo after
 |TC_return before todo=>tree_stack_runs M rho before todo after
 |TC_done before=>before=after end.
Lemma tree_configuration_step_back M rho c next after :@tree_transition M rho c next ->
 @tree_configuration_finishes M rho next after ->@tree_configuration_finishes M rho c after.
Proof.
 intros Step Finish; destruct Step; cbn in Finish|-*.
 - destruct Finish as(n & reached & value & middle & Prefix & Returned & Rest).
   exists middle; split; [constructor|exact Rest].
   exact(proj2(@program_machine_returns_sound M rho p w value middle ltac:(exists n,reached; auto))).
 - destruct Finish as[middle[A[final[B Rest]]]]; exists final; split; [econstructor; eassumption|exact Rest].
 - destruct Finish as[middle[Run Rest]]; exists middle; split; [eapply TR_true; eassumption|exact Rest].
 - destruct Finish as[middle[Run Rest]]; exists middle; split; [eapply TR_false; eassumption|exact Rest].
 - destruct Finish as[middle[Run[final[Leave Rest]]]]; exists final; split; [econstructor; eassumption|exact Rest].
 - destruct Finish as[middle[Run[final[Tail Rest]]]]; exists final; split; [eapply TR_while_true; eassumption|exact Rest].
 - exists w; split; [constructor; assumption|exact Finish].
 - exists w; split; [constructor|exact Finish].
 - destruct Finish as(n & reached & value & middle & Prefix & Returned & Rest).
   exists(S n),reached,value,middle; split; [|auto].
   econstructor; [destruct H; reflexivity|exact H|exact Prefix].
 - exists 0,(PC_done w),0,w; split; [constructor|auto].
 - exact Finish.
 - eexists; split; [exact H|exact Finish].
 - exact Finish.
Qed.
Lemma tree_configuration_prefix_back M rho root n initial reached after :
 call_prefix(tree_operational_machine M rho root)n initial reached ->
 @tree_configuration_finishes M rho reached after ->@tree_configuration_finishes M rho initial after.
Proof.
 intro Prefix; induction Prefix; intro Finish; [exact Finish|].
 eapply tree_configuration_step_back; [exact H0|apply IHPrefix; exact Finish].
Qed.
Theorem tree_machine_returns_sound M rho p before value after :
 machine_returns(tree_operational_machine M rho p)0[]before value after ->
 value=0 /\tagged_tree_runs(machine_returns M)rho before p after.
Proof.
 intros(n & reached & Prefix & Returned).
 assert(value=0)as Zero by(destruct reached; inversion Returned; reflexivity).
 split; [exact Zero|].
 assert(@tree_configuration_finishes M rho( TC_run p before[])after)as Finish.
 { eapply tree_configuration_prefix_back; [exact Prefix|]. destruct reached; inversion Returned; reflexivity. }
 destruct Finish as[middle[Run Equal]]; cbn in Equal; subst middle; exact Run.
Qed.
Lemma tree_lifts_program_prefix M rho root p todo n initial reached :
 call_prefix(program_operational_machine M rho p)n initial reached ->
 call_prefix(tree_operational_machine M rho root)n(TC_program p initial todo)(TC_program p reached todo).
Proof.
 intro Prefix; induction Prefix; [constructor|].
 econstructor; [reflexivity|apply TT_program_step; exact H0|exact IHPrefix].
Qed.
Lemma tree_run_machine_prefix M rho root before p after :tagged_tree_runs(machine_returns M)rho before p after ->
 forall todo,exists n,call_prefix(tree_operational_machine M rho root)n(TC_run p before todo)(TC_return after todo).
Proof.
 intro Run; induction Run; intro todo.
 - destruct(program_machine_returns_complete H)as(n & reached & Prefix & Returned).
   destruct reached; try discriminate; inversion Returned; subst.
   exists(S(n+1)); econstructor; [reflexivity|apply TT_program|].
   eapply call_prefix_compose; [apply tree_lifts_program_prefix; exact Prefix|].
   econstructor; [reflexivity|apply TT_program_done|constructor].
 - destruct(IHRun1(TF_next b::todo))as[n First]; destruct(IHRun2 todo)as[m Second].
   exists(S(n+S m)); econstructor; [reflexivity|apply TT_sequence|].
   eapply call_prefix_compose; [exact First|]. econstructor; [reflexivity|apply TT_next|exact Second].
 - destruct(IHRun todo)as[n Branch]; exists(S n); econstructor; [reflexivity|eapply TT_true; eassumption|exact Branch].
 - destruct(IHRun todo)as[n Branch]; exists(S n); econstructor; [reflexivity|eapply TT_false; eassumption|exact Branch].
 - destruct(IHRun(TF_leave address T(wenv w)::todo))as[n Body].
   exists(S(n+1)); econstructor; [reflexivity|eapply TT_local; exact H|].
   eapply call_prefix_compose; [exact Body|]. econstructor; [reflexivity|eapply TT_leave; exact H0|constructor].
 - exists 1; econstructor; [reflexivity|apply TT_while_false; exact H|constructor].
 - destruct(IHRun1(TF_next(TWhile loc inv g body)::todo))as[n First]; destruct(IHRun2 todo)as[m Second].
   exists(S(n+S m)); econstructor; [reflexivity|eapply TT_while_true; eassumption|].
   eapply call_prefix_compose; [exact First|]. econstructor; [reflexivity|apply TT_next|exact Second].
 - exists 1; econstructor; [reflexivity|apply TT_rewrite|constructor].
Qed.
Theorem tree_machine_returns_complete M rho p before after :tagged_tree_runs(machine_returns M)rho before p after ->
 machine_returns(tree_operational_machine M rho p)0[]before 0 after.
Proof.
 intro Run; destruct(@tree_run_machine_prefix M rho p before p after Run[])as[n Prefix].
 exists(n+1),(TC_done after); split; [|reflexivity].
 eapply call_prefix_compose; [exact Prefix|]. econstructor; [reflexivity|apply TT_done|constructor].
Qed.
Theorem tree_machine_returns_iff M rho p before value after :
 machine_returns(tree_operational_machine M rho p)0[]before value after <->
 value=0 /\tagged_tree_runs(machine_returns M)rho before p after.
Proof.
 split; [apply tree_machine_returns_sound|]. intros[-> Run]; apply tree_machine_returns_complete,Run.
Qed.
