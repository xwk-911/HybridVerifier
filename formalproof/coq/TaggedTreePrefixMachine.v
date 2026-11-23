From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS Expressions ConditionalEval
 TemplateCall ProgramExec DeclarationCPS ScopeExitCPS RecursiveLoopPrefixes TaggedSourceTree.
From HybridQCP Require Import CallPrefixSafety PartitionedSourcePrefixProgram ProgramPrefixMachine ProgramPrefixCorrespondence TaggedTreePrefixSafety.
Import ListNotations.
Set Implicit Arguments.
Inductive tree_frame := TF_next(p:tagged_statement)|TF_leave(address T:nat)(saved:cenv).
Inductive tree_configuration(M:call_machine) :=
 | TC_run(p:tagged_statement)(w:world)(todo:list tree_frame)
 | TC_program(p:program)(c:program_configuration M)(todo:list tree_frame)
 | TC_return(w:world)(todo:list tree_frame)
 | TC_done(w:world).
Arguments TC_run {M}.
Arguments TC_program {M}.
Arguments TC_return {M}.
Arguments TC_done {M}.
Inductive tree_transition(M:call_machine)(rho:valuation) :tree_configuration M->tree_configuration M->Prop :=
 | TT_program p w todo :@tree_transition M rho(TC_run(TProgram p)w todo)(TC_program p(PC_run p w[])todo)
 | TT_sequence a b w todo :@tree_transition M rho(TC_run(TSequence a b)w todo)(TC_run a w(TF_next b::todo))
 | TT_true guard a b w todo value :cevaluates rho w guard value ->value<>0 ->
   @tree_transition M rho(TC_run(TConditional guard a b)w todo)(TC_run a w todo)
 | TT_false guard a b w todo :cevaluates rho w guard 0 ->
   @tree_transition M rho(TC_run(TConditional guard a b)w todo)(TC_run b w todo)
 | TT_local loc x T body w entered address todo :concrete_declare w x T address entered ->
   @tree_transition M rho(TC_run(TLocal loc x T body)w todo)(TC_run body entered(TF_leave address T(wenv w)::todo))
 | TT_while_true loc inv guard body w todo value :cevaluates rho w guard value ->value<>0 ->
   @tree_transition M rho(TC_run(TWhile loc inv guard body)w todo)(TC_run body w(TF_next(TWhile loc inv guard body)::todo))
 | TT_while_false loc inv guard body w todo :cevaluates rho w guard 0 ->
   @tree_transition M rho(TC_run(TWhile loc inv guard body)w todo)(TC_return w todo)
 | TT_rewrite loc lhs rhs select upd w todo :@tree_transition M rho(TC_run(TRewrite loc lhs rhs select upd)w todo)(TC_return w todo)
 | TT_program_step p c next todo :@program_transition M rho c next ->
   @tree_transition M rho(TC_program p c todo)(TC_program p next todo)
 | TT_program_done p w todo :@tree_transition M rho(TC_program p(PC_done w)todo)(TC_return w todo)
 | TT_next p w todo :@tree_transition M rho(TC_return w(TF_next p::todo))(TC_run p w todo)
 | TT_leave w after address T saved todo :concrete_leave w address T saved after ->
   @tree_transition M rho(TC_return w(TF_leave address T saved::todo))(TC_return after todo)
 | TT_done w :@tree_transition M rho(TC_return w[])(TC_done w).
Definition tree_operational_machine M rho p :call_machine :=
 @CallMachine(tree_configuration M)(fun _ _ w=>TC_run p w[])(@tree_transition M rho)
 (fun c=>match c with TC_done w=>Some(0,w)|_=>None end).
Fixpoint tree_stack_safe M rho w(todo:list tree_frame) :Prop :=match todo with
 |[]=>True
 |TF_next p::rest=>tagged_tree_prefix_safe M rho w p /\forall after,tagged_tree_runs(machine_returns M)rho w p after ->tree_stack_safe M rho after rest
 |TF_leave address T saved::rest=>(exists after,concrete_leave w address T saved after) /\
   forall after,concrete_leave w address T saved after ->tree_stack_safe M rho after rest end.
Definition tree_configuration_safe M rho(c:tree_configuration M) :=match c with
 |TC_run p w todo=>tagged_tree_prefix_safe M rho w p /\forall after,tagged_tree_runs(machine_returns M)rho w p after ->tree_stack_safe M rho after todo
 |TC_program p c todo=>call_machine_safe(program_operational_machine M rho p)c /\
   forall n reached value after,call_prefix(program_operational_machine M rho p)n c reached ->
   call_outcome(program_operational_machine M rho p)reached=Some(value,after) ->tree_stack_safe M rho after todo
 |TC_return w todo=>tree_stack_safe M rho w todo
 |TC_done _=>True end.

Lemma tree_configuration_preservation M rho c next :@tree_configuration_safe M rho c ->
 @tree_transition M rho c next ->@tree_configuration_safe M rho next.
Proof.
 intros Safe Step; destruct Step; cbn in Safe|-*.
 - destruct Safe as[Safe Rest]; split; [apply program_prefix_safe_operational,Safe|].
   intros n reached value after Prefix Returned; apply Rest; constructor.
   apply(proj2(@program_machine_returns_sound M rho p w value after ltac:(exists n,reached; auto))).
 - destruct Safe as[[A B]Rest]; split; [exact A|]. intros middle Run; split; [apply B,Run|].
   intros after Tail; apply Rest; econstructor; eassumption.
 - destruct Safe as[[v[Eval[Yes No]]]Rest]; assert(v=value)by(eapply cevaluates_deterministic; eauto); subst v.
   split; [apply Yes,H0|]. intros after Run; apply Rest; eapply TR_true; eassumption.
 - destruct Safe as[[v[Eval[Yes No]]]Rest]; assert(v=0)by(eapply cevaluates_deterministic; eauto); subst v.
   split; [apply No; reflexivity|]. intros after Run; apply Rest; eapply TR_false; eassumption.
 - destruct Safe as[[Exists All]Rest]; destruct(All address entered H)as[Body Leave].
   split; [exact Body|]. intros middle Run; split; [apply Leave,Run|].
   intros after Exit; apply Rest; econstructor; eassumption.
 - destruct Safe as[Safe Rest].
   destruct(Safe 0 w(BP_zero _ _ _ _))as[Guard Body].
   split; [apply(Body value H H0)|]. intros middle Run; split.
   + exact(@tagged_tree_prefix_safe_loop_tail M rho w loc inv guard body value middle Safe H H0 Run).
   + intros after Tail; apply Rest; eapply TR_while_true; eassumption.
 - destruct Safe as[Safe Rest]; apply Rest; constructor; assumption.
 - destruct Safe as[Safe Rest]; apply Rest; constructor.
 - destruct Safe as[Safe Rest].
   assert(call_outcome(program_operational_machine M rho p)c=None)as Pending by(destruct H; reflexivity).
   assert(call_prefix(program_operational_machine M rho p)1 c next)as One by(econstructor; [exact Pending|exact H|constructor]).
   split; [eapply call_machine_safe_after_prefix; eassumption|].
   intros n reached value after Prefix Returned; eapply Rest; [eapply call_prefix_compose; [exact One|exact Prefix]|exact Returned].
 - destruct Safe as[Safe Rest]; eapply Rest; [constructor|reflexivity].
 - exact Safe.
 - destruct Safe as[Exists All]; apply All,H.
 - exact I.
Qed.

Lemma tree_configuration_progress M rho root c :@tree_configuration_safe M rho c ->
 (exists value after,call_outcome(tree_operational_machine M rho root)c=Some(value,after)) \/
 (call_outcome(tree_operational_machine M rho root)c=None /\exists next,@tree_transition M rho c next).
Proof.
 destruct c as[p w todo|p c todo|w todo|w]; intro Safe.
 - right; split; [reflexivity|]. destruct Safe as[Safe Rest]; destruct p as[p|a b|guard a b|loc x T body|loc inv guard body|loc lhs rhs select upd].
   + exists(TC_program p(PC_run p w[])todo); constructor.
   + exists(TC_run a w(TF_next b::todo)); constructor.
   + destruct Safe as[v[Eval Branch]]; destruct(Nat.eq_dec v 0)as[Zero|NZ].
     * subst v; exists(TC_run b w todo); apply TT_false; assumption.
     * exists(TC_run a w todo); eapply TT_true; eassumption.
   + destruct Safe as[[address[entered Decl]]All].
     exists(TC_run body entered(TF_leave address T(wenv w)::todo)); constructor; exact Decl.
   + destruct(Safe 0 w(BP_zero _ _ _ _))as[[v Eval]Body]; destruct(Nat.eq_dec v 0)as[Zero|NZ].
     * subst v; exists(TC_return w todo); apply TT_while_false; assumption.
     * exists(TC_run body w(TF_next(TWhile loc inv guard body)::todo)); eapply TT_while_true; eassumption.
   + exists(TC_return w todo); constructor.
 - right; split; [reflexivity|]. destruct Safe as[Safe Rest].
   destruct(Safe 0 c(CP_zero(program_operational_machine M rho p)c))as[[v[after Returned]]|[Pending[next Step]]].
   + destruct c; try discriminate; inversion Returned; subst. exists(TC_return after todo); constructor.
   + exists(TC_program p next todo); constructor; exact Step.
 - right; split; [reflexivity|]. destruct todo as[|frame todo]; [exists(TC_done w); constructor|].
   destruct frame as[p|address T saved].
   + exists(TC_run p w todo); constructor.
   + destruct Safe as[[after Leave]Rest]; exists(TC_return after todo); constructor; exact Leave.
 - left; exists 0,w; reflexivity.
Qed.
Theorem tagged_tree_prefix_safe_operational M rho w p :tagged_tree_prefix_safe M rho w p ->
 machine_call_safe(tree_operational_machine M rho p)0[]w.
Proof.
 intros Safe n reached Prefix; apply tree_configuration_progress.
 eapply(@call_prefix_invariant(tree_operational_machine M rho p)(@tree_configuration_safe M rho)); [| |exact Prefix].
 - split; [exact Safe|intros after Run; exact I].
 - intros c next Inv Pending Step; eapply tree_configuration_preservation; eassumption.
Qed.
