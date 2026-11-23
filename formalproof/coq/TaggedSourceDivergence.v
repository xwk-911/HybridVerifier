From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS Expressions ConditionalEval
 ReadSourceAssertions TemplateCall ProgramExec TaggedSourceTree TaggedSourceTreeFunction.
Import ListNotations.
Set Implicit Arguments.

(* This exposes a mismatch between loop partial safety and the current
   big-step call safety interface. It is not a termination assumption. *)
Definition source_spin (inv:read_formula) :=
 TWhile 0 inv (CAtom(EValue(Lit 1)))(TProgram PSkip).

Theorem source_spin_safe impl rho w inv : tagged_tree_safe impl rho w(source_spin inv).
Proof.
 intros count reached Prefix; split.
 - exists 1; repeat constructor.
 - intros value Eval Nonzero; exact I.
Qed.

Theorem source_spin_no_return impl rho w inv after :
 ~tagged_tree_runs impl rho w(source_spin inv)after.
Proof.
 unfold source_spin; intro Run.
 remember(TWhile 0 inv(CAtom(EValue(Lit 1)))(TProgram PSkip))as p eqn:Shape.
 induction Run; inversion Shape; subst.
 - assert(cevaluates rho w(CAtom(EValue(Lit 1)))1)as One by(repeat constructor).
   assert(1=0)by(eapply cevaluates_deterministic; eassumption); discriminate.
 - apply IHRun2; reflexivity.
Qed.

Definition source_spin_implementation rho inv :function_semantics :=
 fun _ _ before _ after=>tagged_tree_runs (fun _ _ _ _ _=>False)rho before(source_spin inv)after.

Theorem source_spin_call_not_safe rho inv w loc fn args destination T :
 ~program_safe(source_spin_implementation rho inv)rho w(PCall loc fn args destination T).
Proof.
 intros(values & address & Args & Destination & [value[middle Run]] & Write).
 exact(source_spin_no_return Run).
Qed.

Theorem source_spin_function_partial_correct pred nl rho w pre post :
 tagged_function_correct pred nl (fun _ _ _ _ _=>False)rho w
   (TaggedSourceFunction pre post(source_spin pre)).
Proof.
 split; [apply source_spin_safe|]. intros after Run.
 exfalso; exact(source_spin_no_return Run).
Qed.

From HybridQCP Require Import PartitionedSourcePartialContract.
From HybridQCP Require Import PartitionedSourceTemplateCall.

Theorem source_spin_partial_contract pred nl rho inv fn protected pre post :
 source_partial_contract pred nl(source_spin_implementation rho inv)fn protected pre post.
Proof.
 intros valuation values before logical Sub Pre value middle Run.
 exfalso; exact(source_spin_no_return Run).
Qed.

Theorem source_spin_not_total_contract pred nl rho inv fn protected post :
 ~source_declared_contract pred nl(source_spin_implementation rho inv)fn protected(ReadAtom ReadEmp[])post.
Proof.
 intro Contract.
 set(w:=World(fun _=>None)(fun _=>False)(fun _=>None)).
 assert(subperm(fun _=>False)(wperm w))as Sub by(intros a F; contradiction).
 assert(read_source_meaning pred nl rho[]w(ReadAtom ReadEmp[])(fun _=>False))as Pre.
 { exists []; split; [constructor|]. split; [reflexivity|intros a F; contradiction]. }
 destruct(proj1(Contract rho[]w(fun _=>False)Sub Pre))as[value[middle Run]].
 exact(source_spin_no_return Run).
Qed.
