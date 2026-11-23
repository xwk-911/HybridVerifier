From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume QuantifiedAssertions QuantifiedSupport
 ProductionBinders BranchCPS Expressions ConditionalEval AssignmentCPS WriteCPS GroundChecker PredicatePrecision ReadSourceAssertions ReadPredicateDeclarations
 RecursiveReadPredicates ReadPredicateExamples RefiningLoadExamples BorrowedReadFrameBoundary TaggedHeapPartition TaggedReadPartition
 BorrowedSourceCallSound TemplateCall HybridCallBoundary MemoryFrame BorrowedSourceProduction BorrowedRestoredAssignment BorrowedReturnPost ScopeExitCPS BorrowedAccessWrite.
Import ListNotations.
Set Implicit Arguments.
Definition boundary_table:read_predicate_table :=fun id=>ReadPredicateDeclaration id 0(ReadAtom ReadEmp[]).
Definition boundary_nl:nl_interpretation :=fun _ _ _=>False.
Definition boundary_context:=State(Snapshot false[][][][][])[] .
Definition boundary_production :=produce_borrowed_source 1 ground_checker ground_checker boundary_table boundary_nl[]boundary_context[]borrowed_read_body 0 0[]
 (fun tags _ out log=>(existsb fst tags,log)).
Example boundary_production_adds_owned :fst boundary_production=true.
Proof. vm_compute; reflexivity. Qed.
Definition boundary_write :tagged_resources->nat->continuation :=fun tags next out log=>
 exec_restored_assignment 1(recursive_read_predicates ground_checker boundary_table boundary_nl)ground_checker boundary_table empty_write_updater 0 0 tags out
 (DerefLvalue(CAtom(EValue(Lit 1))))(CAtom(EValue(Lit 8)))0 next log(fun _ _ _ ll=>(true,ll)).
Definition boundary_pipeline :=produce_borrowed_source 1 ground_checker ground_checker boundary_table boundary_nl[]boundary_context[]borrowed_read_body 0 0[]boundary_write.
Example boundary_pipeline_accepts :fst boundary_pipeline=true.
Proof. vm_compute; reflexivity. Qed.
Lemma boundary_pipeline_log_valid :log_valid(recursive_read_predicates ground_checker boundary_table boundary_nl)boundary_nl(snd boundary_pipeline).
Proof.
 vm_compute; constructor.
 - intros rho w Model.
   destruct Model as[[p[Sub[p1[p2[D[J[[NZ[Stored Foot]]Rest]]]]]]]Other].
   exists p1; split.
   + intros a Own; apply Sub; apply(proj2(J a)); left; exact Own.
   + split; [exact NZ|]. split; [exists(Some(rho 1)); exact Stored|exact Foot].
 - constructor.
   + intros rho w Model; split; reflexivity.
   + constructor.
     * intros rho w Model; split.
       -- constructor; [intros out Resolve; vm_compute in Resolve; inversion Resolve; exact I|constructor].
       -- intros private values reads Empty Trace a Read Own; exfalso; exact(Empty a Own).
     * constructor.
Qed.

(* This is a boundary of a PROPOSED entry-to-callee-contract inference. The
   fragment is real CPS, but it is not a claim about a completed declaration
   verifier, whose caller-private entry has not yet been instantiated. *)
Definition boundary_after:=written_world initialized_unknown_world 1 0 8.
Lemma boundary_actual_write :concrete_write initialized_unknown_world 1 0 8 boundary_after.
Proof. apply Concrete_write with(old:=Some 7); [reflexivity|discriminate|reflexivity]. Qed.
Lemma boundary_breaks_private :~protected_call_effect initialized_unknown_world borrowed_cell_frame boundary_after.
Proof.
 intro Effect; pose proof(protected_memory Effect 1 eq_refl)as Mem; discriminate Mem.
Qed.
Definition boundary_impl:function_semantics :=fun _ _ before value after=>value=0 /\concrete_write before 1 0 8 after.
Theorem boundary_partial_contract_does_not_follow demand :
 ~borrowed_source_partial_contract(recursive_read_predicates ground_checker boundary_table boundary_nl)boundary_nl demand
 boundary_impl 0 borrowed_read_body(ReadAtom ReadEmp[]).
Proof.
 intro Contract.
 destruct(Contract(fun _=>0)[]initialized_unknown_world(fun _=>False)borrowed_cell_frame 0 boundary_after
 ltac:(intros a F; contradiction)ltac:(intros a H; exact H)ltac:(intros a F; contradiction)
 (borrowed_read_available _ _ _)
 ltac:(exists(fun _=>False); split; [intros a F; contradiction|apply borrowed_read_available])
 ltac:(split; [reflexivity|exact boundary_actual_write]))as[Frame Post].
 exact(boundary_breaks_private Frame).
Qed.

(* Minimal resource-entry repair for this actual private context: carry the
   caller's retained cell as false. The source precondition may still READ it;
   the same write then has no owned storage match. *)
Definition boundary_private_tags:tagged_resources:=[(false,Storage(Cell(Lit 1)0(Some(Lit 7))))].
Definition boundary_private_context:=State(Snapshot false[](map snd boundary_private_tags)[][][])[] .
Example boundary_private_read_is_preserved :
 fst(produce_borrowed_source 1 ground_checker ground_checker boundary_table boundary_nl boundary_private_tags boundary_private_context[]borrowed_read_body 0 0[]
 (fun tags _ _ log=>(negb(existsb fst tags),log)))=true.
Proof. vm_compute; reflexivity. Qed.
Example boundary_private_write_is_rejected :
 fst(produce_borrowed_source 1 ground_checker ground_checker boundary_table boundary_nl boundary_private_tags boundary_private_context[]borrowed_read_body 0 0[]boundary_write)=false.
Proof. vm_compute; reflexivity. Qed.

From HybridQCPWork Require Import BorrowedRequireEntry.
Example boundary_real_entry_keeps_shared_read :
 fst(prepare_borrowed_require 1 ground_checker ground_checker boundary_table boundary_nl
 (map snd boundary_private_tags)[][]borrowed_read_body 0 0[]
 (fun tags _ _ log=>(negb(existsb fst tags),log)))=true.
Proof. vm_compute; reflexivity. Qed.
Example boundary_real_entry_rejects_private_write :
 fst(prepare_borrowed_require 1 ground_checker ground_checker boundary_table boundary_nl
 (map snd boundary_private_tags)[][]borrowed_read_body 0 0[]boundary_write)=false.
Proof. vm_compute; reflexivity. Qed.
