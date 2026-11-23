From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
 AssignmentCPS SourceExec ProgramExec MemoryFrame SourceExamples.
Import ListNotations.
Set Implicit Arguments.
Definition uninitialized_struct_world :=World
 (fun a=>if Nat.eq_dec a 1 then Some(0,None)else if Nat.eq_dec a 2 then Some(0,Some 7)else None)
 (fun a=>a=1 \/a=2)(fun x=>if Nat.eq_dec x 3 then Some 1 else None).
Definition uninitialized_struct_state :=State(Snapshot false[][]
 [Storage(Cell(Lit 1)0 None);Storage(Cell(Lit 2)0(Some(Lit 7)))][(3,Lit 1)][])[] .
Definition local_field_lvalue :=FieldLvalue(LocalLvalue 3)S.
Theorem field_lvalue_has_address_without_reading_base rho :addresses rho uninitialized_struct_world local_field_lvalue 2.
Proof. apply Address_field,Address_local; reflexivity. Qed.
Theorem uninitialized_base_value_cannot_be_read rho value :~evaluates rho uninitialized_struct_world(ELocal 3 0)value.
Proof.
 intro Eval; inversion Eval; subst.
 match goal with Env:wenv uninitialized_struct_world 3=Some ?a |- _=>
   cbn in Env; inversion Env; subst a end.
 match goal with Mem:wmem uninitialized_struct_world 1=Some(0,Some _) |- _=>cbn in Mem; discriminate end.
Qed.
Theorem replacing_field_address_by_base_value_read_is_invalid rho value :
 ~cevaluates rho uninitialized_struct_world(CUnary S(CAtom(ELocal 3 0)))value.
Proof.
 intro Eval; inversion Eval; subst.
 match goal with Inner:cevaluates _ _(CAtom(ELocal 3 0))_ |- _=>inversion Inner; subst end.
 eapply uninitialized_base_value_cannot_be_read; eassumption.
Qed.
Theorem field_address_cps_keeps_uninitialized_base n log :
 addr_cps no_solver uninitialized_struct_state local_field_lvalue n log(fun out=>(true,output_log out))=(true,log).
Proof. reflexivity. Qed.
Theorem recursive_field_chain_addresses rho w x base :wenv w x=Some base ->
 addresses rho w(FieldLvalue(FieldLvalue(LocalLvalue x)S)S)(S(S base)).
Proof. intro Env; repeat constructor; exact Env. Qed.
Definition array_index_lvalue :=IndexLvalue(CAtom(EValue(Lit 10)))(CAtom(EValue(Lit 3)))Nat.add.
Theorem array_index_address rho w :addresses rho w array_index_lvalue 13.
Proof. unfold array_index_lvalue; eapply Address_index with(a:=10)(i:=3); repeat constructor. Qed.
Theorem array_index_cps_value s n log :
 addr_cps no_solver s array_index_lvalue n log(fun out=>
   (true,output_log out))=(true,log).
Proof. reflexivity. Qed.
Theorem actual_field_assignment rho :
 assignment_executes rho uninitialized_struct_world local_field_lvalue(CAtom(EValue(Lit 8)))0
 (written_world uninitialized_struct_world 2 0 8).
Proof.
 exists 2,8; split; [apply field_lvalue_has_address_without_reading_base|].
 split; [repeat constructor|]. apply Concrete_write with(old:=Some 7); [right; reflexivity|discriminate|reflexivity].
Qed.

Theorem recursive_field_cps_rule check s base field n log K :
 addr_cps check s(FieldLvalue base field)n log K=
 addr_cps check s base n log(fun out=>K(return_unary field out)).
Proof. reflexivity. Qed.
Theorem pointer_field_cps_rule check s receiver field n log K :
 addr_cps check s(FieldLvalue(DerefLvalue receiver)field)n log K=
 ceval Executing check s receiver n log(fun out=>K(return_unary field out)).
Proof. reflexivity. Qed.
Theorem array_index_cps_rule check s base index op n log K :
 addr_cps check s(IndexLvalue base index op)n log K=
 ceval Executing check s base n log(fun a=>ceval Executing check(output_state a)index(next_symbol a)(output_log a)
 (fun b=>K(return_binary op a b))).
Proof. reflexivity. Qed.
