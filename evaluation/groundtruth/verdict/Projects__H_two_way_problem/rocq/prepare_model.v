(* Mathematical meaning of the original shift-table preprocessing. *)
From PVbench.Projects.H_two_way_problem.rocq Require Export string_model.
From SimpleC.SL Require Export Mem SeparationLogic.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Lemma nth_zero_repeat index count:nth index(repeat 0 count)0=0.
Proof. revert index;induction count as[|count IH];intros[|index];cbn;auto. Qed.
Lemma znth_zero_repeat index count:Znth index(repeat_Z 0 count)0=0.
Proof. unfold Znth,repeat_Z;apply nth_zero_repeat. Qed.
Lemma prepared_initial word:Prepared word 0(repeat_Z 0 8)(repeat_Z 0 256).
Proof.
 unfold Prepared;split;[vm_compute;reflexivity|];split;[vm_compute;reflexivity|].
 intros byte Hbyte;rewrite !znth_zero_repeat;split.
 - rewrite Z.testbit_0_l;unfold sublist;simpl;split;[discriminate|contradiction].
 - reflexivity.
Qed.
Definition ShiftFold(word:list Z)(byte offset latest:Z):Z*Z:=
 fold_left(fun state x=>(fst state+1,if Z.eqb x byte then fst state+1 else snd state))word(offset,latest).
Lemma shift_fold_position word byte offset latest:
 fst(ShiftFold word byte offset latest)=offset+Zlength word.
Proof.
 revert offset latest;induction word as[|value rest IH];intros offset latest;cbn[ShiftFold fold_left];rewrite ?Zlength_nil,?Zlength_cons.
 - change(offset=offset+0);lia.
 - change(fst(ShiftFold rest byte(offset+1)(if Z.eqb value byte then offset+1 else latest))=offset+Z.succ(Zlength rest)).
   rewrite IH;lia.
Qed.
Lemma last_shift_append word value byte:
 LastShift(word++[value])byte=if Z.eqb value byte then Zlength word+1 else LastShift word byte.
Proof.
 unfold LastShift;rewrite fold_left_app;cbn[fold_left].
 pose proof(shift_fold_position word byte 0 0)as Hposition;unfold ShiftFold in Hposition.
 rewrite Hposition;destruct(Z.eqb value byte);reflexivity.
Qed.
Print Assumptions nth_zero_repeat.
Print Assumptions znth_zero_repeat.
Print Assumptions prepared_initial.
Print Assumptions shift_fold_position.
Print Assumptions last_shift_append.
