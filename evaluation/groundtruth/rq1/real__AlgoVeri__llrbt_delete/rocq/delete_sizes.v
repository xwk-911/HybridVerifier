Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Lia Coq.Bool.Bool.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Export delete_balance.
Local Open Scope Z_scope.
Lemma with_left_size_le t l:(Size l<=Size(Left t))%nat->(Size(WithLeft t l)<=Size t)%nat.
Proof. destruct t;cbn[WithLeft Left Size];intros;lia. Qed.
Lemma with_right_size_le t r:(Size r<=Size(Right t))%nat->(Size(WithRight t r)<=Size t)%nat.
Proof. destruct t;cbn[WithRight Right Size];intros;lia. Qed.
Lemma with_value_size t k:Size(WithValue t k)=Size t.
Proof. destruct t;reflexivity. Qed.
Lemma delete_min_size fuel:forall t,(Size(DeleteMinFuel fuel t)<=Size t)%nat.
Proof.
 induction fuel as[|fuel IH];intros[|i k c l r];try(cbn[DeleteMinFuel Size];lia).
 destruct l as[|j v lc a b];[cbn[DeleteMinFuel Size];lia|].
 rewrite delete_min_unroll by reflexivity;rewrite fixup_size.
 pose proof(with_left_size_le(ShiftLeft(Node i k c(Node j v lc a b)r))_ (IH _))as H.
 rewrite shift_left_size in H;exact H.
Qed.
Lemma delete_fuel_size fuel:forall t x,(Size(DeleteFuel fuel t x)<=Size t)%nat.
Proof.
 induction fuel as[|fuel IH];intros[|i k c l r]x;try(cbn[DeleteFuel Size];lia).
 cbn[DeleteFuel Value];destruct(Z.ltb x k).
 - rewrite fixup_size.
   pose proof(with_left_size_le(ShiftLeft(Node i k c l r))_(IH _ x))as H;rewrite shift_left_size in H;exact H.
 - destruct(andb(Z.eqb x(Value(TurnRight(Node i k c l r))))(negb(Nonempty(Right(TurnRight(Node i k c l r))))));[cbn[Size];lia|].
   set(current:=ShiftRight(TurnRight(Node i k c l r))).
   assert(Hsize:Size current=Size(Node i k c l r))by(unfold current;rewrite shift_right_size,turn_right_size;reflexivity).
   destruct(Z.eqb x(Value current)).
   + destruct(Nonempty(MinNode(Right current))).
     * rewrite fixup_size,with_value_size.
       pose proof(with_right_size_le current _ (delete_min_size fuel _))as H;rewrite Hsize in H;exact H.
     * rewrite fixup_size,Hsize;lia.
   + rewrite fixup_size;pose proof(with_right_size_le current _ (IH _ x))as H;rewrite Hsize in H;exact H.
Qed.
Lemma delete_size t x:(Size(Delete t x)<=Size t)%nat.
Proof. unfold Delete,Blacken;rewrite set_color_size;pose proof(delete_fuel_size(S(Size t))(ReadyToDelete t)x)as H;rewrite ready_to_delete_size in H;exact H. Qed.
Lemma build_fold_size keys:forall t,(Size(fold_left BuildStep keys t)<=length keys+Size t)%nat.
Proof.
 induction keys as[|x keys IH];intros t;cbn[fold_left length];[lia|].
 pose proof(IH(BuildStep t x))as H.
 assert(Hstep:(Size(BuildStep t x)<=S(Size t))%nat).
 { unfold BuildStep,Blacken;rewrite set_color_size;pose proof(insert_size_bounds t x(Z.of_nat(Size t)));lia. }
 lia.
Qed.
Lemma build_size keys:(Size(Build keys)<=length keys)%nat.
Proof. pose proof(build_fold_size keys Empty)as H;unfold Build;cbn[Size]in H;lia. Qed.
Lemma delete_final_size keys x:(Size(DeleteFinal keys x)<=length keys)%nat.
Proof. unfold DeleteFinal;pose proof(delete_size(Build keys)x);pose proof(build_size keys);lia. Qed.
Lemma delete_final_preorder_bound keys x:(length(Preorder(DeleteFinal keys x))<=2*length keys)%nat.
Proof. rewrite preorder_length;pose proof(delete_final_size keys x);lia. Qed.

Print Assumptions with_left_size_le.
Print Assumptions with_right_size_le.
Print Assumptions with_value_size.
Print Assumptions delete_min_size.
Print Assumptions delete_fuel_size.
Print Assumptions delete_size.
Print Assumptions build_fold_size.
Print Assumptions build_size.
Print Assumptions delete_final_size.
Print Assumptions delete_final_preorder_bound.
