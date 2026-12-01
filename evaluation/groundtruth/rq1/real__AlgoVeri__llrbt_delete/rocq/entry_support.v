Require Import Coq.ZArith.ZArith Coq.micromega.Lia.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Export entry_lemmas delete_vc_support delete_membership.
Local Open Scope Z_scope.
Lemma root_ready t:Root(ReadyToDelete t)=Root t.
Proof. unfold ReadyToDelete;destruct(andb _ _);[destruct t|];reflexivity. Qed.
Lemma count_ready t:Count(ReadyToDelete t)=Count t.
Proof. unfold Count;rewrite ready_to_delete_size;reflexivity. Qed.
Lemma ready_red t:IsRed(Left t)=false->IsRed(Right t)=false->ReadyToDelete t=SetColor t 1.
Proof. intros Hl Hr;unfold ReadyToDelete;rewrite Hl,Hr;reflexivity. Qed.
Lemma ready_left_red t:IsRed(Left t)=true->ReadyToDelete t=t.
Proof. intros H;unfold ReadyToDelete;rewrite H;reflexivity. Qed.
Lemma ready_right_red t:IsRed(Right t)=true->ReadyToDelete t=t.
Proof. intros H;unfold ReadyToDelete;rewrite H;destruct(IsRed(Left t));reflexivity. Qed.
Lemma delete_final_at keys x:DeleteFinal keys x=Blacken(DeleteAt(ReadyToDelete(Build keys))x(Count(Build keys)+1)).
Proof.
 unfold DeleteFinal,Delete,DeleteAt,Count.
 replace(Z.to_nat(Z.of_nat(Size(Build keys))+1))with(S(Size(Build keys)))by lia;reflexivity.
Qed.
Lemma count_final_le_build keys x:Count(DeleteFinal keys x)<=Count(Build keys).
Proof. unfold DeleteFinal,Count;pose proof(delete_size(Build keys)x);lia. Qed.
Lemma final_correct keys x:DeleteResult(Build keys)(DeleteFinal keys x)x/\LLRBT(DeleteFinal keys x)/\Color(DeleteFinal keys x)=0.
Proof. destruct(delete_final_result keys x)as[Hresult Hc];split;[exact Hresult|split;[exact(proj1 Hresult)|exact Hc]]. Qed.
Lemma final_build_empty keys x:Build keys=Empty->DeleteFinal keys x=Empty.
Proof. intros H;unfold DeleteFinal,Delete;rewrite H;reflexivity. Qed.
