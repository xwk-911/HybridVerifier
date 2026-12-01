Require Import Coq.ZArith.ZArith Coq.micromega.Lia.
From AUXLib Require Import int_auto.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Import heap_lemmas delete_lemmas.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Lemma proof_of_min_node_entail_wit_1:min_node_entail_wit_1.
Proof. unfold min_node_entail_wit_1;left;intros;subst h_pre.
 rewrite(heap_open nodes_pre tree ltac:(assumption));unfold NodeFields,CursorTag;cbn[HeapContext];Intros;entailer!;lia. Qed.
Lemma proof_of_min_node_entail_wit_2:min_node_entail_wit_2.
Proof. unfold min_node_entail_wit_2;right;intros;unfold CursorRoot;cbn[Plug];entailer!. Qed.
Lemma proof_of_min_node_entail_wit_3:min_node_entail_wit_3.
Proof. unfold min_node_entail_wit_3;intros;Exists path focus;entailer!. Qed.
Lemma proof_of_min_node_entail_wit_4:min_node_entail_wit_4.
Proof. unfold min_node_entail_wit_4;right;intros;unfold CursorRoot in *;subst cur_2.
 assert(Hleft:Present(Left focus))by(destruct(Left focus);[cbn[Root]in *;lia|discriminate]).
 assert(Hnon:Nonempty(Left focus)=true)by(destruct(Left focus);[contradiction|reflexivity]).
 assert(Hnode:Node(Root focus)(Key focus)(Color focus)(Left focus)(Right focus)=focus)by(destruct focus;[contradiction|reflexivity]).
 assert(Hminimum:MinNode(Left focus)=MinNode tree)by(rewrite<-(min_node_left focus Hnon);assumption).
 rewrite(heap_open nodes_pre(Left focus)Hleft);cbn[HeapContext Plug];unfold CursorTag,NodeFields.
 rewrite Hnode;Intros;entailer!;lia.
Qed.
Lemma proof_of_min_node_entail_wit_5:min_node_entail_wit_5.
Proof. unfold min_node_entail_wit_5;right;intros;unfold CursorRoot;entailer!. Qed.
Lemma proof_of_min_node_entail_wit_6:min_node_entail_wit_6.
Proof. unfold min_node_entail_wit_6;right;intros;Exists next_path next_focus cur_2;rewrite PreH4;entailer!. Qed.
Lemma proof_of_min_node_return_wit_1:min_node_return_wit_1.
Proof. unfold min_node_return_wit_1;right;intros;unfold CursorRoot in *.
 sep_apply(heap_negative nodes_pre(Left focus_2)ltac:(assumption));Intros.
 assert(Hself:MinNode focus_2=focus_2)by(destruct focus_2;[contradiction|cbn[Left]in *;subst;reflexivity]).
 assert(Hwhole:MinNode tree=focus_2)by(rewrite<-PreH7;exact Hself).
 rewrite Hwhole;Exists path_3;unfold CursorTag;rewrite H;cbn[HeapTree];entailer!.
Qed.
Print Assumptions proof_of_min_node_entail_wit_1.
Print Assumptions proof_of_min_node_entail_wit_2.
Print Assumptions proof_of_min_node_entail_wit_3.
Print Assumptions proof_of_min_node_entail_wit_4.
Print Assumptions proof_of_min_node_entail_wit_5.
Print Assumptions proof_of_min_node_entail_wit_6.
Print Assumptions proof_of_min_node_return_wit_1.
