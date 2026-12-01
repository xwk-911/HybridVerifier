Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Lia Coq.Strings.String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Export helper_lib.
Import naive_C_Rules ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Lemma retired_zero nodes:emp|--Retired nodes 0.
Proof. unfold Retired;Exists(@nil Z);cbn[RetiredSlots];entailer!. Qed.
Lemma retired_slots_app nodes xs ys:RetiredSlots nodes xs **RetiredSlots nodes ys|--RetiredSlots nodes(xs++ys).
Proof. induction xs;cbn[RetiredSlots app];[entailer!|sep_apply IHxs;entailer!]. Qed.
Lemma retired_combine nodes a b:Retired nodes a **Retired nodes b|--Retired nodes(a+b).
Proof. unfold Retired;Intros xs ys;Exists(xs++ys);rewrite Zlength_app;sep_apply(retired_slots_app nodes xs ys);entailer!. Qed.
Lemma node_fields_retire nodes index key col left right:NodeFields nodes index key col left right|--EmptySlot nodes index.
Proof.
 unfold NodeFields,EmptySlot.
 sep_apply(store_int_undef_store_int(&(((nodes+index*sizeof("RBNode"))) # "RBNode" ->ₛ "val"))key).
 sep_apply(store_int_undef_store_int(&(((nodes+index*sizeof("RBNode"))) # "RBNode" ->ₛ "red"))col).
 sep_apply(store_int_undef_store_int(&(((nodes+index*sizeof("RBNode"))) # "RBNode" ->ₛ "left"))left).
 sep_apply(store_int_undef_store_int(&(((nodes+index*sizeof("RBNode"))) # "RBNode" ->ₛ "right"))right).
 entailer!.
Qed.
Lemma node_retired nodes index key col left right:NodeFields nodes index key col left right|--Retired nodes 1.
Proof. sep_apply(node_fields_retire nodes index key col left right);unfold Retired;Exists[index];cbn[RetiredSlots];entailer!. Qed.
Lemma heap_retire nodes tree:HeapTree nodes tree|--Retired nodes(Count tree).
Proof.
 induction tree as[|i k c l IHl r IHr].
 - change(HeapTree nodes Empty|--Retired nodes 0);cbn[HeapTree];apply retired_zero.
 - cbn[HeapTree];Intros;sep_apply(node_retired nodes i k c(Root l)(Root r));sep_apply IHl;sep_apply IHr.
   sep_apply(retired_combine nodes (Count l)(Count r));sep_apply(retired_combine nodes 1(Count l+Count r)).
   replace(Count(Node i k c l r))with(1+(Count l+Count r))by(unfold Count;cbn[Size];rewrite Nat2Z.inj_succ,Nat2Z.inj_add;lia);entailer!.
Qed.
Lemma root_remainder_close nodes tree:HeapTree nodes(Left tree) **RootRemainder nodes tree|--HeapTree nodes tree.
Proof. destruct tree;cbn[Left RootRemainder HeapTree];Intros;entailer!. Qed.
Lemma root_remainder_open nodes tree:HeapTree nodes tree|--HeapTree nodes(Left tree) **RootRemainder nodes tree.
Proof. destruct tree;cbn[Left RootRemainder HeapTree];Intros;entailer!. Qed.
Lemma context_fold nodes path focus:HeapTree nodes focus **HeapContext nodes path(Root focus)|--HeapTree nodes(Plug path focus).
Proof.
 revert focus;induction path as[|i k c r outer IH];intros focus.
 - cbn[HeapContext Plug];entailer!.
 - cbn[HeapContext Plug];Intros.
   eapply derivable1_trans with(y:=HeapTree nodes(Node i k c focus r) **HeapContext nodes outer i).
   + cbn[HeapTree];entailer!.
   + change(HeapTree nodes(Node i k c focus r) **HeapContext nodes outer(Root(Node i k c focus r))|--HeapTree nodes(Plug outer(Node i k c focus r)));apply IH.
Qed.
