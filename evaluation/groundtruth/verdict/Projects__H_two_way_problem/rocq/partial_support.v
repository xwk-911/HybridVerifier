From PVbench.Projects.H_two_way_problem.rocq Require Import native_support.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
Ltac two_way_focus_array :=
 lazymatch goal with |- _ |-- ?Q =>
 lazymatch Q with
 | context[UCharArray.missing_i ?base ?index 0 ?count ?values] => sep_apply(UCharArray.full_split_to_missing_i base index count values 0 ltac:(lia))
 | context[UIntArray.missing_i ?base ?index 0 ?count ?values] => sep_apply(UIntArray.full_split_to_missing_i base index count values 0 ltac:(lia))
 end end.
Ltac two_way_forget_uint :=
 lazymatch goal with |- _ |-- ?Q =>
 lazymatch Q with context[UIntArray.missing_i ?base ?index 0 ?count ?values] =>
 sep_apply(store_uint_undef_store_uint(base+index*sizeof(UINT))(Znth index values 0))
 end end.
