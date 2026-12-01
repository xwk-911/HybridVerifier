Require Import Coq.ZArith.ZArith.
From SimpleC.SL Require Import Mem SeparationLogic.
Import naive_C_Rules.
Local Open Scope Z_scope.
Lemma qcp_pointer_size_is_32_bits: ptr_size_Z=4.
Proof. reflexivity. Qed.
Lemma qcp_unsigned_int_size_is_32_bits: sizeof_front_end_type FET_uint=4.
Proof. reflexivity. Qed.
Lemma qcp_unsigned_minus_one_is_uint_max: unsigned_last_nbits (-1) 32=4294967295.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions qcp_pointer_size_is_32_bits.
Print Assumptions qcp_unsigned_int_size_is_32_bits.
Print Assumptions qcp_unsigned_minus_one_is_uint_max.
