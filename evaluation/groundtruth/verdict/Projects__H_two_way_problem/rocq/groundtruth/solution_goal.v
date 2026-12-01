Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import PVbench.Projects.H_two_way_problem.rocq.spec_lib.
Require Import PVbench.Projects.H_two_way_problem.rocq.helper_lib.
Local Open Scope sac.

(*----- Function twoway_strstr -----*)

Definition twoway_strstr_safety_wit_1 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) ,
  (UIntArray.full ( &( "shift" ) ) 256 (repeat_Z (0) (256)) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 (repeat_Z (0) (8)) )
  **  ((( &( "mem0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "l" ) )) # UInt  |->_)
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition twoway_strstr_safety_wit_2 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ ((8 * 4 ) <> 0) ”
.

Definition twoway_strstr_safety_wit_3 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ ((8 * 4 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (8 * 4 )) ”
.

Definition twoway_strstr_safety_wit_4 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (8 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 8) ”
.

Definition twoway_strstr_safety_wit_5 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition twoway_strstr_safety_wit_6 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ) <= 31) ” 
  &&  “ (0 <= ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) )) ”
) \/
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ) <= 31) ” 
  &&  “ (0 <= ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) )) ”
).

Definition twoway_strstr_safety_wit_6_split_goal_1 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ) <= 31) ”
.

Definition twoway_strstr_safety_wit_6_split_goal_2 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (0 <= ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) )) ”
.

Definition twoway_strstr_safety_wit_7 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ ((8 * 4 ) <> 0) ”
.

Definition twoway_strstr_safety_wit_8 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ ((8 * 4 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (8 * 4 )) ”
.

Definition twoway_strstr_safety_wit_9 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ ((8 * 4 ) <> 0) ”
.

Definition twoway_strstr_safety_wit_10 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ ((8 * 4 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (8 * 4 )) ”
.

Definition twoway_strstr_safety_wit_11 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (8 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 8) ”
.

Definition twoway_strstr_safety_wit_12 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition twoway_strstr_safety_wit_13 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_14 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (8 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 8) ”
.

Definition twoway_strstr_safety_wit_15 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition twoway_strstr_safety_wit_16 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 (replace_Znth (((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) )) ((Z.lor (Znth ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32)))) (bs)) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_17 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh: (@list Z)) (bs: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (hs) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (0 <= l)) (PreH10 : (l <= (Zlength (ns)))) (PreH11 : (l <= (Zlength (hs)))) (PreH12 : ((Zlength (bs)) = 8)) (PreH13 : ((Zlength (sh)) = 256)) (PreH14 : (Prepared ns l bs sh )) (PreH15 : (nonzero_bytes hs )) (PreH16 : (nonzero_bytes ns )) (PreH17 : (5 <= (Zlength (ns)))) (PreH18 : (4 <= (Zlength (hs)))) (PreH19 : ((Zlength (ns)) <= UINT_MAX)) (PreH20 : ((Zlength (hs)) <= UINT_MAX)) (PreH21 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ False ”
.

Definition twoway_strstr_safety_wit_18 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh: (@list Z)) (bs: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (0 <= l)) (PreH9 : (l <= (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : ((Zlength (bs)) = 8)) (PreH12 : ((Zlength (sh)) = 256)) (PreH13 : (Prepared ns l bs sh )) (PreH14 : (nonzero_bytes hs )) (PreH15 : (nonzero_bytes ns )) (PreH16 : (5 <= (Zlength (ns)))) (PreH17 : (4 <= (Zlength (hs)))) (PreH18 : ((Zlength (ns)) <= UINT_MAX)) (PreH19 : ((Zlength (hs)) <= UINT_MAX)) (PreH20 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ False ”
.

Definition twoway_strstr_safety_wit_19 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh: (@list Z)) (bs: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (hs) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (0 <= l)) (PreH10 : (l <= (Zlength (ns)))) (PreH11 : (l <= (Zlength (hs)))) (PreH12 : ((Zlength (bs)) = 8)) (PreH13 : ((Zlength (sh)) = 256)) (PreH14 : (Prepared ns l bs sh )) (PreH15 : (nonzero_bytes hs )) (PreH16 : (nonzero_bytes ns )) (PreH17 : (5 <= (Zlength (ns)))) (PreH18 : (4 <= (Zlength (hs)))) (PreH19 : ((Zlength (ns)) <= UINT_MAX)) (PreH20 : ((Zlength (hs)) <= UINT_MAX)) (PreH21 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition twoway_strstr_safety_wit_20 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (l <= (Zlength (hs)))) (PreH10 : (Prepared ns l bs sh )) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition twoway_strstr_safety_wit_21 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (l <= (Zlength (hs)))) (PreH10 : (Prepared ns l bs sh )) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_22 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (l <= (Zlength (hs)))) (PreH10 : (Prepared ns l bs sh )) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |-> (unsigned_last_nbits ((-1)) (32)))
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition twoway_strstr_safety_wit_23 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (l <= (Zlength (hs)))) (PreH10 : (Prepared ns l bs sh )) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |-> (unsigned_last_nbits ((-1)) (32)))
  **  ((( &( "jp" ) )) # UInt  |-> 0)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_24 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (l <= (Zlength (hs)))) (PreH10 : (Prepared ns l bs sh )) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |-> (unsigned_last_nbits ((-1)) (32)))
  **  ((( &( "jp" ) )) # UInt  |-> 0)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p" ) )) # UInt  |-> 1)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_25 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : (k = p)) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_2 sh_2 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l_2)
  **  ((( &( "ip" ) )) # UInt  |-> ip)
  **  ((( &( "jp" ) )) # UInt  |-> (jp + p ))
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_26 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) > (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_2 sh_2 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l_2)
  **  ((( &( "ip" ) )) # UInt  |-> ip)
  **  ((( &( "jp" ) )) # UInt  |-> (jp + k ))
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_27 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_2 sh_2 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l_2)
  **  ((( &( "ip" ) )) # UInt  |-> jp)
  **  ((( &( "jp" ) )) # UInt  |-> (jp + 1 ))
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_28 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_2 sh_2 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l_2)
  **  ((( &( "ip" ) )) # UInt  |-> jp)
  **  ((( &( "jp" ) )) # UInt  |-> (jp + 1 ))
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  ((( &( "p" ) )) # UInt  |-> 1)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ms" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_29 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (l <= (Zlength (hs)))) (PreH9 : (Prepared ns l bs sh )) (PreH10 : (Suffix ns 1 ip p )) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ip" ) )) # UInt  |-> ip)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |-> ip)
  **  ((( &( "p0" ) )) # UInt  |-> p)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition twoway_strstr_safety_wit_30 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (l <= (Zlength (hs)))) (PreH9 : (Prepared ns l bs sh )) (PreH10 : (Suffix ns 1 ip p )) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ip" ) )) # UInt  |-> ip)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |-> ip)
  **  ((( &( "p0" ) )) # UInt  |-> p)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_31 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (l <= (Zlength (hs)))) (PreH9 : (Prepared ns l bs sh )) (PreH10 : (Suffix ns 1 ip p )) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ip" ) )) # UInt  |-> (unsigned_last_nbits ((-1)) (32)))
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |-> ip)
  **  ((( &( "p0" ) )) # UInt  |-> p)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition twoway_strstr_safety_wit_32 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (l <= (Zlength (hs)))) (PreH9 : (Prepared ns l bs sh )) (PreH10 : (Suffix ns 1 ip p )) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ip" ) )) # UInt  |-> (unsigned_last_nbits ((-1)) (32)))
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "jp" ) )) # UInt  |-> 0)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |-> ip)
  **  ((( &( "p0" ) )) # UInt  |-> p)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_33 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (l <= (Zlength (hs)))) (PreH9 : (Prepared ns l bs sh )) (PreH10 : (Suffix ns 1 ip p )) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "p" ) )) # UInt  |-> 1)
  **  ((( &( "ip" ) )) # UInt  |-> (unsigned_last_nbits ((-1)) (32)))
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "jp" ) )) # UInt  |-> 0)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "ms" ) )) # UInt  |-> ip)
  **  ((( &( "p0" ) )) # UInt  |-> p)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_34 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : (k = p_2)) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_2 sh_2 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l_2)
  **  ((( &( "ip" ) )) # UInt  |-> ip_2)
  **  ((( &( "jp" ) )) # UInt  |-> (jp + p_2 ))
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  ((( &( "p" ) )) # UInt  |-> p_2)
  **  ((( &( "p0" ) )) # UInt  |-> p0)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_35 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) < (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_2 sh_2 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l_2)
  **  ((( &( "ip" ) )) # UInt  |-> ip_2)
  **  ((( &( "jp" ) )) # UInt  |-> (jp + k ))
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  ((( &( "p" ) )) # UInt  |-> p_2)
  **  ((( &( "p0" ) )) # UInt  |-> p0)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_36 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) >= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_2 sh_2 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l_2)
  **  ((( &( "ip" ) )) # UInt  |-> jp)
  **  ((( &( "jp" ) )) # UInt  |-> (jp + 1 ))
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  ((( &( "p" ) )) # UInt  |-> p_2)
  **  ((( &( "p0" ) )) # UInt  |-> p0)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_37 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) >= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_2 sh_2 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l_2)
  **  ((( &( "ip" ) )) # UInt  |-> jp)
  **  ((( &( "jp" ) )) # UInt  |-> (jp + 1 ))
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  ((( &( "p" ) )) # UInt  |-> 1)
  **  ((( &( "p0" ) )) # UInt  |-> p0)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_38 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((jp + k ) >= l_2)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l_2 = (Zlength (ns)))) (PreH9 : (l_2 <= (Zlength (hs)))) (PreH10 : (0 <= ip_2)) (PreH11 : (ip_2 <= UINT_MAX)) (PreH12 : ((-1) <= (Idx (ip_2)))) (PreH13 : ((Idx (ip_2)) < jp)) (PreH14 : (0 <= jp)) (PreH15 : (1 <= k)) (PreH16 : (k <= p_2)) (PreH17 : ((jp + k ) <= l_2)) (PreH18 : (p_2 <= l_2)) (PreH19 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH20 : (0 <= ((Idx (ip_2)) + k ))) (PreH21 : (((Idx (ip_2)) + k ) < l_2)) (PreH22 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH23 : (Prepared ns l_2 bs_2 sh_2 )) (PreH24 : (Suffix ns 1 ms p0 )) (PreH25 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH26 : (nonzero_bytes hs )) (PreH27 : (nonzero_bytes ns )) (PreH28 : (5 <= (Zlength (ns)))) (PreH29 : (4 <= (Zlength (hs)))) (PreH30 : ((Zlength (ns)) <= UINT_MAX)) (PreH31 : ((Zlength (hs)) <= UINT_MAX)) (PreH32 : (l = (Zlength (ns)))) (PreH33 : (l <= (Zlength (hs)))) (PreH34 : (Prepared ns l bs sh )) (PreH35 : (Suffix ns 1 ip p )) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l_2)
  **  ((( &( "ip" ) )) # UInt  |-> ip_2)
  **  ((( &( "jp" ) )) # UInt  |-> jp)
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  ((( &( "p" ) )) # UInt  |-> p_2)
  **  ((( &( "p0" ) )) # UInt  |-> p0)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "mem" ) )) # UInt  |-> p_2)
  **  ((( &( "mem0" ) )) # UInt  |-> ms)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_39 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((jp + k ) >= l_2)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l_2 = (Zlength (ns)))) (PreH9 : (l_2 <= (Zlength (hs)))) (PreH10 : (0 <= ip_2)) (PreH11 : (ip_2 <= UINT_MAX)) (PreH12 : ((-1) <= (Idx (ip_2)))) (PreH13 : ((Idx (ip_2)) < jp)) (PreH14 : (0 <= jp)) (PreH15 : (1 <= k)) (PreH16 : (k <= p_2)) (PreH17 : ((jp + k ) <= l_2)) (PreH18 : (p_2 <= l_2)) (PreH19 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH20 : (0 <= ((Idx (ip_2)) + k ))) (PreH21 : (((Idx (ip_2)) + k ) < l_2)) (PreH22 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH23 : (Prepared ns l_2 bs_2 sh_2 )) (PreH24 : (Suffix ns 1 ms p0 )) (PreH25 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH26 : (nonzero_bytes hs )) (PreH27 : (nonzero_bytes ns )) (PreH28 : (5 <= (Zlength (ns)))) (PreH29 : (4 <= (Zlength (hs)))) (PreH30 : ((Zlength (ns)) <= UINT_MAX)) (PreH31 : ((Zlength (hs)) <= UINT_MAX)) (PreH32 : (l = (Zlength (ns)))) (PreH33 : (l <= (Zlength (hs)))) (PreH34 : (Prepared ns l bs sh )) (PreH35 : (Suffix ns 1 ip p )) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l_2)
  **  ((( &( "ip" ) )) # UInt  |-> ip_2)
  **  ((( &( "jp" ) )) # UInt  |-> jp)
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  ((( &( "p" ) )) # UInt  |-> p_2)
  **  ((( &( "p0" ) )) # UInt  |-> p0)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "mem" ) )) # UInt  |-> p_2)
  **  ((( &( "mem0" ) )) # UInt  |-> ms)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_40 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ms: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (l <= (Zlength (hs)))) (PreH9 : (Prepared ns l bs sh )) (PreH10 : (Candidate ns ms p )) (PreH11 : (0 <= (Cut (ms)))) (PreH12 : ((Cut (ms)) < l)) (PreH13 : (1 <= p)) (PreH14 : ((p + (Cut (ms)) ) <= l)) (PreH15 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_41 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ms: Z) (off: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off * sizeof(UCHAR))))) (PreH3 : (0 <= off)) (PreH4 : ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 ))) (PreH5 : ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) <> (sublist (off) ((off + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z))))))))) (PreH6 : (nonzero_bytes hs )) (PreH7 : (nonzero_bytes ns )) (PreH8 : (5 <= (Zlength (ns)))) (PreH9 : (4 <= (Zlength (hs)))) (PreH10 : ((Zlength (ns)) <= UINT_MAX)) (PreH11 : ((Zlength (hs)) <= UINT_MAX)) (PreH12 : (l = (Zlength (ns)))) (PreH13 : (l <= (Zlength (hs)))) (PreH14 : (Prepared ns l bs sh )) (PreH15 : (Candidate ns ms p )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : ((p + (Cut (ms)) ) <= l)) (PreH20 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH21 : (retval = 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ False ”
.

Definition twoway_strstr_safety_wit_42 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ms: Z) (off: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off * sizeof(UCHAR))))) (PreH3 : (0 <= off)) (PreH4 : ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 ))) (PreH5 : ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) = (sublist (off) ((off + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z))))))))) (PreH6 : (nonzero_bytes hs )) (PreH7 : (nonzero_bytes ns )) (PreH8 : (5 <= (Zlength (ns)))) (PreH9 : (4 <= (Zlength (hs)))) (PreH10 : ((Zlength (ns)) <= UINT_MAX)) (PreH11 : ((Zlength (hs)) <= UINT_MAX)) (PreH12 : (l = (Zlength (ns)))) (PreH13 : (l <= (Zlength (hs)))) (PreH14 : (Prepared ns l bs sh )) (PreH15 : (Candidate ns ms p )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : ((p + (Cut (ms)) ) <= l)) (PreH20 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH21 : (retval <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ False ”
.

Definition twoway_strstr_safety_wit_43 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ms: Z) (off: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off * sizeof(UCHAR))))) (PreH3 : (0 <= off)) (PreH4 : ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 ))) (PreH5 : ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) <> (sublist (off) ((off + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z))))))))) (PreH6 : (nonzero_bytes hs )) (PreH7 : (nonzero_bytes ns )) (PreH8 : (5 <= (Zlength (ns)))) (PreH9 : (4 <= (Zlength (hs)))) (PreH10 : ((Zlength (ns)) <= UINT_MAX)) (PreH11 : ((Zlength (hs)) <= UINT_MAX)) (PreH12 : (l = (Zlength (ns)))) (PreH13 : (l <= (Zlength (hs)))) (PreH14 : (Prepared ns l bs sh )) (PreH15 : (Candidate ns ms p )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : ((p + (Cut (ms)) ) <= l)) (PreH20 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH21 : (retval <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition twoway_strstr_safety_wit_44 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ms: Z) (off: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off * sizeof(UCHAR))))) (PreH3 : (0 <= off)) (PreH4 : ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 ))) (PreH5 : ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) <> (sublist (off) ((off + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z))))))))) (PreH6 : (nonzero_bytes hs )) (PreH7 : (nonzero_bytes ns )) (PreH8 : (5 <= (Zlength (ns)))) (PreH9 : (4 <= (Zlength (hs)))) (PreH10 : ((Zlength (ns)) <= UINT_MAX)) (PreH11 : ((Zlength (hs)) <= UINT_MAX)) (PreH12 : (l = (Zlength (ns)))) (PreH13 : (l <= (Zlength (hs)))) (PreH14 : (Prepared ns l bs sh )) (PreH15 : (Candidate ns ms p )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : ((p + (Cut (ms)) ) <= l)) (PreH20 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH21 : (retval <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |-> 0)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_45 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ms: Z) (off: Z) (retval: Z) (PreH1 : (ms <= (unsigned_last_nbits (((unsigned_last_nbits ((l - ms )) (32)) - 1 )) (32)))) (PreH2 : (retval <> 0)) (PreH3 : ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off * sizeof(UCHAR))))) (PreH4 : (0 <= off)) (PreH5 : ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 ))) (PreH6 : ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) <> (sublist (off) ((off + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z))))))))) (PreH7 : (nonzero_bytes hs )) (PreH8 : (nonzero_bytes ns )) (PreH9 : (5 <= (Zlength (ns)))) (PreH10 : (4 <= (Zlength (hs)))) (PreH11 : ((Zlength (ns)) <= UINT_MAX)) (PreH12 : ((Zlength (hs)) <= UINT_MAX)) (PreH13 : (l = (Zlength (ns)))) (PreH14 : (l <= (Zlength (hs)))) (PreH15 : (Prepared ns l bs sh )) (PreH16 : (Candidate ns ms p )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : ((p + (Cut (ms)) ) <= l)) (PreH21 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH22 : (retval <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |-> 0)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_46 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ms: Z) (off: Z) (retval: Z) (PreH1 : (ms > (unsigned_last_nbits (((unsigned_last_nbits ((l - ms )) (32)) - 1 )) (32)))) (PreH2 : (retval <> 0)) (PreH3 : ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off * sizeof(UCHAR))))) (PreH4 : (0 <= off)) (PreH5 : ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 ))) (PreH6 : ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) <> (sublist (off) ((off + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z))))))))) (PreH7 : (nonzero_bytes hs )) (PreH8 : (nonzero_bytes ns )) (PreH9 : (5 <= (Zlength (ns)))) (PreH10 : (4 <= (Zlength (hs)))) (PreH11 : ((Zlength (ns)) <= UINT_MAX)) (PreH12 : ((Zlength (hs)) <= UINT_MAX)) (PreH13 : (l = (Zlength (ns)))) (PreH14 : (l <= (Zlength (hs)))) (PreH15 : (Prepared ns l bs sh )) (PreH16 : (Candidate ns ms p )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : ((p + (Cut (ms)) ) <= l)) (PreH21 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH22 : (retval <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |-> 0)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_47 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ms: Z) (off: Z) (retval: Z) (PreH1 : (ms <= (unsigned_last_nbits (((unsigned_last_nbits ((l - ms )) (32)) - 1 )) (32)))) (PreH2 : (retval <> 0)) (PreH3 : ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off * sizeof(UCHAR))))) (PreH4 : (0 <= off)) (PreH5 : ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 ))) (PreH6 : ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) <> (sublist (off) ((off + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z))))))))) (PreH7 : (nonzero_bytes hs )) (PreH8 : (nonzero_bytes ns )) (PreH9 : (5 <= (Zlength (ns)))) (PreH10 : (4 <= (Zlength (hs)))) (PreH11 : ((Zlength (ns)) <= UINT_MAX)) (PreH12 : ((Zlength (hs)) <= UINT_MAX)) (PreH13 : (l = (Zlength (ns)))) (PreH14 : (l <= (Zlength (hs)))) (PreH15 : (Prepared ns l bs sh )) (PreH16 : (Candidate ns ms p )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : ((p + (Cut (ms)) ) <= l)) (PreH21 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH22 : (retval <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |-> 0)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_48 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ms: Z) (off: Z) (retval: Z) (PreH1 : (ms > (unsigned_last_nbits (((unsigned_last_nbits ((l - ms )) (32)) - 1 )) (32)))) (PreH2 : (retval <> 0)) (PreH3 : ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off * sizeof(UCHAR))))) (PreH4 : (0 <= off)) (PreH5 : ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 ))) (PreH6 : ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) <> (sublist (off) ((off + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z))))))))) (PreH7 : (nonzero_bytes hs )) (PreH8 : (nonzero_bytes ns )) (PreH9 : (5 <= (Zlength (ns)))) (PreH10 : (4 <= (Zlength (hs)))) (PreH11 : ((Zlength (ns)) <= UINT_MAX)) (PreH12 : ((Zlength (hs)) <= UINT_MAX)) (PreH13 : (l = (Zlength (ns)))) (PreH14 : (l <= (Zlength (hs)))) (PreH15 : (Prepared ns l bs sh )) (PreH16 : (Candidate ns ms p )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : ((p + (Cut (ms)) ) <= l)) (PreH21 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH22 : (retval <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "p" ) )) # UInt  |-> (unsigned_last_nbits ((ms + 1 )) (32)))
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |-> 0)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition twoway_strstr_safety_wit_49 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ms: Z) (off: Z) (retval: Z) (PreH1 : (ms <= (unsigned_last_nbits (((unsigned_last_nbits ((l - ms )) (32)) - 1 )) (32)))) (PreH2 : (retval <> 0)) (PreH3 : ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off * sizeof(UCHAR))))) (PreH4 : (0 <= off)) (PreH5 : ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 ))) (PreH6 : ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) <> (sublist (off) ((off + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z))))))))) (PreH7 : (nonzero_bytes hs )) (PreH8 : (nonzero_bytes ns )) (PreH9 : (5 <= (Zlength (ns)))) (PreH10 : (4 <= (Zlength (hs)))) (PreH11 : ((Zlength (ns)) <= UINT_MAX)) (PreH12 : ((Zlength (hs)) <= UINT_MAX)) (PreH13 : (l = (Zlength (ns)))) (PreH14 : (l <= (Zlength (hs)))) (PreH15 : (Prepared ns l bs sh )) (PreH16 : (Candidate ns ms p )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : ((p + (Cut (ms)) ) <= l)) (PreH21 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH22 : (retval <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "p" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((l - ms )) (32)) - 1 )) (32)) + 1 )) (32)))
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |-> 0)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition twoway_strstr_safety_wit_50 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ms: Z) (off: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off * sizeof(UCHAR))))) (PreH3 : (0 <= off)) (PreH4 : ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 ))) (PreH5 : ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) = (sublist (off) ((off + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z))))))))) (PreH6 : (nonzero_bytes hs )) (PreH7 : (nonzero_bytes ns )) (PreH8 : (5 <= (Zlength (ns)))) (PreH9 : (4 <= (Zlength (hs)))) (PreH10 : ((Zlength (ns)) <= UINT_MAX)) (PreH11 : ((Zlength (hs)) <= UINT_MAX)) (PreH12 : (l = (Zlength (ns)))) (PreH13 : (l <= (Zlength (hs)))) (PreH14 : (Prepared ns l bs sh )) (PreH15 : (Candidate ns ms p )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : ((p + (Cut (ms)) ) <= l)) (PreH20 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH21 : (retval = 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |-> (l - p ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition twoway_strstr_safety_wit_51 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_52 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : ((unsigned_last_nbits (((z - h ) ÷ sizeof(UCHAR) )) (32)) < l)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off)) (PreH11 : (off <= ending)) (PreH12 : (ending <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off )) (PreH27 : (EqRange hs ns off 0 mem )) (PreH28 : ((Zlength (bs)) = 8)) (PreH29 : ((Zlength (sh)) = 256)) (PreH30 : (Prepared ns l bs sh )) ,
  ((( &( "grow" ) )) # UInt  |->_)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (63 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 63) ”
.

Definition twoway_strstr_safety_wit_53 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (grow: Z) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : (grow = (Grow (l)))) (PreH31 : (nonzero_bytes (sublist (ending) ((Zlength (hs))) (hs)) )) (PreH32 : ((Zlength ((sublist (ending) ((Zlength (hs))) (hs)))) = ((Zlength (hs)) - ending ))) ,
  ((( &( "z2" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  ((( &( "grow" ) )) # UInt  |-> grow)
  **  (UCharArray.full h_pre ending (sublist (0) (ending) (hs)) )
  **  (UCharArray.full z ((Zlength ((sublist (ending) ((Zlength (hs))) (hs)))) + 1 ) (app ((sublist (ending) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition twoway_strstr_safety_wit_54 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (grow: Z) (z2: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : (grow = (Grow (l)))) (PreH31 : (z2 = 0)) (PreH32 : (grow <= ((Zlength (hs)) - ending ))) (PreH33 : (z2 <> 0)) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  ((( &( "grow" ) )) # UInt  |-> grow)
  **  ((( &( "z2" ) )) # Ptr  |-> z2)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ False ”
.

Definition twoway_strstr_safety_wit_55 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (grow: Z) (z2: Z) (PreH1 : ((unsigned_last_nbits (((z2 - h ) ÷ sizeof(UCHAR) )) (32)) < l)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off)) (PreH11 : (off <= ending)) (PreH12 : (ending <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off )) (PreH27 : (EqRange hs ns off 0 mem )) (PreH28 : ((Zlength (bs)) = 8)) (PreH29 : ((Zlength (sh)) = 256)) (PreH30 : (Prepared ns l bs sh )) (PreH31 : (grow = (Grow (l)))) (PreH32 : (z2 = (h_pre + ((Zlength (hs)) * sizeof(UCHAR))))) (PreH33 : (((Zlength (hs)) - ending ) < grow)) (PreH34 : (z2 <> 0)) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z2)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  ((( &( "grow" ) )) # UInt  |-> grow)
  **  ((( &( "z2" ) )) # Ptr  |-> z2)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition twoway_strstr_safety_wit_56 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) ,
  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ) <= 31) ” 
  &&  “ (0 <= ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) )) ”
) \/
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) ,
  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ) <= 31) ” 
  &&  “ (0 <= ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) )) ”
).

Definition twoway_strstr_safety_wit_56_split_goal_1 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) ,
  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ) <= 31) ”
.

Definition twoway_strstr_safety_wit_56_split_goal_2 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) ,
  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (0 <= ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) )) ”
.

Definition twoway_strstr_safety_wit_57 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) ,
  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ ((8 * 4 ) <> 0) ”
.

Definition twoway_strstr_safety_wit_58 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) ,
  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ ((8 * 4 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (8 * 4 )) ”
.

Definition twoway_strstr_safety_wit_59 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) ,
  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ ((8 * 4 ) <> 0) ”
.

Definition twoway_strstr_safety_wit_60 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) ,
  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ ((8 * 4 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (8 * 4 )) ”
.

Definition twoway_strstr_safety_wit_61 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_62 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) ,
  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (8 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 8) ”
.

Definition twoway_strstr_safety_wit_63 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) ,
  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition twoway_strstr_safety_wit_64 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) ,
  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_65 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) ,
  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_66 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) ,
  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (8 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 8) ”
.

Definition twoway_strstr_safety_wit_67 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) ,
  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition twoway_strstr_safety_wit_68 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH35 : ((Z.land (Znth ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32))) <> 0)) ,
  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_69 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh 0) )) (32)) < mem)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off)) (PreH11 : (off <= ending)) (PreH12 : (ending <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off )) (PreH27 : (EqRange hs ns off 0 mem )) (PreH28 : ((Zlength (bs)) = 8)) (PreH29 : ((Zlength (sh)) = 256)) (PreH30 : (Prepared ns l bs sh )) (PreH31 : ((off + l ) <= ending)) (PreH32 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH33 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH34 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH35 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH36 : ((Z.land (Znth ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32))) <> 0)) (PreH37 : ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh 0) )) (32)) <> 0)) ,
  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> (h + (mem * sizeof(UCHAR))))
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |-> mem)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition twoway_strstr_safety_wit_70 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh 0) )) (32)) >= mem)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off)) (PreH11 : (off <= ending)) (PreH12 : (ending <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off )) (PreH27 : (EqRange hs ns off 0 mem )) (PreH28 : ((Zlength (bs)) = 8)) (PreH29 : ((Zlength (sh)) = 256)) (PreH30 : (Prepared ns l bs sh )) (PreH31 : ((off + l ) <= ending)) (PreH32 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH33 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH34 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH35 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH36 : ((Z.land (Znth ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32))) <> 0)) (PreH37 : ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh 0) )) (32)) <> 0)) ,
  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> (h + ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh 0) )) (32)) * sizeof(UCHAR))))
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |-> (unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh 0) )) (32)))
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition twoway_strstr_safety_wit_71 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH35 : ((Z.land (Znth ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32))) = 0)) ,
  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> (h + (l * sizeof(UCHAR))))
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition twoway_strstr_safety_wit_72 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH35 : ((Z.land (Znth ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32))) <> 0)) (PreH36 : ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh 0) )) (32)) = 0)) ,
  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |-> (unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh 0) )) (32)))
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_73 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : ((unsigned_last_nbits ((ms + 1 )) (32)) > mem)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off)) (PreH11 : (off <= ending)) (PreH12 : (ending <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off )) (PreH27 : (EqRange hs ns off 0 mem )) (PreH28 : ((Zlength (bs)) = 8)) (PreH29 : ((Zlength (sh)) = 256)) (PreH30 : (Prepared ns l bs sh )) (PreH31 : ((off + l ) <= ending)) (PreH32 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH33 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH34 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH35 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH36 : ((Z.land (Znth ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32))) <> 0)) (PreH37 : ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh 0) )) (32)) = 0)) ,
  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |-> (unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh 0) )) (32)))
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_74 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth k (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (5 <= l)) (PreH11 : (0 <= off)) (PreH12 : (off <= ending)) (PreH13 : (ending <= (Zlength (hs)))) (PreH14 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH15 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH16 : (Plan ns ms p mem0 )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : (p <= l)) (PreH21 : (0 <= mem0)) (PreH22 : (mem0 < l)) (PreH23 : (0 <= mem)) (PreH24 : (mem <= mem0)) (PreH25 : (Memory mem mem0 )) (PreH26 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH27 : (NoEarlier hs ns off )) (PreH28 : (EqRange hs ns off 0 mem )) (PreH29 : ((Zlength (bs)) = 8)) (PreH30 : ((Zlength (sh)) = 256)) (PreH31 : (Prepared ns l bs sh )) (PreH32 : ((off + l ) <= ending)) (PreH33 : (0 <= k)) (PreH34 : (k <= l)) (PreH35 : ((Cut (ms)) <= k)) (PreH36 : (mem <= k)) (PreH37 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k )) (PreH38 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ False ”
.

Definition twoway_strstr_safety_wit_75 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off)) (PreH11 : (off <= ending)) (PreH12 : (ending <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off )) (PreH27 : (EqRange hs ns off 0 mem )) (PreH28 : ((Zlength (bs)) = 8)) (PreH29 : ((Zlength (sh)) = 256)) (PreH30 : (Prepared ns l bs sh )) (PreH31 : ((off + l ) <= ending)) (PreH32 : (0 <= k)) (PreH33 : (k <= l)) (PreH34 : ((Cut (ms)) <= k)) (PreH35 : (mem <= k)) (PreH36 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k )) (PreH37 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ False ”
.

Definition twoway_strstr_safety_wit_76 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth k (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (5 <= l)) (PreH11 : (0 <= off)) (PreH12 : (off <= ending)) (PreH13 : (ending <= (Zlength (hs)))) (PreH14 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH15 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH16 : (Plan ns ms p mem0 )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : (p <= l)) (PreH21 : (0 <= mem0)) (PreH22 : (mem0 < l)) (PreH23 : (0 <= mem)) (PreH24 : (mem <= mem0)) (PreH25 : (Memory mem mem0 )) (PreH26 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH27 : (NoEarlier hs ns off )) (PreH28 : (EqRange hs ns off 0 mem )) (PreH29 : ((Zlength (bs)) = 8)) (PreH30 : ((Zlength (sh)) = 256)) (PreH31 : (Prepared ns l bs sh )) (PreH32 : ((off + l ) <= ending)) (PreH33 : (0 <= k)) (PreH34 : (k <= l)) (PreH35 : ((Cut (ms)) <= k)) (PreH36 : (mem <= k)) (PreH37 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k )) (PreH38 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> (h + ((unsigned_last_nbits ((k - ms )) (32)) * sizeof(UCHAR))))
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition twoway_strstr_safety_wit_77 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off)) (PreH11 : (off <= ending)) (PreH12 : (ending <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off )) (PreH27 : (EqRange hs ns off 0 mem )) (PreH28 : ((Zlength (bs)) = 8)) (PreH29 : ((Zlength (sh)) = 256)) (PreH30 : (Prepared ns l bs sh )) (PreH31 : ((off + l ) <= ending)) (PreH32 : (0 <= k)) (PreH33 : (k <= l)) (PreH34 : ((Cut (ms)) <= k)) (PreH35 : (mem <= k)) (PreH36 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k )) (PreH37 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_78 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : (k > mem)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off)) (PreH11 : (off <= ending)) (PreH12 : (ending <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off )) (PreH27 : (EqRange hs ns off 0 mem )) (PreH28 : ((Zlength (bs)) = 8)) (PreH29 : ((Zlength (sh)) = 256)) (PreH30 : (Prepared ns l bs sh )) (PreH31 : ((off + l ) <= ending)) (PreH32 : (0 <= k)) (PreH33 : (k <= (Cut (ms)))) (PreH34 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) l )) (PreH35 : (EqRange hs ns off k (Cut (ms)) )) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_79 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : (k > mem)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off)) (PreH11 : (off <= ending)) (PreH12 : (ending <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off )) (PreH27 : (EqRange hs ns off 0 mem )) (PreH28 : ((Zlength (bs)) = 8)) (PreH29 : ((Zlength (sh)) = 256)) (PreH30 : (Prepared ns l bs sh )) (PreH31 : ((off + l ) <= ending)) (PreH32 : (0 <= k)) (PreH33 : (k <= (Cut (ms)))) (PreH34 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) l )) (PreH35 : (EqRange hs ns off k (Cut (ms)) )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition twoway_strstr_safety_wit_80 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : (k > mem)) (PreH2 : (k <= mem)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (5 <= l)) (PreH11 : (0 <= off)) (PreH12 : (off <= ending)) (PreH13 : (ending <= (Zlength (hs)))) (PreH14 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH15 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH16 : (Plan ns ms p mem0 )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : (p <= l)) (PreH21 : (0 <= mem0)) (PreH22 : (mem0 < l)) (PreH23 : (0 <= mem)) (PreH24 : (mem <= mem0)) (PreH25 : (Memory mem mem0 )) (PreH26 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH27 : (NoEarlier hs ns off )) (PreH28 : (EqRange hs ns off 0 mem )) (PreH29 : ((Zlength (bs)) = 8)) (PreH30 : ((Zlength (sh)) = 256)) (PreH31 : (Prepared ns l bs sh )) (PreH32 : ((off + l ) <= ending)) (PreH33 : (0 <= k)) (PreH34 : (k <= (Cut (ms)))) (PreH35 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) l )) (PreH36 : (EqRange hs ns off k (Cut (ms)) )) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ False ”
.

Definition twoway_strstr_safety_wit_81 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : (k <= mem)) (PreH2 : ((Znth (k - 1 ) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (k - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0))) (PreH3 : (k > mem)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l = (Zlength (ns)))) (PreH11 : (5 <= l)) (PreH12 : (0 <= off)) (PreH13 : (off <= ending)) (PreH14 : (ending <= (Zlength (hs)))) (PreH15 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH16 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH17 : (Plan ns ms p mem0 )) (PreH18 : (0 <= (Cut (ms)))) (PreH19 : ((Cut (ms)) < l)) (PreH20 : (1 <= p)) (PreH21 : (p <= l)) (PreH22 : (0 <= mem0)) (PreH23 : (mem0 < l)) (PreH24 : (0 <= mem)) (PreH25 : (mem <= mem0)) (PreH26 : (Memory mem mem0 )) (PreH27 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH28 : (NoEarlier hs ns off )) (PreH29 : (EqRange hs ns off 0 mem )) (PreH30 : ((Zlength (bs)) = 8)) (PreH31 : ((Zlength (sh)) = 256)) (PreH32 : (Prepared ns l bs sh )) (PreH33 : ((off + l ) <= ending)) (PreH34 : (0 <= k)) (PreH35 : (k <= (Cut (ms)))) (PreH36 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) l )) (PreH37 : (EqRange hs ns off k (Cut (ms)) )) ,
  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ False ”
.

Definition twoway_strstr_entail_wit_1 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) ,
  (UIntArray.full ( &( "shift" ) ) 256 (repeat_Z (0) (256)) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 (repeat_Z (0) (8)) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
|--
  EX (sh: (@list Z))  (bs: (@list Z)) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (Zlength (ns))) ” 
  &&  “ (0 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns 0 bs sh ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
) \/
(
forall (ns: (@list Z)) (hs: (@list Z)) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) ,
  TT && emp 
|--
  “ (Prepared ns 0 (repeat_Z (0) (8)) (repeat_Z (0) (256)) ) ” 
  &&  “ ((Zlength ((repeat_Z (0) (256)))) = 256) ” 
  &&  “ ((Zlength ((repeat_Z (0) (8)))) = 8) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_1_split_goal_1 := 
forall (ns: (@list Z)) (hs: (@list Z)) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) ,
  (Prepared ns 0 (repeat_Z (0) (8)) (repeat_Z (0) (256)) )
.

Definition twoway_strstr_entail_wit_1_split_goal_2 := 
forall (ns: (@list Z)) (hs: (@list Z)) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) ,
  ((Zlength ((repeat_Z (0) (256)))) = 256)
.

Definition twoway_strstr_entail_wit_1_split_goal_3 := 
forall (ns: (@list Z)) (hs: (@list Z)) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) ,
  ((Zlength ((repeat_Z (0) (8)))) = 8)
.

Definition twoway_strstr_entail_wit_2 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh_2: (@list Z)) (bs_2: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (hs) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH2 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (0 <= l)) (PreH10 : (l <= (Zlength (ns)))) (PreH11 : (l <= (Zlength (hs)))) (PreH12 : ((Zlength (bs_2)) = 8)) (PreH13 : ((Zlength (sh_2)) = 256)) (PreH14 : (Prepared ns l bs_2 sh_2 )) (PreH15 : (nonzero_bytes hs )) (PreH16 : (nonzero_bytes ns )) (PreH17 : (5 <= (Zlength (ns)))) (PreH18 : (4 <= (Zlength (hs)))) (PreH19 : ((Zlength (ns)) <= UINT_MAX)) (PreH20 : ((Zlength (hs)) <= UINT_MAX)) ,
  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  EX (sh: (@list Z))  (bs: (@list Z)) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (0 <= l) ” 
  &&  “ (l < (Zlength (ns))) ” 
  &&  “ (l < (Zlength (hs))) ” 
  &&  “ (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
) \/
(
forall (ns: (@list Z)) (hs: (@list Z)) (sh_2: (@list Z)) (bs_2: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (hs) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH2 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (0 <= l)) (PreH10 : (l <= (Zlength (ns)))) (PreH11 : (l <= (Zlength (hs)))) (PreH12 : ((Zlength (bs_2)) = 8)) (PreH13 : ((Zlength (sh_2)) = 256)) (PreH14 : (Prepared ns l bs_2 sh_2 )) (PreH15 : (nonzero_bytes hs )) (PreH16 : (nonzero_bytes ns )) (PreH17 : (5 <= (Zlength (ns)))) (PreH18 : (4 <= (Zlength (hs)))) (PreH19 : ((Zlength (ns)) <= UINT_MAX)) (PreH20 : ((Zlength (hs)) <= UINT_MAX)) ,
  TT && emp 
|--
  “ (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ” 
  &&  “ (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ (l < (Zlength (hs))) ” 
  &&  “ (l < (Zlength (ns))) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_2_split_goal_1 := 
forall (ns: (@list Z)) (hs: (@list Z)) (sh_2: (@list Z)) (bs_2: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (hs) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH2 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (0 <= l)) (PreH10 : (l <= (Zlength (ns)))) (PreH11 : (l <= (Zlength (hs)))) (PreH12 : ((Zlength (bs_2)) = 8)) (PreH13 : ((Zlength (sh_2)) = 256)) (PreH14 : (Prepared ns l bs_2 sh_2 )) (PreH15 : (nonzero_bytes hs )) (PreH16 : (nonzero_bytes ns )) (PreH17 : (5 <= (Zlength (ns)))) (PreH18 : (4 <= (Zlength (hs)))) (PreH19 : ((Zlength (ns)) <= UINT_MAX)) (PreH20 : ((Zlength (hs)) <= UINT_MAX)) ,
  (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)
.

Definition twoway_strstr_entail_wit_2_split_goal_2 := 
forall (ns: (@list Z)) (hs: (@list Z)) (sh_2: (@list Z)) (bs_2: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (hs) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH2 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (0 <= l)) (PreH10 : (l <= (Zlength (ns)))) (PreH11 : (l <= (Zlength (hs)))) (PreH12 : ((Zlength (bs_2)) = 8)) (PreH13 : ((Zlength (sh_2)) = 256)) (PreH14 : (Prepared ns l bs_2 sh_2 )) (PreH15 : (nonzero_bytes hs )) (PreH16 : (nonzero_bytes ns )) (PreH17 : (5 <= (Zlength (ns)))) (PreH18 : (4 <= (Zlength (hs)))) (PreH19 : ((Zlength (ns)) <= UINT_MAX)) (PreH20 : ((Zlength (hs)) <= UINT_MAX)) ,
  (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))
.

Definition twoway_strstr_entail_wit_2_split_goal_3 := 
forall (ns: (@list Z)) (hs: (@list Z)) (sh_2: (@list Z)) (bs_2: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (hs) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH2 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (0 <= l)) (PreH10 : (l <= (Zlength (ns)))) (PreH11 : (l <= (Zlength (hs)))) (PreH12 : ((Zlength (bs_2)) = 8)) (PreH13 : ((Zlength (sh_2)) = 256)) (PreH14 : (Prepared ns l bs_2 sh_2 )) (PreH15 : (nonzero_bytes hs )) (PreH16 : (nonzero_bytes ns )) (PreH17 : (5 <= (Zlength (ns)))) (PreH18 : (4 <= (Zlength (hs)))) (PreH19 : ((Zlength (ns)) <= UINT_MAX)) (PreH20 : ((Zlength (hs)) <= UINT_MAX)) ,
  ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)
.

Definition twoway_strstr_entail_wit_2_split_goal_4 := 
forall (ns: (@list Z)) (hs: (@list Z)) (sh_2: (@list Z)) (bs_2: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (hs) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH2 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (0 <= l)) (PreH10 : (l <= (Zlength (ns)))) (PreH11 : (l <= (Zlength (hs)))) (PreH12 : ((Zlength (bs_2)) = 8)) (PreH13 : ((Zlength (sh_2)) = 256)) (PreH14 : (Prepared ns l bs_2 sh_2 )) (PreH15 : (nonzero_bytes hs )) (PreH16 : (nonzero_bytes ns )) (PreH17 : (5 <= (Zlength (ns)))) (PreH18 : (4 <= (Zlength (hs)))) (PreH19 : ((Zlength (ns)) <= UINT_MAX)) (PreH20 : ((Zlength (hs)) <= UINT_MAX)) ,
  (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))
.

Definition twoway_strstr_entail_wit_2_split_goal_5 := 
forall (ns: (@list Z)) (hs: (@list Z)) (sh_2: (@list Z)) (bs_2: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (hs) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH2 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (0 <= l)) (PreH10 : (l <= (Zlength (ns)))) (PreH11 : (l <= (Zlength (hs)))) (PreH12 : ((Zlength (bs_2)) = 8)) (PreH13 : ((Zlength (sh_2)) = 256)) (PreH14 : (Prepared ns l bs_2 sh_2 )) (PreH15 : (nonzero_bytes hs )) (PreH16 : (nonzero_bytes ns )) (PreH17 : (5 <= (Zlength (ns)))) (PreH18 : (4 <= (Zlength (hs)))) (PreH19 : ((Zlength (ns)) <= UINT_MAX)) (PreH20 : ((Zlength (hs)) <= UINT_MAX)) ,
  (l < (Zlength (hs)))
.

Definition twoway_strstr_entail_wit_2_split_goal_6 := 
forall (ns: (@list Z)) (hs: (@list Z)) (sh_2: (@list Z)) (bs_2: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (hs) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH2 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (0 <= l)) (PreH10 : (l <= (Zlength (ns)))) (PreH11 : (l <= (Zlength (hs)))) (PreH12 : ((Zlength (bs_2)) = 8)) (PreH13 : ((Zlength (sh_2)) = 256)) (PreH14 : (Prepared ns l bs_2 sh_2 )) (PreH15 : (nonzero_bytes hs )) (PreH16 : (nonzero_bytes ns )) (PreH17 : (5 <= (Zlength (ns)))) (PreH18 : (4 <= (Zlength (hs)))) (PreH19 : ((Zlength (ns)) <= UINT_MAX)) (PreH20 : ((Zlength (hs)) <= UINT_MAX)) ,
  (l < (Zlength (ns)))
.

Definition twoway_strstr_entail_wit_3 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs_2)) = 8)) (PreH15 : ((Zlength (sh_2)) = 256)) (PreH16 : (Prepared ns l bs_2 sh_2 )) ,
  (UIntArray.full ( &( "shift" ) ) 256 (replace_Znth ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0)) ((l + 1 )) (sh_2)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 (replace_Znth (((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) )) ((Z.lor (Znth ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs_2 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32)))) (bs_2)) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
|--
  EX (sh: (@list Z))  (bs: (@list Z)) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (0 <= (l + 1 )) ” 
  &&  “ ((l + 1 ) <= (Zlength (ns))) ” 
  &&  “ ((l + 1 ) <= (Zlength (hs))) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns (l + 1 ) bs sh ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
) \/
(
forall (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs_2)) = 8)) (PreH15 : ((Zlength (sh_2)) = 256)) (PreH16 : (Prepared ns l bs_2 sh_2 )) ,
  TT && emp 
|--
  “ (Prepared ns (l + 1 ) (replace_Znth (((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) )) ((Z.lor (Znth ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs_2 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32)))) (bs_2)) (replace_Znth ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0)) ((l + 1 )) (sh_2)) ) ” 
  &&  “ ((Zlength ((replace_Znth ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0)) ((l + 1 )) (sh_2)))) = 256) ” 
  &&  “ ((Zlength ((replace_Znth (((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) )) ((Z.lor (Znth ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs_2 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32)))) (bs_2)))) = 8) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_3_split_goal_1 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs_2)) = 8)) (PreH15 : ((Zlength (sh_2)) = 256)) (PreH16 : (Prepared ns l bs_2 sh_2 )) ,
  (Prepared ns (l + 1 ) (replace_Znth (((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) )) ((Z.lor (Znth ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs_2 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32)))) (bs_2)) (replace_Znth ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0)) ((l + 1 )) (sh_2)) )
.

Definition twoway_strstr_entail_wit_3_split_goal_2 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs_2)) = 8)) (PreH15 : ((Zlength (sh_2)) = 256)) (PreH16 : (Prepared ns l bs_2 sh_2 )) ,
  ((Zlength ((replace_Znth ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0)) ((l + 1 )) (sh_2)))) = 256)
.

Definition twoway_strstr_entail_wit_3_split_goal_3 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs_2)) = 8)) (PreH15 : ((Zlength (sh_2)) = 256)) (PreH16 : (Prepared ns l bs_2 sh_2 )) ,
  ((Zlength ((replace_Znth (((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) )) ((Z.lor (Znth ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs_2 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32)))) (bs_2)))) = 8)
.

Definition twoway_strstr_entail_wit_4_1 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh: (@list Z)) (bs: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (0 <= l)) (PreH9 : (l <= (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : ((Zlength (bs)) = 8)) (PreH12 : ((Zlength (sh)) = 256)) (PreH13 : (Prepared ns l bs sh )) (PreH14 : (nonzero_bytes hs )) (PreH15 : (nonzero_bytes ns )) (PreH16 : (5 <= (Zlength (ns)))) (PreH17 : (4 <= (Zlength (hs)))) (PreH18 : ((Zlength (ns)) <= UINT_MAX)) (PreH19 : ((Zlength (hs)) <= UINT_MAX)) (PreH20 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) = 0) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (0 <= l) ” 
  &&  “ (l <= (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) = 0) ”
  &&  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_entail_wit_4_2 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh: (@list Z)) (bs: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (hs) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (0 <= l)) (PreH10 : (l <= (Zlength (ns)))) (PreH11 : (l <= (Zlength (hs)))) (PreH12 : ((Zlength (bs)) = 8)) (PreH13 : ((Zlength (sh)) = 256)) (PreH14 : (Prepared ns l bs sh )) (PreH15 : (nonzero_bytes hs )) (PreH16 : (nonzero_bytes ns )) (PreH17 : (5 <= (Zlength (ns)))) (PreH18 : (4 <= (Zlength (hs)))) (PreH19 : ((Zlength (ns)) <= UINT_MAX)) (PreH20 : ((Zlength (hs)) <= UINT_MAX)) (PreH21 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) = 0) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (0 <= l) ” 
  &&  “ (l <= (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) = 0) ”
  &&  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_entail_wit_5_1 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh: (@list Z)) (bs: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (0 <= l)) (PreH9 : (l <= (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : ((Zlength (bs)) = 8)) (PreH12 : ((Zlength (sh)) = 256)) (PreH13 : (Prepared ns l bs sh )) (PreH14 : (nonzero_bytes hs )) (PreH15 : (nonzero_bytes ns )) (PreH16 : (5 <= (Zlength (ns)))) (PreH17 : (4 <= (Zlength (hs)))) (PreH18 : ((Zlength (ns)) <= UINT_MAX)) (PreH19 : ((Zlength (hs)) <= UINT_MAX)) (PreH20 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ ((Znth l (app (hs) ((cons (0) ((@nil Z))))) 0) = 0) ” 
  &&  “ ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (0 <= l) ” 
  &&  “ (l <= (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0) ”
  &&  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_entail_wit_5_2 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh: (@list Z)) (bs: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (hs) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (0 <= l)) (PreH10 : (l <= (Zlength (ns)))) (PreH11 : (l <= (Zlength (hs)))) (PreH12 : ((Zlength (bs)) = 8)) (PreH13 : ((Zlength (sh)) = 256)) (PreH14 : (Prepared ns l bs sh )) (PreH15 : (nonzero_bytes hs )) (PreH16 : (nonzero_bytes ns )) (PreH17 : (5 <= (Zlength (ns)))) (PreH18 : (4 <= (Zlength (hs)))) (PreH19 : ((Zlength (ns)) <= UINT_MAX)) (PreH20 : ((Zlength (hs)) <= UINT_MAX)) (PreH21 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ ((Znth l (app (hs) ((cons (0) ((@nil Z))))) 0) = 0) ” 
  &&  “ ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (0 <= l) ” 
  &&  “ (l <= (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0) ”
  &&  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_entail_wit_6 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh_2: (@list Z)) (bs_2: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (0 <= l)) (PreH9 : (l <= (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : ((Zlength (bs_2)) = 8)) (PreH12 : ((Zlength (sh_2)) = 256)) (PreH13 : (Prepared ns l bs_2 sh_2 )) (PreH14 : (nonzero_bytes hs )) (PreH15 : (nonzero_bytes ns )) (PreH16 : (5 <= (Zlength (ns)))) (PreH17 : (4 <= (Zlength (hs)))) (PreH18 : ((Zlength (ns)) <= UINT_MAX)) (PreH19 : ((Zlength (hs)) <= UINT_MAX)) (PreH20 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  EX (bs: (@list Z))  (sh: (@list Z)) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
) \/
(
forall (ns: (@list Z)) (hs: (@list Z)) (sh_2: (@list Z)) (bs_2: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (0 <= l)) (PreH9 : (l <= (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : ((Zlength (bs_2)) = 8)) (PreH12 : ((Zlength (sh_2)) = 256)) (PreH13 : (Prepared ns l bs_2 sh_2 )) (PreH14 : (nonzero_bytes hs )) (PreH15 : (nonzero_bytes ns )) (PreH16 : (5 <= (Zlength (ns)))) (PreH17 : (4 <= (Zlength (hs)))) (PreH18 : ((Zlength (ns)) <= UINT_MAX)) (PreH19 : ((Zlength (hs)) <= UINT_MAX)) (PreH20 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) ,
  TT && emp 
|--
  “ (5 <= l) ” 
  &&  “ (l = (Zlength (ns))) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_6_split_goal_1 := 
forall (ns: (@list Z)) (hs: (@list Z)) (sh_2: (@list Z)) (bs_2: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (0 <= l)) (PreH9 : (l <= (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : ((Zlength (bs_2)) = 8)) (PreH12 : ((Zlength (sh_2)) = 256)) (PreH13 : (Prepared ns l bs_2 sh_2 )) (PreH14 : (nonzero_bytes hs )) (PreH15 : (nonzero_bytes ns )) (PreH16 : (5 <= (Zlength (ns)))) (PreH17 : (4 <= (Zlength (hs)))) (PreH18 : ((Zlength (ns)) <= UINT_MAX)) (PreH19 : ((Zlength (hs)) <= UINT_MAX)) (PreH20 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) ,
  (5 <= l)
.

Definition twoway_strstr_entail_wit_6_split_goal_2 := 
forall (ns: (@list Z)) (hs: (@list Z)) (sh_2: (@list Z)) (bs_2: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (0 <= l)) (PreH9 : (l <= (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : ((Zlength (bs_2)) = 8)) (PreH12 : ((Zlength (sh_2)) = 256)) (PreH13 : (Prepared ns l bs_2 sh_2 )) (PreH14 : (nonzero_bytes hs )) (PreH15 : (nonzero_bytes ns )) (PreH16 : (5 <= (Zlength (ns)))) (PreH17 : (4 <= (Zlength (hs)))) (PreH18 : ((Zlength (ns)) <= UINT_MAX)) (PreH19 : ((Zlength (hs)) <= UINT_MAX)) (PreH20 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) ,
  (l = (Zlength (ns)))
.

Definition twoway_strstr_entail_wit_7 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (l <= (Zlength (hs)))) (PreH10 : (Prepared ns l bs sh )) ,
  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  EX (bs_2: (@list Z))  (sh_2: (@list Z)) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (0 <= (unsigned_last_nbits ((-1)) (32))) ” 
  &&  “ ((unsigned_last_nbits ((-1)) (32)) <= UINT_MAX) ” 
  &&  “ ((-1) <= (Idx ((unsigned_last_nbits ((-1)) (32))))) ” 
  &&  “ ((Idx ((unsigned_last_nbits ((-1)) (32)))) < 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ ((0 + 1 ) <= l) ” 
  &&  “ (1 <= l) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((-1)) (32)) + 1 )) (32)) = ((Idx ((unsigned_last_nbits ((-1)) (32)))) + 1 )) ” 
  &&  “ (0 <= ((Idx ((unsigned_last_nbits ((-1)) (32)))) + 1 )) ” 
  &&  “ (((Idx ((unsigned_last_nbits ((-1)) (32)))) + 1 ) < l) ” 
  &&  “ ((unsigned_last_nbits ((0 + 1 )) (32)) = (0 + 1 )) ” 
  &&  “ (Prepared ns l bs_2 sh_2 ) ” 
  &&  “ (Scan ns 1 l (unsigned_last_nbits ((-1)) (32)) 0 1 1 ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
) \/
(
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (l <= (Zlength (hs)))) (PreH10 : (Prepared ns l bs sh )) ,
  TT && emp 
|--
  “ (Scan ns 1 l (unsigned_last_nbits ((-1)) (32)) 0 1 1 ) ” 
  &&  “ (((Idx ((unsigned_last_nbits ((-1)) (32)))) + 1 ) < l) ” 
  &&  “ (0 <= ((Idx ((unsigned_last_nbits ((-1)) (32)))) + 1 )) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((-1)) (32)) + 1 )) (32)) = ((Idx ((unsigned_last_nbits ((-1)) (32)))) + 1 )) ” 
  &&  “ ((Idx ((unsigned_last_nbits ((-1)) (32)))) < 0) ” 
  &&  “ ((-1) <= (Idx ((unsigned_last_nbits ((-1)) (32))))) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_7_split_goal_1 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (l <= (Zlength (hs)))) (PreH10 : (Prepared ns l bs sh )) ,
  (Scan ns 1 l (unsigned_last_nbits ((-1)) (32)) 0 1 1 )
.

Definition twoway_strstr_entail_wit_7_split_goal_2 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (l <= (Zlength (hs)))) (PreH10 : (Prepared ns l bs sh )) ,
  (((Idx ((unsigned_last_nbits ((-1)) (32)))) + 1 ) < l)
.

Definition twoway_strstr_entail_wit_7_split_goal_3 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (l <= (Zlength (hs)))) (PreH10 : (Prepared ns l bs sh )) ,
  (0 <= ((Idx ((unsigned_last_nbits ((-1)) (32)))) + 1 ))
.

Definition twoway_strstr_entail_wit_7_split_goal_4 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (l <= (Zlength (hs)))) (PreH10 : (Prepared ns l bs sh )) ,
  ((unsigned_last_nbits (((unsigned_last_nbits ((-1)) (32)) + 1 )) (32)) = ((Idx ((unsigned_last_nbits ((-1)) (32)))) + 1 ))
.

Definition twoway_strstr_entail_wit_7_split_goal_5 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (l <= (Zlength (hs)))) (PreH10 : (Prepared ns l bs sh )) ,
  ((Idx ((unsigned_last_nbits ((-1)) (32)))) < 0)
.

Definition twoway_strstr_entail_wit_7_split_goal_6 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (l <= (Zlength (hs)))) (PreH10 : (Prepared ns l bs sh )) ,
  ((-1) <= (Idx ((unsigned_last_nbits ((-1)) (32)))))
.

Definition twoway_strstr_entail_wit_8_1 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : (k = p)) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_3 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_3 )
|--
  EX (bs_2: (@list Z))  (sh_2: (@list Z)) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l_2 = (Zlength (ns))) ” 
  &&  “ (l_2 <= (Zlength (hs))) ” 
  &&  “ (0 <= ip) ” 
  &&  “ (ip <= UINT_MAX) ” 
  &&  “ ((-1) <= (Idx (ip))) ” 
  &&  “ ((Idx (ip)) < (jp + p )) ” 
  &&  “ (0 <= (jp + p )) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= p) ” 
  &&  “ (((jp + p ) + 1 ) <= l_2) ” 
  &&  “ (p <= l_2) ” 
  &&  “ ((unsigned_last_nbits ((ip + 1 )) (32)) = ((Idx (ip)) + 1 )) ” 
  &&  “ (0 <= ((Idx (ip)) + 1 )) ” 
  &&  “ (((Idx (ip)) + 1 ) < l_2) ” 
  &&  “ ((unsigned_last_nbits (((jp + p ) + 1 )) (32)) = ((jp + p ) + 1 )) ” 
  &&  “ (Prepared ns l_2 bs_2 sh_2 ) ” 
  &&  “ (Scan ns 1 l_2 ip (jp + p ) 1 p ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
) \/
(
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : (k = p)) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  TT && emp 
|--
  “ (Scan ns 1 l_2 ip (jp + p ) 1 p ) ” 
  &&  “ ((unsigned_last_nbits (((jp + p ) + 1 )) (32)) = ((jp + p ) + 1 )) ” 
  &&  “ ((unsigned_last_nbits ((ip + 1 )) (32)) = ((Idx (ip)) + 1 )) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_8_1_split_goal_1 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : (k = p)) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  (Scan ns 1 l_2 ip (jp + p ) 1 p )
.

Definition twoway_strstr_entail_wit_8_1_split_goal_2 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : (k = p)) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  ((unsigned_last_nbits (((jp + p ) + 1 )) (32)) = ((jp + p ) + 1 ))
.

Definition twoway_strstr_entail_wit_8_1_split_goal_3 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : (k = p)) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  ((unsigned_last_nbits ((ip + 1 )) (32)) = ((Idx (ip)) + 1 ))
.

Definition twoway_strstr_entail_wit_8_2 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : (k <> p)) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_3 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_3 )
|--
  EX (bs_2: (@list Z))  (sh_2: (@list Z)) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l_2 = (Zlength (ns))) ” 
  &&  “ (l_2 <= (Zlength (hs))) ” 
  &&  “ (0 <= ip) ” 
  &&  “ (ip <= UINT_MAX) ” 
  &&  “ ((-1) <= (Idx (ip))) ” 
  &&  “ ((Idx (ip)) < jp) ” 
  &&  “ (0 <= jp) ” 
  &&  “ (1 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= p) ” 
  &&  “ ((jp + (k + 1 ) ) <= l_2) ” 
  &&  “ (p <= l_2) ” 
  &&  “ ((unsigned_last_nbits ((ip + (k + 1 ) )) (32)) = ((Idx (ip)) + (k + 1 ) )) ” 
  &&  “ (0 <= ((Idx (ip)) + (k + 1 ) )) ” 
  &&  “ (((Idx (ip)) + (k + 1 ) ) < l_2) ” 
  &&  “ ((unsigned_last_nbits ((jp + (k + 1 ) )) (32)) = (jp + (k + 1 ) )) ” 
  &&  “ (Prepared ns l_2 bs_2 sh_2 ) ” 
  &&  “ (Scan ns 1 l_2 ip jp (k + 1 ) p ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
) \/
(
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : (k <> p)) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  TT && emp 
|--
  “ (Scan ns 1 l_2 ip jp (k + 1 ) p ) ” 
  &&  “ ((unsigned_last_nbits ((jp + (k + 1 ) )) (32)) = (jp + (k + 1 ) )) ” 
  &&  “ ((unsigned_last_nbits ((ip + (k + 1 ) )) (32)) = ((Idx (ip)) + (k + 1 ) )) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_8_2_split_goal_1 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : (k <> p)) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  (Scan ns 1 l_2 ip jp (k + 1 ) p )
.

Definition twoway_strstr_entail_wit_8_2_split_goal_2 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : (k <> p)) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  ((unsigned_last_nbits ((jp + (k + 1 ) )) (32)) = (jp + (k + 1 ) ))
.

Definition twoway_strstr_entail_wit_8_2_split_goal_3 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : (k <> p)) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  ((unsigned_last_nbits ((ip + (k + 1 ) )) (32)) = ((Idx (ip)) + (k + 1 ) ))
.

Definition twoway_strstr_entail_wit_8_3 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) > (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_3 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_3 )
|--
  EX (bs_2: (@list Z))  (sh_2: (@list Z)) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l_2 = (Zlength (ns))) ” 
  &&  “ (l_2 <= (Zlength (hs))) ” 
  &&  “ (0 <= ip) ” 
  &&  “ (ip <= UINT_MAX) ” 
  &&  “ ((-1) <= (Idx (ip))) ” 
  &&  “ ((Idx (ip)) < (jp + k )) ” 
  &&  “ (0 <= (jp + k )) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= (unsigned_last_nbits (((jp + k ) - ip )) (32))) ” 
  &&  “ (((jp + k ) + 1 ) <= l_2) ” 
  &&  “ ((unsigned_last_nbits (((jp + k ) - ip )) (32)) <= l_2) ” 
  &&  “ ((unsigned_last_nbits ((ip + 1 )) (32)) = ((Idx (ip)) + 1 )) ” 
  &&  “ (0 <= ((Idx (ip)) + 1 )) ” 
  &&  “ (((Idx (ip)) + 1 ) < l_2) ” 
  &&  “ ((unsigned_last_nbits (((jp + k ) + 1 )) (32)) = ((jp + k ) + 1 )) ” 
  &&  “ (Prepared ns l_2 bs_2 sh_2 ) ” 
  &&  “ (Scan ns 1 l_2 ip (jp + k ) 1 (unsigned_last_nbits (((jp + k ) - ip )) (32)) ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
) \/
(
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) > (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  TT && emp 
|--
  “ (Scan ns 1 l_2 ip (jp + k ) 1 (unsigned_last_nbits (((jp + k ) - ip )) (32)) ) ” 
  &&  “ ((unsigned_last_nbits (((jp + k ) + 1 )) (32)) = ((jp + k ) + 1 )) ” 
  &&  “ ((unsigned_last_nbits ((ip + 1 )) (32)) = ((Idx (ip)) + 1 )) ” 
  &&  “ ((unsigned_last_nbits (((jp + k ) - ip )) (32)) <= l_2) ” 
  &&  “ (1 <= (unsigned_last_nbits (((jp + k ) - ip )) (32))) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_8_3_split_goal_1 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) > (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  (Scan ns 1 l_2 ip (jp + k ) 1 (unsigned_last_nbits (((jp + k ) - ip )) (32)) )
.

Definition twoway_strstr_entail_wit_8_3_split_goal_2 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) > (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  ((unsigned_last_nbits (((jp + k ) + 1 )) (32)) = ((jp + k ) + 1 ))
.

Definition twoway_strstr_entail_wit_8_3_split_goal_3 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) > (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  ((unsigned_last_nbits ((ip + 1 )) (32)) = ((Idx (ip)) + 1 ))
.

Definition twoway_strstr_entail_wit_8_3_split_goal_4 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) > (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  ((unsigned_last_nbits (((jp + k ) - ip )) (32)) <= l_2)
.

Definition twoway_strstr_entail_wit_8_3_split_goal_5 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) > (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  (1 <= (unsigned_last_nbits (((jp + k ) - ip )) (32)))
.

Definition twoway_strstr_entail_wit_8_4 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_3 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_3 )
|--
  EX (bs_2: (@list Z))  (sh_2: (@list Z)) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l_2 = (Zlength (ns))) ” 
  &&  “ (l_2 <= (Zlength (hs))) ” 
  &&  “ (0 <= jp) ” 
  &&  “ (jp <= UINT_MAX) ” 
  &&  “ ((-1) <= (Idx (jp))) ” 
  &&  “ ((Idx (jp)) < (jp + 1 )) ” 
  &&  “ (0 <= (jp + 1 )) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (((jp + 1 ) + 1 ) <= l_2) ” 
  &&  “ (1 <= l_2) ” 
  &&  “ ((unsigned_last_nbits ((jp + 1 )) (32)) = ((Idx (jp)) + 1 )) ” 
  &&  “ (0 <= ((Idx (jp)) + 1 )) ” 
  &&  “ (((Idx (jp)) + 1 ) < l_2) ” 
  &&  “ ((unsigned_last_nbits (((jp + 1 ) + 1 )) (32)) = ((jp + 1 ) + 1 )) ” 
  &&  “ (Prepared ns l_2 bs_2 sh_2 ) ” 
  &&  “ (Scan ns 1 l_2 jp (jp + 1 ) 1 1 ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
) \/
(
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  TT && emp 
|--
  “ (Scan ns 1 l_2 jp (jp + 1 ) 1 1 ) ” 
  &&  “ ((unsigned_last_nbits (((jp + 1 ) + 1 )) (32)) = ((jp + 1 ) + 1 )) ” 
  &&  “ (((Idx (jp)) + 1 ) < l_2) ” 
  &&  “ (0 <= ((Idx (jp)) + 1 )) ” 
  &&  “ ((unsigned_last_nbits ((jp + 1 )) (32)) = ((Idx (jp)) + 1 )) ” 
  &&  “ ((Idx (jp)) < (jp + 1 )) ” 
  &&  “ ((-1) <= (Idx (jp))) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_8_4_split_goal_1 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  (Scan ns 1 l_2 jp (jp + 1 ) 1 1 )
.

Definition twoway_strstr_entail_wit_8_4_split_goal_2 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  ((unsigned_last_nbits (((jp + 1 ) + 1 )) (32)) = ((jp + 1 ) + 1 ))
.

Definition twoway_strstr_entail_wit_8_4_split_goal_3 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  (((Idx (jp)) + 1 ) < l_2)
.

Definition twoway_strstr_entail_wit_8_4_split_goal_4 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  (0 <= ((Idx (jp)) + 1 ))
.

Definition twoway_strstr_entail_wit_8_4_split_goal_5 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  ((unsigned_last_nbits ((jp + 1 )) (32)) = ((Idx (jp)) + 1 ))
.

Definition twoway_strstr_entail_wit_8_4_split_goal_6 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  ((Idx (jp)) < (jp + 1 ))
.

Definition twoway_strstr_entail_wit_8_4_split_goal_7 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip)) (PreH13 : (ip <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip)))) (PreH15 : ((Idx (ip)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH22 : (0 <= ((Idx (ip)) + k ))) (PreH23 : (((Idx (ip)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Scan ns 1 l_2 ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (5 <= l)) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) ,
  ((-1) <= (Idx (jp)))
.

Definition twoway_strstr_entail_wit_9 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l_2: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l: Z) (PreH1 : ((jp + k ) >= l)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (l <= (Zlength (hs)))) (PreH10 : (0 <= ip)) (PreH11 : (ip <= UINT_MAX)) (PreH12 : ((-1) <= (Idx (ip)))) (PreH13 : ((Idx (ip)) < jp)) (PreH14 : (0 <= jp)) (PreH15 : (1 <= k)) (PreH16 : (k <= p)) (PreH17 : ((jp + k ) <= l)) (PreH18 : (p <= l)) (PreH19 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH20 : (0 <= ((Idx (ip)) + k ))) (PreH21 : (((Idx (ip)) + k ) < l)) (PreH22 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH23 : (Prepared ns l bs_3 sh_3 )) (PreH24 : (Scan ns 1 l ip jp k p )) (PreH25 : (nonzero_bytes hs )) (PreH26 : (nonzero_bytes ns )) (PreH27 : (5 <= (Zlength (ns)))) (PreH28 : (4 <= (Zlength (hs)))) (PreH29 : ((Zlength (ns)) <= UINT_MAX)) (PreH30 : ((Zlength (hs)) <= UINT_MAX)) (PreH31 : (l_2 = (Zlength (ns)))) (PreH32 : (5 <= l_2)) (PreH33 : (l_2 <= (Zlength (hs)))) (PreH34 : (Prepared ns l_2 bs_2 sh_2 )) ,
  ((( &( "jp" ) )) # UInt  |-> jp)
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_3 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_3 )
|--
  EX (bs: (@list Z))  (sh: (@list Z)) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (Suffix ns 1 ip p ) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
) \/
(
forall (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l_2: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l: Z) (PreH1 : ((jp + k ) >= l)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (l <= (Zlength (hs)))) (PreH10 : (0 <= ip)) (PreH11 : (ip <= UINT_MAX)) (PreH12 : ((-1) <= (Idx (ip)))) (PreH13 : ((Idx (ip)) < jp)) (PreH14 : (0 <= jp)) (PreH15 : (1 <= k)) (PreH16 : (k <= p)) (PreH17 : ((jp + k ) <= l)) (PreH18 : (p <= l)) (PreH19 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH20 : (0 <= ((Idx (ip)) + k ))) (PreH21 : (((Idx (ip)) + k ) < l)) (PreH22 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH23 : (Prepared ns l bs_3 sh_3 )) (PreH24 : (Scan ns 1 l ip jp k p )) (PreH25 : (nonzero_bytes hs )) (PreH26 : (nonzero_bytes ns )) (PreH27 : (5 <= (Zlength (ns)))) (PreH28 : (4 <= (Zlength (hs)))) (PreH29 : ((Zlength (ns)) <= UINT_MAX)) (PreH30 : ((Zlength (hs)) <= UINT_MAX)) (PreH31 : (l_2 = (Zlength (ns)))) (PreH32 : (5 <= l_2)) (PreH33 : (l_2 <= (Zlength (hs)))) (PreH34 : (Prepared ns l_2 bs_2 sh_2 )) ,
  TT && emp 
|--
  “ (Suffix ns 1 ip p ) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_9_split_goal_1 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l_2: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l: Z) (PreH1 : ((jp + k ) >= l)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (l <= (Zlength (hs)))) (PreH10 : (0 <= ip)) (PreH11 : (ip <= UINT_MAX)) (PreH12 : ((-1) <= (Idx (ip)))) (PreH13 : ((Idx (ip)) < jp)) (PreH14 : (0 <= jp)) (PreH15 : (1 <= k)) (PreH16 : (k <= p)) (PreH17 : ((jp + k ) <= l)) (PreH18 : (p <= l)) (PreH19 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH20 : (0 <= ((Idx (ip)) + k ))) (PreH21 : (((Idx (ip)) + k ) < l)) (PreH22 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH23 : (Prepared ns l bs_3 sh_3 )) (PreH24 : (Scan ns 1 l ip jp k p )) (PreH25 : (nonzero_bytes hs )) (PreH26 : (nonzero_bytes ns )) (PreH27 : (5 <= (Zlength (ns)))) (PreH28 : (4 <= (Zlength (hs)))) (PreH29 : ((Zlength (ns)) <= UINT_MAX)) (PreH30 : ((Zlength (hs)) <= UINT_MAX)) (PreH31 : (l_2 = (Zlength (ns)))) (PreH32 : (5 <= l_2)) (PreH33 : (l_2 <= (Zlength (hs)))) (PreH34 : (Prepared ns l_2 bs_2 sh_2 )) ,
  (Suffix ns 1 ip p )
.

Definition twoway_strstr_entail_wit_10 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (l <= (Zlength (hs)))) (PreH9 : (Prepared ns l bs sh )) (PreH10 : (Suffix ns 1 ip p )) ,
  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  EX (bs_2: (@list Z))  (sh_2: (@list Z)) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (0 <= (unsigned_last_nbits ((-1)) (32))) ” 
  &&  “ ((unsigned_last_nbits ((-1)) (32)) <= UINT_MAX) ” 
  &&  “ ((-1) <= (Idx ((unsigned_last_nbits ((-1)) (32))))) ” 
  &&  “ ((Idx ((unsigned_last_nbits ((-1)) (32)))) < 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ ((0 + 1 ) <= l) ” 
  &&  “ (1 <= l) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((-1)) (32)) + 1 )) (32)) = ((Idx ((unsigned_last_nbits ((-1)) (32)))) + 1 )) ” 
  &&  “ (0 <= ((Idx ((unsigned_last_nbits ((-1)) (32)))) + 1 )) ” 
  &&  “ (((Idx ((unsigned_last_nbits ((-1)) (32)))) + 1 ) < l) ” 
  &&  “ ((unsigned_last_nbits ((0 + 1 )) (32)) = (0 + 1 )) ” 
  &&  “ (Prepared ns l bs_2 sh_2 ) ” 
  &&  “ (Suffix ns 1 ip p ) ” 
  &&  “ (Scan ns (-1) l (unsigned_last_nbits ((-1)) (32)) 0 1 1 ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (Suffix ns 1 ip p ) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
) \/
(
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (l <= (Zlength (hs)))) (PreH9 : (Prepared ns l bs sh )) (PreH10 : (Suffix ns 1 ip p )) ,
  TT && emp 
|--
  “ (Scan ns (-1) l (unsigned_last_nbits ((-1)) (32)) 0 1 1 ) ” 
  &&  “ (((Idx ((unsigned_last_nbits ((-1)) (32)))) + 1 ) < l) ” 
  &&  “ (0 <= ((Idx ((unsigned_last_nbits ((-1)) (32)))) + 1 )) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((-1)) (32)) + 1 )) (32)) = ((Idx ((unsigned_last_nbits ((-1)) (32)))) + 1 )) ” 
  &&  “ ((Idx ((unsigned_last_nbits ((-1)) (32)))) < 0) ” 
  &&  “ ((-1) <= (Idx ((unsigned_last_nbits ((-1)) (32))))) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_10_split_goal_1 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (l <= (Zlength (hs)))) (PreH9 : (Prepared ns l bs sh )) (PreH10 : (Suffix ns 1 ip p )) ,
  (Scan ns (-1) l (unsigned_last_nbits ((-1)) (32)) 0 1 1 )
.

Definition twoway_strstr_entail_wit_10_split_goal_2 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (l <= (Zlength (hs)))) (PreH9 : (Prepared ns l bs sh )) (PreH10 : (Suffix ns 1 ip p )) ,
  (((Idx ((unsigned_last_nbits ((-1)) (32)))) + 1 ) < l)
.

Definition twoway_strstr_entail_wit_10_split_goal_3 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (l <= (Zlength (hs)))) (PreH9 : (Prepared ns l bs sh )) (PreH10 : (Suffix ns 1 ip p )) ,
  (0 <= ((Idx ((unsigned_last_nbits ((-1)) (32)))) + 1 ))
.

Definition twoway_strstr_entail_wit_10_split_goal_4 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (l <= (Zlength (hs)))) (PreH9 : (Prepared ns l bs sh )) (PreH10 : (Suffix ns 1 ip p )) ,
  ((unsigned_last_nbits (((unsigned_last_nbits ((-1)) (32)) + 1 )) (32)) = ((Idx ((unsigned_last_nbits ((-1)) (32)))) + 1 ))
.

Definition twoway_strstr_entail_wit_10_split_goal_5 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (l <= (Zlength (hs)))) (PreH9 : (Prepared ns l bs sh )) (PreH10 : (Suffix ns 1 ip p )) ,
  ((Idx ((unsigned_last_nbits ((-1)) (32)))) < 0)
.

Definition twoway_strstr_entail_wit_10_split_goal_6 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (l <= (Zlength (hs)))) (PreH9 : (Prepared ns l bs sh )) (PreH10 : (Suffix ns 1 ip p )) ,
  ((-1) <= (Idx ((unsigned_last_nbits ((-1)) (32)))))
.

Definition twoway_strstr_entail_wit_11_1 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : (k = p_2)) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_3 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_3 )
|--
  EX (bs_2: (@list Z))  (sh_2: (@list Z)) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l_2 = (Zlength (ns))) ” 
  &&  “ (l_2 <= (Zlength (hs))) ” 
  &&  “ (0 <= ip_2) ” 
  &&  “ (ip_2 <= UINT_MAX) ” 
  &&  “ ((-1) <= (Idx (ip_2))) ” 
  &&  “ ((Idx (ip_2)) < (jp + p_2 )) ” 
  &&  “ (0 <= (jp + p_2 )) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= p_2) ” 
  &&  “ (((jp + p_2 ) + 1 ) <= l_2) ” 
  &&  “ (p_2 <= l_2) ” 
  &&  “ ((unsigned_last_nbits ((ip_2 + 1 )) (32)) = ((Idx (ip_2)) + 1 )) ” 
  &&  “ (0 <= ((Idx (ip_2)) + 1 )) ” 
  &&  “ (((Idx (ip_2)) + 1 ) < l_2) ” 
  &&  “ ((unsigned_last_nbits (((jp + p_2 ) + 1 )) (32)) = ((jp + p_2 ) + 1 )) ” 
  &&  “ (Prepared ns l_2 bs_2 sh_2 ) ” 
  &&  “ (Suffix ns 1 ms p0 ) ” 
  &&  “ (Scan ns (-1) l_2 ip_2 (jp + p_2 ) 1 p_2 ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (Suffix ns 1 ip p ) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
) \/
(
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : (k = p_2)) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  TT && emp 
|--
  “ (Scan ns (-1) l_2 ip_2 (jp + p_2 ) 1 p_2 ) ” 
  &&  “ ((unsigned_last_nbits (((jp + p_2 ) + 1 )) (32)) = ((jp + p_2 ) + 1 )) ” 
  &&  “ ((unsigned_last_nbits ((ip_2 + 1 )) (32)) = ((Idx (ip_2)) + 1 )) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_11_1_split_goal_1 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : (k = p_2)) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  (Scan ns (-1) l_2 ip_2 (jp + p_2 ) 1 p_2 )
.

Definition twoway_strstr_entail_wit_11_1_split_goal_2 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : (k = p_2)) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  ((unsigned_last_nbits (((jp + p_2 ) + 1 )) (32)) = ((jp + p_2 ) + 1 ))
.

Definition twoway_strstr_entail_wit_11_1_split_goal_3 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : (k = p_2)) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  ((unsigned_last_nbits ((ip_2 + 1 )) (32)) = ((Idx (ip_2)) + 1 ))
.

Definition twoway_strstr_entail_wit_11_2 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : (k <> p_2)) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_3 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_3 )
|--
  EX (bs_2: (@list Z))  (sh_2: (@list Z)) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l_2 = (Zlength (ns))) ” 
  &&  “ (l_2 <= (Zlength (hs))) ” 
  &&  “ (0 <= ip_2) ” 
  &&  “ (ip_2 <= UINT_MAX) ” 
  &&  “ ((-1) <= (Idx (ip_2))) ” 
  &&  “ ((Idx (ip_2)) < jp) ” 
  &&  “ (0 <= jp) ” 
  &&  “ (1 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= p_2) ” 
  &&  “ ((jp + (k + 1 ) ) <= l_2) ” 
  &&  “ (p_2 <= l_2) ” 
  &&  “ ((unsigned_last_nbits ((ip_2 + (k + 1 ) )) (32)) = ((Idx (ip_2)) + (k + 1 ) )) ” 
  &&  “ (0 <= ((Idx (ip_2)) + (k + 1 ) )) ” 
  &&  “ (((Idx (ip_2)) + (k + 1 ) ) < l_2) ” 
  &&  “ ((unsigned_last_nbits ((jp + (k + 1 ) )) (32)) = (jp + (k + 1 ) )) ” 
  &&  “ (Prepared ns l_2 bs_2 sh_2 ) ” 
  &&  “ (Suffix ns 1 ms p0 ) ” 
  &&  “ (Scan ns (-1) l_2 ip_2 jp (k + 1 ) p_2 ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (Suffix ns 1 ip p ) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
) \/
(
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : (k <> p_2)) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  TT && emp 
|--
  “ (Scan ns (-1) l_2 ip_2 jp (k + 1 ) p_2 ) ” 
  &&  “ ((unsigned_last_nbits ((jp + (k + 1 ) )) (32)) = (jp + (k + 1 ) )) ” 
  &&  “ ((unsigned_last_nbits ((ip_2 + (k + 1 ) )) (32)) = ((Idx (ip_2)) + (k + 1 ) )) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_11_2_split_goal_1 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : (k <> p_2)) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  (Scan ns (-1) l_2 ip_2 jp (k + 1 ) p_2 )
.

Definition twoway_strstr_entail_wit_11_2_split_goal_2 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : (k <> p_2)) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  ((unsigned_last_nbits ((jp + (k + 1 ) )) (32)) = (jp + (k + 1 ) ))
.

Definition twoway_strstr_entail_wit_11_2_split_goal_3 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : (k <> p_2)) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  ((unsigned_last_nbits ((ip_2 + (k + 1 ) )) (32)) = ((Idx (ip_2)) + (k + 1 ) ))
.

Definition twoway_strstr_entail_wit_11_3 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) < (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_3 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_3 )
|--
  EX (bs_2: (@list Z))  (sh_2: (@list Z)) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l_2 = (Zlength (ns))) ” 
  &&  “ (l_2 <= (Zlength (hs))) ” 
  &&  “ (0 <= ip_2) ” 
  &&  “ (ip_2 <= UINT_MAX) ” 
  &&  “ ((-1) <= (Idx (ip_2))) ” 
  &&  “ ((Idx (ip_2)) < (jp + k )) ” 
  &&  “ (0 <= (jp + k )) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= (unsigned_last_nbits (((jp + k ) - ip_2 )) (32))) ” 
  &&  “ (((jp + k ) + 1 ) <= l_2) ” 
  &&  “ ((unsigned_last_nbits (((jp + k ) - ip_2 )) (32)) <= l_2) ” 
  &&  “ ((unsigned_last_nbits ((ip_2 + 1 )) (32)) = ((Idx (ip_2)) + 1 )) ” 
  &&  “ (0 <= ((Idx (ip_2)) + 1 )) ” 
  &&  “ (((Idx (ip_2)) + 1 ) < l_2) ” 
  &&  “ ((unsigned_last_nbits (((jp + k ) + 1 )) (32)) = ((jp + k ) + 1 )) ” 
  &&  “ (Prepared ns l_2 bs_2 sh_2 ) ” 
  &&  “ (Suffix ns 1 ms p0 ) ” 
  &&  “ (Scan ns (-1) l_2 ip_2 (jp + k ) 1 (unsigned_last_nbits (((jp + k ) - ip_2 )) (32)) ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (Suffix ns 1 ip p ) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
) \/
(
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) < (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  TT && emp 
|--
  “ (Scan ns (-1) l_2 ip_2 (jp + k ) 1 (unsigned_last_nbits (((jp + k ) - ip_2 )) (32)) ) ” 
  &&  “ ((unsigned_last_nbits (((jp + k ) + 1 )) (32)) = ((jp + k ) + 1 )) ” 
  &&  “ ((unsigned_last_nbits ((ip_2 + 1 )) (32)) = ((Idx (ip_2)) + 1 )) ” 
  &&  “ ((unsigned_last_nbits (((jp + k ) - ip_2 )) (32)) <= l_2) ” 
  &&  “ (1 <= (unsigned_last_nbits (((jp + k ) - ip_2 )) (32))) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_11_3_split_goal_1 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) < (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  (Scan ns (-1) l_2 ip_2 (jp + k ) 1 (unsigned_last_nbits (((jp + k ) - ip_2 )) (32)) )
.

Definition twoway_strstr_entail_wit_11_3_split_goal_2 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) < (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  ((unsigned_last_nbits (((jp + k ) + 1 )) (32)) = ((jp + k ) + 1 ))
.

Definition twoway_strstr_entail_wit_11_3_split_goal_3 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) < (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  ((unsigned_last_nbits ((ip_2 + 1 )) (32)) = ((Idx (ip_2)) + 1 ))
.

Definition twoway_strstr_entail_wit_11_3_split_goal_4 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) < (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  ((unsigned_last_nbits (((jp + k ) - ip_2 )) (32)) <= l_2)
.

Definition twoway_strstr_entail_wit_11_3_split_goal_5 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) < (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  (1 <= (unsigned_last_nbits (((jp + k ) - ip_2 )) (32)))
.

Definition twoway_strstr_entail_wit_11_4 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) >= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_3 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_3 )
|--
  EX (bs_2: (@list Z))  (sh_2: (@list Z)) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l_2 = (Zlength (ns))) ” 
  &&  “ (l_2 <= (Zlength (hs))) ” 
  &&  “ (0 <= jp) ” 
  &&  “ (jp <= UINT_MAX) ” 
  &&  “ ((-1) <= (Idx (jp))) ” 
  &&  “ ((Idx (jp)) < (jp + 1 )) ” 
  &&  “ (0 <= (jp + 1 )) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (((jp + 1 ) + 1 ) <= l_2) ” 
  &&  “ (1 <= l_2) ” 
  &&  “ ((unsigned_last_nbits ((jp + 1 )) (32)) = ((Idx (jp)) + 1 )) ” 
  &&  “ (0 <= ((Idx (jp)) + 1 )) ” 
  &&  “ (((Idx (jp)) + 1 ) < l_2) ” 
  &&  “ ((unsigned_last_nbits (((jp + 1 ) + 1 )) (32)) = ((jp + 1 ) + 1 )) ” 
  &&  “ (Prepared ns l_2 bs_2 sh_2 ) ” 
  &&  “ (Suffix ns 1 ms p0 ) ” 
  &&  “ (Scan ns (-1) l_2 jp (jp + 1 ) 1 1 ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (Suffix ns 1 ip p ) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
) \/
(
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) >= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  TT && emp 
|--
  “ (Scan ns (-1) l_2 jp (jp + 1 ) 1 1 ) ” 
  &&  “ ((unsigned_last_nbits (((jp + 1 ) + 1 )) (32)) = ((jp + 1 ) + 1 )) ” 
  &&  “ (((Idx (jp)) + 1 ) < l_2) ” 
  &&  “ (0 <= ((Idx (jp)) + 1 )) ” 
  &&  “ ((unsigned_last_nbits ((jp + 1 )) (32)) = ((Idx (jp)) + 1 )) ” 
  &&  “ ((Idx (jp)) < (jp + 1 )) ” 
  &&  “ ((-1) <= (Idx (jp))) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_11_4_split_goal_1 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) >= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  (Scan ns (-1) l_2 jp (jp + 1 ) 1 1 )
.

Definition twoway_strstr_entail_wit_11_4_split_goal_2 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) >= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  ((unsigned_last_nbits (((jp + 1 ) + 1 )) (32)) = ((jp + 1 ) + 1 ))
.

Definition twoway_strstr_entail_wit_11_4_split_goal_3 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) >= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  (((Idx (jp)) + 1 ) < l_2)
.

Definition twoway_strstr_entail_wit_11_4_split_goal_4 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) >= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  (0 <= ((Idx (jp)) + 1 ))
.

Definition twoway_strstr_entail_wit_11_4_split_goal_5 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) >= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  ((unsigned_last_nbits ((jp + 1 )) (32)) = ((Idx (jp)) + 1 ))
.

Definition twoway_strstr_entail_wit_11_4_split_goal_6 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) >= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  ((Idx (jp)) < (jp + 1 ))
.

Definition twoway_strstr_entail_wit_11_4_split_goal_7 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) >= (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH3 : ((jp + k ) < l_2)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l_2 = (Zlength (ns)))) (PreH11 : (l_2 <= (Zlength (hs)))) (PreH12 : (0 <= ip_2)) (PreH13 : (ip_2 <= UINT_MAX)) (PreH14 : ((-1) <= (Idx (ip_2)))) (PreH15 : ((Idx (ip_2)) < jp)) (PreH16 : (0 <= jp)) (PreH17 : (1 <= k)) (PreH18 : (k <= p_2)) (PreH19 : ((jp + k ) <= l_2)) (PreH20 : (p_2 <= l_2)) (PreH21 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH22 : (0 <= ((Idx (ip_2)) + k ))) (PreH23 : (((Idx (ip_2)) + k ) < l_2)) (PreH24 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH25 : (Prepared ns l_2 bs_3 sh_3 )) (PreH26 : (Suffix ns 1 ms p0 )) (PreH27 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH28 : (nonzero_bytes hs )) (PreH29 : (nonzero_bytes ns )) (PreH30 : (5 <= (Zlength (ns)))) (PreH31 : (4 <= (Zlength (hs)))) (PreH32 : ((Zlength (ns)) <= UINT_MAX)) (PreH33 : ((Zlength (hs)) <= UINT_MAX)) (PreH34 : (l = (Zlength (ns)))) (PreH35 : (l <= (Zlength (hs)))) (PreH36 : (Prepared ns l bs sh )) (PreH37 : (Suffix ns 1 ip p )) ,
  ((-1) <= (Idx (jp)))
.

Definition twoway_strstr_entail_wit_12_1 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l_2: Z) (p_2: Z) (ip_2: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l: Z) (PreH1 : ((unsigned_last_nbits ((ip + 1 )) (32)) > (unsigned_last_nbits ((ms + 1 )) (32)))) (PreH2 : ((jp + k ) >= l)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : (0 <= ip)) (PreH12 : (ip <= UINT_MAX)) (PreH13 : ((-1) <= (Idx (ip)))) (PreH14 : ((Idx (ip)) < jp)) (PreH15 : (0 <= jp)) (PreH16 : (1 <= k)) (PreH17 : (k <= p)) (PreH18 : ((jp + k ) <= l)) (PreH19 : (p <= l)) (PreH20 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH21 : (0 <= ((Idx (ip)) + k ))) (PreH22 : (((Idx (ip)) + k ) < l)) (PreH23 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH24 : (Prepared ns l bs_3 sh_3 )) (PreH25 : (Suffix ns 1 ms p0 )) (PreH26 : (Scan ns (-1) l ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l_2 = (Zlength (ns)))) (PreH34 : (l_2 <= (Zlength (hs)))) (PreH35 : (Prepared ns l_2 bs_2 sh_2 )) (PreH36 : (Suffix ns 1 ip_2 p_2 )) ,
  ((( &( "ip" ) )) # UInt  |-> ip)
  **  ((( &( "jp" ) )) # UInt  |-> jp)
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  ((( &( "p0" ) )) # UInt  |-> p0)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_3 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_3 )
  **  ((( &( "mem" ) )) # UInt  |-> p)
  **  ((( &( "mem0" ) )) # UInt  |-> ms)
|--
  EX (bs: (@list Z))  (sh: (@list Z)) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (Candidate ns ip p ) ” 
  &&  “ (0 <= (Cut (ip))) ” 
  &&  “ ((Cut (ip)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ ((p + (Cut (ip)) ) <= l) ” 
  &&  “ ((unsigned_last_nbits ((ip + 1 )) (32)) = (Cut (ip))) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
) \/
(
forall (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l_2: Z) (p_2: Z) (ip_2: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l: Z) (PreH1 : ((unsigned_last_nbits ((ip + 1 )) (32)) > (unsigned_last_nbits ((ms + 1 )) (32)))) (PreH2 : ((jp + k ) >= l)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : (0 <= ip)) (PreH12 : (ip <= UINT_MAX)) (PreH13 : ((-1) <= (Idx (ip)))) (PreH14 : ((Idx (ip)) < jp)) (PreH15 : (0 <= jp)) (PreH16 : (1 <= k)) (PreH17 : (k <= p)) (PreH18 : ((jp + k ) <= l)) (PreH19 : (p <= l)) (PreH20 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH21 : (0 <= ((Idx (ip)) + k ))) (PreH22 : (((Idx (ip)) + k ) < l)) (PreH23 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH24 : (Prepared ns l bs_3 sh_3 )) (PreH25 : (Suffix ns 1 ms p0 )) (PreH26 : (Scan ns (-1) l ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l_2 = (Zlength (ns)))) (PreH34 : (l_2 <= (Zlength (hs)))) (PreH35 : (Prepared ns l_2 bs_2 sh_2 )) (PreH36 : (Suffix ns 1 ip_2 p_2 )) ,
  TT && emp 
|--
  “ ((unsigned_last_nbits ((ip + 1 )) (32)) = (Cut (ip))) ” 
  &&  “ ((p + (Cut (ip)) ) <= l) ” 
  &&  “ ((Cut (ip)) < l) ” 
  &&  “ (0 <= (Cut (ip))) ” 
  &&  “ (Candidate ns ip p ) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_12_1_split_goal_1 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l_2: Z) (p_2: Z) (ip_2: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l: Z) (PreH1 : ((unsigned_last_nbits ((ip + 1 )) (32)) > (unsigned_last_nbits ((ms + 1 )) (32)))) (PreH2 : ((jp + k ) >= l)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : (0 <= ip)) (PreH12 : (ip <= UINT_MAX)) (PreH13 : ((-1) <= (Idx (ip)))) (PreH14 : ((Idx (ip)) < jp)) (PreH15 : (0 <= jp)) (PreH16 : (1 <= k)) (PreH17 : (k <= p)) (PreH18 : ((jp + k ) <= l)) (PreH19 : (p <= l)) (PreH20 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH21 : (0 <= ((Idx (ip)) + k ))) (PreH22 : (((Idx (ip)) + k ) < l)) (PreH23 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH24 : (Prepared ns l bs_3 sh_3 )) (PreH25 : (Suffix ns 1 ms p0 )) (PreH26 : (Scan ns (-1) l ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l_2 = (Zlength (ns)))) (PreH34 : (l_2 <= (Zlength (hs)))) (PreH35 : (Prepared ns l_2 bs_2 sh_2 )) (PreH36 : (Suffix ns 1 ip_2 p_2 )) ,
  ((unsigned_last_nbits ((ip + 1 )) (32)) = (Cut (ip)))
.

Definition twoway_strstr_entail_wit_12_1_split_goal_2 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l_2: Z) (p_2: Z) (ip_2: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l: Z) (PreH1 : ((unsigned_last_nbits ((ip + 1 )) (32)) > (unsigned_last_nbits ((ms + 1 )) (32)))) (PreH2 : ((jp + k ) >= l)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : (0 <= ip)) (PreH12 : (ip <= UINT_MAX)) (PreH13 : ((-1) <= (Idx (ip)))) (PreH14 : ((Idx (ip)) < jp)) (PreH15 : (0 <= jp)) (PreH16 : (1 <= k)) (PreH17 : (k <= p)) (PreH18 : ((jp + k ) <= l)) (PreH19 : (p <= l)) (PreH20 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH21 : (0 <= ((Idx (ip)) + k ))) (PreH22 : (((Idx (ip)) + k ) < l)) (PreH23 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH24 : (Prepared ns l bs_3 sh_3 )) (PreH25 : (Suffix ns 1 ms p0 )) (PreH26 : (Scan ns (-1) l ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l_2 = (Zlength (ns)))) (PreH34 : (l_2 <= (Zlength (hs)))) (PreH35 : (Prepared ns l_2 bs_2 sh_2 )) (PreH36 : (Suffix ns 1 ip_2 p_2 )) ,
  ((p + (Cut (ip)) ) <= l)
.

Definition twoway_strstr_entail_wit_12_1_split_goal_3 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l_2: Z) (p_2: Z) (ip_2: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l: Z) (PreH1 : ((unsigned_last_nbits ((ip + 1 )) (32)) > (unsigned_last_nbits ((ms + 1 )) (32)))) (PreH2 : ((jp + k ) >= l)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : (0 <= ip)) (PreH12 : (ip <= UINT_MAX)) (PreH13 : ((-1) <= (Idx (ip)))) (PreH14 : ((Idx (ip)) < jp)) (PreH15 : (0 <= jp)) (PreH16 : (1 <= k)) (PreH17 : (k <= p)) (PreH18 : ((jp + k ) <= l)) (PreH19 : (p <= l)) (PreH20 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH21 : (0 <= ((Idx (ip)) + k ))) (PreH22 : (((Idx (ip)) + k ) < l)) (PreH23 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH24 : (Prepared ns l bs_3 sh_3 )) (PreH25 : (Suffix ns 1 ms p0 )) (PreH26 : (Scan ns (-1) l ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l_2 = (Zlength (ns)))) (PreH34 : (l_2 <= (Zlength (hs)))) (PreH35 : (Prepared ns l_2 bs_2 sh_2 )) (PreH36 : (Suffix ns 1 ip_2 p_2 )) ,
  ((Cut (ip)) < l)
.

Definition twoway_strstr_entail_wit_12_1_split_goal_4 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l_2: Z) (p_2: Z) (ip_2: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l: Z) (PreH1 : ((unsigned_last_nbits ((ip + 1 )) (32)) > (unsigned_last_nbits ((ms + 1 )) (32)))) (PreH2 : ((jp + k ) >= l)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : (0 <= ip)) (PreH12 : (ip <= UINT_MAX)) (PreH13 : ((-1) <= (Idx (ip)))) (PreH14 : ((Idx (ip)) < jp)) (PreH15 : (0 <= jp)) (PreH16 : (1 <= k)) (PreH17 : (k <= p)) (PreH18 : ((jp + k ) <= l)) (PreH19 : (p <= l)) (PreH20 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH21 : (0 <= ((Idx (ip)) + k ))) (PreH22 : (((Idx (ip)) + k ) < l)) (PreH23 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH24 : (Prepared ns l bs_3 sh_3 )) (PreH25 : (Suffix ns 1 ms p0 )) (PreH26 : (Scan ns (-1) l ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l_2 = (Zlength (ns)))) (PreH34 : (l_2 <= (Zlength (hs)))) (PreH35 : (Prepared ns l_2 bs_2 sh_2 )) (PreH36 : (Suffix ns 1 ip_2 p_2 )) ,
  (0 <= (Cut (ip)))
.

Definition twoway_strstr_entail_wit_12_1_split_goal_5 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l_2: Z) (p_2: Z) (ip_2: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l: Z) (PreH1 : ((unsigned_last_nbits ((ip + 1 )) (32)) > (unsigned_last_nbits ((ms + 1 )) (32)))) (PreH2 : ((jp + k ) >= l)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : (0 <= ip)) (PreH12 : (ip <= UINT_MAX)) (PreH13 : ((-1) <= (Idx (ip)))) (PreH14 : ((Idx (ip)) < jp)) (PreH15 : (0 <= jp)) (PreH16 : (1 <= k)) (PreH17 : (k <= p)) (PreH18 : ((jp + k ) <= l)) (PreH19 : (p <= l)) (PreH20 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH21 : (0 <= ((Idx (ip)) + k ))) (PreH22 : (((Idx (ip)) + k ) < l)) (PreH23 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH24 : (Prepared ns l bs_3 sh_3 )) (PreH25 : (Suffix ns 1 ms p0 )) (PreH26 : (Scan ns (-1) l ip jp k p )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l_2 = (Zlength (ns)))) (PreH34 : (l_2 <= (Zlength (hs)))) (PreH35 : (Prepared ns l_2 bs_2 sh_2 )) (PreH36 : (Suffix ns 1 ip_2 p_2 )) ,
  (Candidate ns ip p )
.

Definition twoway_strstr_entail_wit_12_2 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l_2: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l: Z) (PreH1 : ((unsigned_last_nbits ((ip_2 + 1 )) (32)) <= (unsigned_last_nbits ((ms + 1 )) (32)))) (PreH2 : ((jp + k ) >= l)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : (0 <= ip_2)) (PreH12 : (ip_2 <= UINT_MAX)) (PreH13 : ((-1) <= (Idx (ip_2)))) (PreH14 : ((Idx (ip_2)) < jp)) (PreH15 : (0 <= jp)) (PreH16 : (1 <= k)) (PreH17 : (k <= p_2)) (PreH18 : ((jp + k ) <= l)) (PreH19 : (p_2 <= l)) (PreH20 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH21 : (0 <= ((Idx (ip_2)) + k ))) (PreH22 : (((Idx (ip_2)) + k ) < l)) (PreH23 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH24 : (Prepared ns l bs_3 sh_3 )) (PreH25 : (Suffix ns 1 ms p0 )) (PreH26 : (Scan ns (-1) l ip_2 jp k p_2 )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l_2 = (Zlength (ns)))) (PreH34 : (l_2 <= (Zlength (hs)))) (PreH35 : (Prepared ns l_2 bs_2 sh_2 )) (PreH36 : (Suffix ns 1 ip p )) ,
  ((( &( "ip" ) )) # UInt  |-> ip_2)
  **  ((( &( "jp" ) )) # UInt  |-> jp)
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  ((( &( "p0" ) )) # UInt  |-> p0)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_3 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_3 )
  **  ((( &( "mem" ) )) # UInt  |-> p_2)
  **  ((( &( "mem0" ) )) # UInt  |-> ms)
|--
  EX (bs: (@list Z))  (sh: (@list Z)) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (Candidate ns ms p0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p0) ” 
  &&  “ ((p0 + (Cut (ms)) ) <= l) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
) \/
(
forall (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l_2: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l: Z) (PreH1 : ((unsigned_last_nbits ((ip_2 + 1 )) (32)) <= (unsigned_last_nbits ((ms + 1 )) (32)))) (PreH2 : ((jp + k ) >= l)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : (0 <= ip_2)) (PreH12 : (ip_2 <= UINT_MAX)) (PreH13 : ((-1) <= (Idx (ip_2)))) (PreH14 : ((Idx (ip_2)) < jp)) (PreH15 : (0 <= jp)) (PreH16 : (1 <= k)) (PreH17 : (k <= p_2)) (PreH18 : ((jp + k ) <= l)) (PreH19 : (p_2 <= l)) (PreH20 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH21 : (0 <= ((Idx (ip_2)) + k ))) (PreH22 : (((Idx (ip_2)) + k ) < l)) (PreH23 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH24 : (Prepared ns l bs_3 sh_3 )) (PreH25 : (Suffix ns 1 ms p0 )) (PreH26 : (Scan ns (-1) l ip_2 jp k p_2 )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l_2 = (Zlength (ns)))) (PreH34 : (l_2 <= (Zlength (hs)))) (PreH35 : (Prepared ns l_2 bs_2 sh_2 )) (PreH36 : (Suffix ns 1 ip p )) ,
  TT && emp 
|--
  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ ((p0 + (Cut (ms)) ) <= l) ” 
  &&  “ (1 <= p0) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ (Candidate ns ms p0 ) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_12_2_split_goal_1 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l_2: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l: Z) (PreH1 : ((unsigned_last_nbits ((ip_2 + 1 )) (32)) <= (unsigned_last_nbits ((ms + 1 )) (32)))) (PreH2 : ((jp + k ) >= l)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : (0 <= ip_2)) (PreH12 : (ip_2 <= UINT_MAX)) (PreH13 : ((-1) <= (Idx (ip_2)))) (PreH14 : ((Idx (ip_2)) < jp)) (PreH15 : (0 <= jp)) (PreH16 : (1 <= k)) (PreH17 : (k <= p_2)) (PreH18 : ((jp + k ) <= l)) (PreH19 : (p_2 <= l)) (PreH20 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH21 : (0 <= ((Idx (ip_2)) + k ))) (PreH22 : (((Idx (ip_2)) + k ) < l)) (PreH23 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH24 : (Prepared ns l bs_3 sh_3 )) (PreH25 : (Suffix ns 1 ms p0 )) (PreH26 : (Scan ns (-1) l ip_2 jp k p_2 )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l_2 = (Zlength (ns)))) (PreH34 : (l_2 <= (Zlength (hs)))) (PreH35 : (Prepared ns l_2 bs_2 sh_2 )) (PreH36 : (Suffix ns 1 ip p )) ,
  ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))
.

Definition twoway_strstr_entail_wit_12_2_split_goal_2 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l_2: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l: Z) (PreH1 : ((unsigned_last_nbits ((ip_2 + 1 )) (32)) <= (unsigned_last_nbits ((ms + 1 )) (32)))) (PreH2 : ((jp + k ) >= l)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : (0 <= ip_2)) (PreH12 : (ip_2 <= UINT_MAX)) (PreH13 : ((-1) <= (Idx (ip_2)))) (PreH14 : ((Idx (ip_2)) < jp)) (PreH15 : (0 <= jp)) (PreH16 : (1 <= k)) (PreH17 : (k <= p_2)) (PreH18 : ((jp + k ) <= l)) (PreH19 : (p_2 <= l)) (PreH20 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH21 : (0 <= ((Idx (ip_2)) + k ))) (PreH22 : (((Idx (ip_2)) + k ) < l)) (PreH23 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH24 : (Prepared ns l bs_3 sh_3 )) (PreH25 : (Suffix ns 1 ms p0 )) (PreH26 : (Scan ns (-1) l ip_2 jp k p_2 )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l_2 = (Zlength (ns)))) (PreH34 : (l_2 <= (Zlength (hs)))) (PreH35 : (Prepared ns l_2 bs_2 sh_2 )) (PreH36 : (Suffix ns 1 ip p )) ,
  ((p0 + (Cut (ms)) ) <= l)
.

Definition twoway_strstr_entail_wit_12_2_split_goal_3 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l_2: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l: Z) (PreH1 : ((unsigned_last_nbits ((ip_2 + 1 )) (32)) <= (unsigned_last_nbits ((ms + 1 )) (32)))) (PreH2 : ((jp + k ) >= l)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : (0 <= ip_2)) (PreH12 : (ip_2 <= UINT_MAX)) (PreH13 : ((-1) <= (Idx (ip_2)))) (PreH14 : ((Idx (ip_2)) < jp)) (PreH15 : (0 <= jp)) (PreH16 : (1 <= k)) (PreH17 : (k <= p_2)) (PreH18 : ((jp + k ) <= l)) (PreH19 : (p_2 <= l)) (PreH20 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH21 : (0 <= ((Idx (ip_2)) + k ))) (PreH22 : (((Idx (ip_2)) + k ) < l)) (PreH23 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH24 : (Prepared ns l bs_3 sh_3 )) (PreH25 : (Suffix ns 1 ms p0 )) (PreH26 : (Scan ns (-1) l ip_2 jp k p_2 )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l_2 = (Zlength (ns)))) (PreH34 : (l_2 <= (Zlength (hs)))) (PreH35 : (Prepared ns l_2 bs_2 sh_2 )) (PreH36 : (Suffix ns 1 ip p )) ,
  (1 <= p0)
.

Definition twoway_strstr_entail_wit_12_2_split_goal_4 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l_2: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l: Z) (PreH1 : ((unsigned_last_nbits ((ip_2 + 1 )) (32)) <= (unsigned_last_nbits ((ms + 1 )) (32)))) (PreH2 : ((jp + k ) >= l)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : (0 <= ip_2)) (PreH12 : (ip_2 <= UINT_MAX)) (PreH13 : ((-1) <= (Idx (ip_2)))) (PreH14 : ((Idx (ip_2)) < jp)) (PreH15 : (0 <= jp)) (PreH16 : (1 <= k)) (PreH17 : (k <= p_2)) (PreH18 : ((jp + k ) <= l)) (PreH19 : (p_2 <= l)) (PreH20 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH21 : (0 <= ((Idx (ip_2)) + k ))) (PreH22 : (((Idx (ip_2)) + k ) < l)) (PreH23 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH24 : (Prepared ns l bs_3 sh_3 )) (PreH25 : (Suffix ns 1 ms p0 )) (PreH26 : (Scan ns (-1) l ip_2 jp k p_2 )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l_2 = (Zlength (ns)))) (PreH34 : (l_2 <= (Zlength (hs)))) (PreH35 : (Prepared ns l_2 bs_2 sh_2 )) (PreH36 : (Suffix ns 1 ip p )) ,
  ((Cut (ms)) < l)
.

Definition twoway_strstr_entail_wit_12_2_split_goal_5 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l_2: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l: Z) (PreH1 : ((unsigned_last_nbits ((ip_2 + 1 )) (32)) <= (unsigned_last_nbits ((ms + 1 )) (32)))) (PreH2 : ((jp + k ) >= l)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : (0 <= ip_2)) (PreH12 : (ip_2 <= UINT_MAX)) (PreH13 : ((-1) <= (Idx (ip_2)))) (PreH14 : ((Idx (ip_2)) < jp)) (PreH15 : (0 <= jp)) (PreH16 : (1 <= k)) (PreH17 : (k <= p_2)) (PreH18 : ((jp + k ) <= l)) (PreH19 : (p_2 <= l)) (PreH20 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH21 : (0 <= ((Idx (ip_2)) + k ))) (PreH22 : (((Idx (ip_2)) + k ) < l)) (PreH23 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH24 : (Prepared ns l bs_3 sh_3 )) (PreH25 : (Suffix ns 1 ms p0 )) (PreH26 : (Scan ns (-1) l ip_2 jp k p_2 )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l_2 = (Zlength (ns)))) (PreH34 : (l_2 <= (Zlength (hs)))) (PreH35 : (Prepared ns l_2 bs_2 sh_2 )) (PreH36 : (Suffix ns 1 ip p )) ,
  (0 <= (Cut (ms)))
.

Definition twoway_strstr_entail_wit_12_2_split_goal_6 := 
forall (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l_2: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_3: (@list Z)) (sh_3: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l: Z) (PreH1 : ((unsigned_last_nbits ((ip_2 + 1 )) (32)) <= (unsigned_last_nbits ((ms + 1 )) (32)))) (PreH2 : ((jp + k ) >= l)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : (0 <= ip_2)) (PreH12 : (ip_2 <= UINT_MAX)) (PreH13 : ((-1) <= (Idx (ip_2)))) (PreH14 : ((Idx (ip_2)) < jp)) (PreH15 : (0 <= jp)) (PreH16 : (1 <= k)) (PreH17 : (k <= p_2)) (PreH18 : ((jp + k ) <= l)) (PreH19 : (p_2 <= l)) (PreH20 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH21 : (0 <= ((Idx (ip_2)) + k ))) (PreH22 : (((Idx (ip_2)) + k ) < l)) (PreH23 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH24 : (Prepared ns l bs_3 sh_3 )) (PreH25 : (Suffix ns 1 ms p0 )) (PreH26 : (Scan ns (-1) l ip_2 jp k p_2 )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l_2 = (Zlength (ns)))) (PreH34 : (l_2 <= (Zlength (hs)))) (PreH35 : (Prepared ns l_2 bs_2 sh_2 )) (PreH36 : (Suffix ns 1 ip p )) ,
  (Candidate ns ms p0 )
.

Definition twoway_strstr_entail_wit_13_1 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ms: Z) (off: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off * sizeof(UCHAR))))) (PreH3 : (0 <= off)) (PreH4 : ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 ))) (PreH5 : ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) = (sublist (off) ((off + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z))))))))) (PreH6 : (nonzero_bytes hs )) (PreH7 : (nonzero_bytes ns )) (PreH8 : (5 <= (Zlength (ns)))) (PreH9 : (4 <= (Zlength (hs)))) (PreH10 : ((Zlength (ns)) <= UINT_MAX)) (PreH11 : ((Zlength (hs)) <= UINT_MAX)) (PreH12 : (l = (Zlength (ns)))) (PreH13 : (l <= (Zlength (hs)))) (PreH14 : (Prepared ns l bs sh )) (PreH15 : (Candidate ns ms p )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : ((p + (Cut (ms)) ) <= l)) (PreH20 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH21 : (retval = 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (retval = 0) ” 
  &&  “ ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (0 <= off) ” 
  &&  “ ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 )) ” 
  &&  “ ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) = (sublist (off) ((off + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z)))))))) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (Candidate ns ms p ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ ((p + (Cut (ms)) ) <= l) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (retval = 0) ”
  &&  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_entail_wit_13_2 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ms: Z) (off_2: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off_2 * sizeof(UCHAR))))) (PreH3 : (0 <= off_2)) (PreH4 : ((off_2 + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 ))) (PreH5 : ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) <> (sublist (off_2) ((off_2 + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z))))))))) (PreH6 : (nonzero_bytes hs )) (PreH7 : (nonzero_bytes ns )) (PreH8 : (5 <= (Zlength (ns)))) (PreH9 : (4 <= (Zlength (hs)))) (PreH10 : ((Zlength (ns)) <= UINT_MAX)) (PreH11 : ((Zlength (hs)) <= UINT_MAX)) (PreH12 : (l = (Zlength (ns)))) (PreH13 : (l <= (Zlength (hs)))) (PreH14 : (Prepared ns l bs sh )) (PreH15 : (Candidate ns ms p )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : ((p + (Cut (ms)) ) <= l)) (PreH20 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH21 : (retval_2 = 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  EX (off: Z)  (retval: Z) ,
  “ (retval = 0) ” 
  &&  “ ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (0 <= off) ” 
  &&  “ ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 )) ” 
  &&  “ ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) = (sublist (off) ((off + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z)))))))) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (Candidate ns ms p ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ ((p + (Cut (ms)) ) <= l) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (retval = 0) ”
  &&  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_entail_wit_14_1 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ms: Z) (off_2: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off_2 * sizeof(UCHAR))))) (PreH3 : (0 <= off_2)) (PreH4 : ((off_2 + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 ))) (PreH5 : ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) = (sublist (off_2) ((off_2 + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z))))))))) (PreH6 : (nonzero_bytes hs )) (PreH7 : (nonzero_bytes ns )) (PreH8 : (5 <= (Zlength (ns)))) (PreH9 : (4 <= (Zlength (hs)))) (PreH10 : ((Zlength (ns)) <= UINT_MAX)) (PreH11 : ((Zlength (hs)) <= UINT_MAX)) (PreH12 : (l = (Zlength (ns)))) (PreH13 : (l <= (Zlength (hs)))) (PreH14 : (Prepared ns l bs sh )) (PreH15 : (Candidate ns ms p )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : ((p + (Cut (ms)) ) <= l)) (PreH20 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH21 : (retval_2 <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  EX (off: Z)  (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (0 <= off) ” 
  &&  “ ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 )) ” 
  &&  “ ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) <> (sublist (off) ((off + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z)))))))) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (Candidate ns ms p ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ ((p + (Cut (ms)) ) <= l) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (retval <> 0) ”
  &&  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_entail_wit_14_2 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ms: Z) (off: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off * sizeof(UCHAR))))) (PreH3 : (0 <= off)) (PreH4 : ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 ))) (PreH5 : ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) <> (sublist (off) ((off + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z))))))))) (PreH6 : (nonzero_bytes hs )) (PreH7 : (nonzero_bytes ns )) (PreH8 : (5 <= (Zlength (ns)))) (PreH9 : (4 <= (Zlength (hs)))) (PreH10 : ((Zlength (ns)) <= UINT_MAX)) (PreH11 : ((Zlength (hs)) <= UINT_MAX)) (PreH12 : (l = (Zlength (ns)))) (PreH13 : (l <= (Zlength (hs)))) (PreH14 : (Prepared ns l bs sh )) (PreH15 : (Candidate ns ms p )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : ((p + (Cut (ms)) ) <= l)) (PreH20 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH21 : (retval <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (retval <> 0) ” 
  &&  “ ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (0 <= off) ” 
  &&  “ ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 )) ” 
  &&  “ ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) <> (sublist (off) ((off + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z)))))))) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (Candidate ns ms p ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ ((p + (Cut (ms)) ) <= l) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (retval <> 0) ”
  &&  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_entail_wit_15_1 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l: Z) (p: Z) (ms: Z) (off_2: Z) (retval: Z) (PreH1 : (ms > (unsigned_last_nbits (((unsigned_last_nbits ((l - ms )) (32)) - 1 )) (32)))) (PreH2 : (retval <> 0)) (PreH3 : ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off_2 * sizeof(UCHAR))))) (PreH4 : (0 <= off_2)) (PreH5 : ((off_2 + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 ))) (PreH6 : ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) <> (sublist (off_2) ((off_2 + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z))))))))) (PreH7 : (nonzero_bytes hs )) (PreH8 : (nonzero_bytes ns )) (PreH9 : (5 <= (Zlength (ns)))) (PreH10 : (4 <= (Zlength (hs)))) (PreH11 : ((Zlength (ns)) <= UINT_MAX)) (PreH12 : ((Zlength (hs)) <= UINT_MAX)) (PreH13 : (l = (Zlength (ns)))) (PreH14 : (l <= (Zlength (hs)))) (PreH15 : (Prepared ns l bs_2 sh_2 )) (PreH16 : (Candidate ns ms p )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : ((p + (Cut (ms)) ) <= l)) (PreH21 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH22 : (retval <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h_pre = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (h_pre = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms (unsigned_last_nbits ((ms + 1 )) (32)) 0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= (unsigned_last_nbits ((ms + 1 )) (32))) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) <= l) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < l) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (Memory 0 0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 0 ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h_pre (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
) \/
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l: Z) (p: Z) (ms: Z) (off_2: Z) (retval: Z) (PreH1 : (ms > (unsigned_last_nbits (((unsigned_last_nbits ((l - ms )) (32)) - 1 )) (32)))) (PreH2 : (retval <> 0)) (PreH3 : ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off_2 * sizeof(UCHAR))))) (PreH4 : (0 <= off_2)) (PreH5 : ((off_2 + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 ))) (PreH6 : ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) <> (sublist (off_2) ((off_2 + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z))))))))) (PreH7 : (nonzero_bytes hs )) (PreH8 : (nonzero_bytes ns )) (PreH9 : (5 <= (Zlength (ns)))) (PreH10 : (4 <= (Zlength (hs)))) (PreH11 : ((Zlength (ns)) <= UINT_MAX)) (PreH12 : ((Zlength (hs)) <= UINT_MAX)) (PreH13 : (l = (Zlength (ns)))) (PreH14 : (l <= (Zlength (hs)))) (PreH15 : (Prepared ns l bs_2 sh_2 )) (PreH16 : (Candidate ns ms p )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : ((p + (Cut (ms)) ) <= l)) (PreH21 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH22 : (retval <> 0)) ,
  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
|--
  EX (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h_pre = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (h_pre = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms (unsigned_last_nbits ((ms + 1 )) (32)) 0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= (unsigned_last_nbits ((ms + 1 )) (32))) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) <= l) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < l) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (Memory 0 0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 0 ) ” 
  &&  “ ((Zlength (bs_2)) = 8) ” 
  &&  “ ((Zlength (sh_2)) = 256) ” 
  &&  “ (Prepared ns l bs_2 sh_2 ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h_pre (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
).

Definition twoway_strstr_entail_wit_15_2 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l: Z) (p: Z) (ms: Z) (off_2: Z) (retval: Z) (PreH1 : (ms <= (unsigned_last_nbits (((unsigned_last_nbits ((l - ms )) (32)) - 1 )) (32)))) (PreH2 : (retval <> 0)) (PreH3 : ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off_2 * sizeof(UCHAR))))) (PreH4 : (0 <= off_2)) (PreH5 : ((off_2 + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 ))) (PreH6 : ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) <> (sublist (off_2) ((off_2 + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z))))))))) (PreH7 : (nonzero_bytes hs )) (PreH8 : (nonzero_bytes ns )) (PreH9 : (5 <= (Zlength (ns)))) (PreH10 : (4 <= (Zlength (hs)))) (PreH11 : ((Zlength (ns)) <= UINT_MAX)) (PreH12 : ((Zlength (hs)) <= UINT_MAX)) (PreH13 : (l = (Zlength (ns)))) (PreH14 : (l <= (Zlength (hs)))) (PreH15 : (Prepared ns l bs_2 sh_2 )) (PreH16 : (Candidate ns ms p )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : ((p + (Cut (ms)) ) <= l)) (PreH21 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH22 : (retval <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h_pre = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (h_pre = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((l - ms )) (32)) - 1 )) (32)) + 1 )) (32)) 0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((l - ms )) (32)) - 1 )) (32)) + 1 )) (32))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((l - ms )) (32)) - 1 )) (32)) + 1 )) (32)) <= l) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < l) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (Memory 0 0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 0 ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h_pre (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
) \/
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l: Z) (p: Z) (ms: Z) (off_2: Z) (retval: Z) (PreH1 : (ms <= (unsigned_last_nbits (((unsigned_last_nbits ((l - ms )) (32)) - 1 )) (32)))) (PreH2 : (retval <> 0)) (PreH3 : ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off_2 * sizeof(UCHAR))))) (PreH4 : (0 <= off_2)) (PreH5 : ((off_2 + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 ))) (PreH6 : ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) <> (sublist (off_2) ((off_2 + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z))))))))) (PreH7 : (nonzero_bytes hs )) (PreH8 : (nonzero_bytes ns )) (PreH9 : (5 <= (Zlength (ns)))) (PreH10 : (4 <= (Zlength (hs)))) (PreH11 : ((Zlength (ns)) <= UINT_MAX)) (PreH12 : ((Zlength (hs)) <= UINT_MAX)) (PreH13 : (l = (Zlength (ns)))) (PreH14 : (l <= (Zlength (hs)))) (PreH15 : (Prepared ns l bs_2 sh_2 )) (PreH16 : (Candidate ns ms p )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : ((p + (Cut (ms)) ) <= l)) (PreH21 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH22 : (retval <> 0)) ,
  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
|--
  EX (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h_pre = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (h_pre = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((l - ms )) (32)) - 1 )) (32)) + 1 )) (32)) 0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((l - ms )) (32)) - 1 )) (32)) + 1 )) (32))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((l - ms )) (32)) - 1 )) (32)) + 1 )) (32)) <= l) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < l) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (Memory 0 0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 0 ) ” 
  &&  “ ((Zlength (bs_2)) = 8) ” 
  &&  “ ((Zlength (sh_2)) = 256) ” 
  &&  “ (Prepared ns l bs_2 sh_2 ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h_pre (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
).

Definition twoway_strstr_entail_wit_15_3 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l: Z) (p: Z) (ms: Z) (off_2: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off_2 * sizeof(UCHAR))))) (PreH3 : (0 <= off_2)) (PreH4 : ((off_2 + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 ))) (PreH5 : ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) = (sublist (off_2) ((off_2 + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z))))))))) (PreH6 : (nonzero_bytes hs )) (PreH7 : (nonzero_bytes ns )) (PreH8 : (5 <= (Zlength (ns)))) (PreH9 : (4 <= (Zlength (hs)))) (PreH10 : ((Zlength (ns)) <= UINT_MAX)) (PreH11 : ((Zlength (hs)) <= UINT_MAX)) (PreH12 : (l = (Zlength (ns)))) (PreH13 : (l <= (Zlength (hs)))) (PreH14 : (Prepared ns l bs_2 sh_2 )) (PreH15 : (Candidate ns ms p )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : ((p + (Cut (ms)) ) <= l)) (PreH20 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH21 : (retval = 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h_pre = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (h_pre = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p (l - p ) ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= (l - p )) ” 
  &&  “ ((l - p ) < l) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (l - p )) ” 
  &&  “ (Memory 0 (l - p ) ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 0 ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h_pre (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
) \/
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (l: Z) (p: Z) (ms: Z) (off_2: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off_2 * sizeof(UCHAR))))) (PreH3 : (0 <= off_2)) (PreH4 : ((off_2 + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 ))) (PreH5 : ((sublist (0) ((unsigned_last_nbits ((ms + 1 )) (32))) ((app (ns) ((cons (0) ((@nil Z))))))) = (sublist (off_2) ((off_2 + (unsigned_last_nbits ((ms + 1 )) (32)) )) ((app (ns) ((cons (0) ((@nil Z))))))))) (PreH6 : (nonzero_bytes hs )) (PreH7 : (nonzero_bytes ns )) (PreH8 : (5 <= (Zlength (ns)))) (PreH9 : (4 <= (Zlength (hs)))) (PreH10 : ((Zlength (ns)) <= UINT_MAX)) (PreH11 : ((Zlength (hs)) <= UINT_MAX)) (PreH12 : (l = (Zlength (ns)))) (PreH13 : (l <= (Zlength (hs)))) (PreH14 : (Prepared ns l bs_2 sh_2 )) (PreH15 : (Candidate ns ms p )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : ((p + (Cut (ms)) ) <= l)) (PreH20 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH21 : (retval = 0)) ,
  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
|--
  EX (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h_pre = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (h_pre = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p (l - p ) ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= (l - p )) ” 
  &&  “ ((l - p ) < l) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (l - p )) ” 
  &&  “ (Memory 0 (l - p ) ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 0 ) ” 
  &&  “ ((Zlength (bs_2)) = 8) ” 
  &&  “ ((Zlength (sh_2)) = 256) ” 
  &&  “ (Prepared ns l bs_2 sh_2 ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h_pre (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
).

Definition twoway_strstr_entail_wit_16 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off_2)) (PreH10 : (off_2 <= ending_2)) (PreH11 : (ending_2 <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off_2 )) (PreH26 : (EqRange hs ns off_2 0 mem )) (PreH27 : ((Zlength (bs_2)) = 8)) (PreH28 : ((Zlength (sh_2)) = 256)) (PreH29 : (Prepared ns l bs_2 sh_2 )) ,
  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
) \/
(
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off_2)) (PreH10 : (off_2 <= ending_2)) (PreH11 : (ending_2 <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off_2 )) (PreH26 : (EqRange hs ns off_2 0 mem )) (PreH27 : ((Zlength (bs_2)) = 8)) (PreH28 : ((Zlength (sh_2)) = 256)) (PreH29 : (Prepared ns l bs_2 sh_2 )) ,
  TT && emp 
|--
  EX (ending: Z) ,
  “ (off_2 <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ ((h_pre + (ending_2 * sizeof(UCHAR))) = (h_pre + (ending * sizeof(UCHAR)))) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_17 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh_2: (@list Z)) (bs_2: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending_2: Z) (off_2: Z) (l: Z) (PreH1 : ((unsigned_last_nbits (((z - h ) ÷ sizeof(UCHAR) )) (32)) < l)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off_2)) (PreH11 : (off_2 <= ending_2)) (PreH12 : (ending_2 <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off_2 )) (PreH27 : (EqRange hs ns off_2 0 mem )) (PreH28 : ((Zlength (bs_2)) = 8)) (PreH29 : ((Zlength (sh_2)) = 256)) (PreH30 : (Prepared ns l bs_2 sh_2 )) ,
  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((Z.lor l 63) = (Grow (l))) ” 
  &&  “ (nonzero_bytes (sublist (ending) ((Zlength (hs))) (hs)) ) ” 
  &&  “ ((Zlength ((sublist (ending) ((Zlength (hs))) (hs)))) = ((Zlength (hs)) - ending )) ”
  &&  (UCharArray.full h_pre ending (sublist (0) (ending) (hs)) )
  **  (UCharArray.full z ((Zlength ((sublist (ending) ((Zlength (hs))) (hs)))) + 1 ) (app ((sublist (ending) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
) \/
(
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh_2: (@list Z)) (bs_2: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending_2: Z) (off_2: Z) (l: Z) (PreH1 : ((unsigned_last_nbits (((z - h ) ÷ sizeof(UCHAR) )) (32)) < l)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off_2)) (PreH11 : (off_2 <= ending_2)) (PreH12 : (ending_2 <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off_2 )) (PreH27 : (EqRange hs ns off_2 0 mem )) (PreH28 : ((Zlength (bs_2)) = 8)) (PreH29 : ((Zlength (sh_2)) = 256)) (PreH30 : (Prepared ns l bs_2 sh_2 )) ,
  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
|--
  EX (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs_2)) = 8) ” 
  &&  “ ((Zlength (sh_2)) = 256) ” 
  &&  “ (Prepared ns l bs_2 sh_2 ) ” 
  &&  “ ((Z.lor l 63) = (Grow (l))) ” 
  &&  “ (nonzero_bytes (sublist (ending) ((Zlength (hs))) (hs)) ) ” 
  &&  “ ((Zlength ((sublist (ending) ((Zlength (hs))) (hs)))) = ((Zlength (hs)) - ending )) ”
  &&  (UCharArray.full h_pre ending (sublist (0) (ending) (hs)) )
  **  (UCharArray.full z ((Zlength ((sublist (ending) ((Zlength (hs))) (hs)))) + 1 ) (app ((sublist (ending) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
).

Definition twoway_strstr_entail_wit_18_1 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (grow: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (grow <= (Zlength ((sublist (ending_2) ((Zlength (hs))) (hs)))))) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (5 <= l)) (PreH11 : (0 <= off_2)) (PreH12 : (off_2 <= ending_2)) (PreH13 : (ending_2 <= (Zlength (hs)))) (PreH14 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH15 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH16 : (Plan ns ms p mem0 )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : (p <= l)) (PreH21 : (0 <= mem0)) (PreH22 : (mem0 < l)) (PreH23 : (0 <= mem)) (PreH24 : (mem <= mem0)) (PreH25 : (Memory mem mem0 )) (PreH26 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH27 : (NoEarlier hs ns off_2 )) (PreH28 : (EqRange hs ns off_2 0 mem )) (PreH29 : ((Zlength (bs_2)) = 8)) (PreH30 : ((Zlength (sh_2)) = 256)) (PreH31 : (Prepared ns l bs_2 sh_2 )) (PreH32 : (grow = (Grow (l)))) (PreH33 : (nonzero_bytes (sublist (ending_2) ((Zlength (hs))) (hs)) )) (PreH34 : ((Zlength ((sublist (ending_2) ((Zlength (hs))) (hs)))) = ((Zlength (hs)) - ending_2 ))) ,
  (UCharArray.full z ((Zlength ((sublist (ending_2) ((Zlength (hs))) (hs)))) + 1 ) (app ((sublist (ending_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ending_2 (sublist (0) (ending_2) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  (EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (grow = (Grow (l))) ” 
  &&  “ (retval = 0) ” 
  &&  “ (grow <= ((Zlength (hs)) - ending )) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh ))
  ||
  (EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (grow = (Grow (l))) ” 
  &&  “ (retval = (h_pre + ((Zlength (hs)) * sizeof(UCHAR)))) ” 
  &&  “ (((Zlength (hs)) - ending ) < grow) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh ))
.

Definition twoway_strstr_entail_wit_18_2 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (grow: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : ((Zlength ((sublist (ending_2) ((Zlength (hs))) (hs)))) < grow)) (PreH3 : (retval = (z + ((Zlength ((sublist (ending_2) ((Zlength (hs))) (hs)))) * sizeof(UCHAR))))) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l = (Zlength (ns)))) (PreH11 : (5 <= l)) (PreH12 : (0 <= off_2)) (PreH13 : (off_2 <= ending_2)) (PreH14 : (ending_2 <= (Zlength (hs)))) (PreH15 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH16 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH17 : (Plan ns ms p mem0 )) (PreH18 : (0 <= (Cut (ms)))) (PreH19 : ((Cut (ms)) < l)) (PreH20 : (1 <= p)) (PreH21 : (p <= l)) (PreH22 : (0 <= mem0)) (PreH23 : (mem0 < l)) (PreH24 : (0 <= mem)) (PreH25 : (mem <= mem0)) (PreH26 : (Memory mem mem0 )) (PreH27 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH28 : (NoEarlier hs ns off_2 )) (PreH29 : (EqRange hs ns off_2 0 mem )) (PreH30 : ((Zlength (bs_2)) = 8)) (PreH31 : ((Zlength (sh_2)) = 256)) (PreH32 : (Prepared ns l bs_2 sh_2 )) (PreH33 : (grow = (Grow (l)))) (PreH34 : (nonzero_bytes (sublist (ending_2) ((Zlength (hs))) (hs)) )) (PreH35 : ((Zlength ((sublist (ending_2) ((Zlength (hs))) (hs)))) = ((Zlength (hs)) - ending_2 ))) ,
  (UCharArray.full z ((Zlength ((sublist (ending_2) ((Zlength (hs))) (hs)))) + 1 ) (app ((sublist (ending_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ending_2 (sublist (0) (ending_2) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (grow = (Grow (l))) ” 
  &&  “ (retval = (h_pre + ((Zlength (hs)) * sizeof(UCHAR)))) ” 
  &&  “ (((Zlength (hs)) - ending ) < grow) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
) \/
(
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (grow: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : ((Zlength ((sublist (ending_2) ((Zlength (hs))) (hs)))) < grow)) (PreH3 : (retval = (z + ((Zlength ((sublist (ending_2) ((Zlength (hs))) (hs)))) * sizeof(UCHAR))))) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l = (Zlength (ns)))) (PreH11 : (5 <= l)) (PreH12 : (0 <= off_2)) (PreH13 : (off_2 <= ending_2)) (PreH14 : (ending_2 <= (Zlength (hs)))) (PreH15 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH16 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH17 : (Plan ns ms p mem0 )) (PreH18 : (0 <= (Cut (ms)))) (PreH19 : ((Cut (ms)) < l)) (PreH20 : (1 <= p)) (PreH21 : (p <= l)) (PreH22 : (0 <= mem0)) (PreH23 : (mem0 < l)) (PreH24 : (0 <= mem)) (PreH25 : (mem <= mem0)) (PreH26 : (Memory mem mem0 )) (PreH27 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH28 : (NoEarlier hs ns off_2 )) (PreH29 : (EqRange hs ns off_2 0 mem )) (PreH30 : ((Zlength (bs_2)) = 8)) (PreH31 : ((Zlength (sh_2)) = 256)) (PreH32 : (Prepared ns l bs_2 sh_2 )) (PreH33 : (grow = (Grow (l)))) (PreH34 : (nonzero_bytes (sublist (ending_2) ((Zlength (hs))) (hs)) )) (PreH35 : ((Zlength ((sublist (ending_2) ((Zlength (hs))) (hs)))) = ((Zlength (hs)) - ending_2 ))) ,
  (UCharArray.full z ((Zlength ((sublist (ending_2) ((Zlength (hs))) (hs)))) + 1 ) (app ((sublist (ending_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ending_2 (sublist (0) (ending_2) (hs)) )
|--
  EX (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs_2)) = 8) ” 
  &&  “ ((Zlength (sh_2)) = 256) ” 
  &&  “ (Prepared ns l bs_2 sh_2 ) ” 
  &&  “ (grow = (Grow (l))) ” 
  &&  “ (retval = (h_pre + ((Zlength (hs)) * sizeof(UCHAR)))) ” 
  &&  “ (((Zlength (hs)) - ending ) < grow) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
).

Definition twoway_strstr_entail_wit_19_1 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (grow: Z) (z2: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : (grow = (Grow (l)))) (PreH31 : (z2 = 0)) (PreH32 : (grow <= ((Zlength (hs)) - ending ))) (PreH33 : (z2 <> 0)) ,
  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (grow = (Grow (l))) ” 
  &&  “ (z2 = (h_pre + ((Zlength (hs)) * sizeof(UCHAR)))) ” 
  &&  “ (((Zlength (hs)) - ending ) < grow) ” 
  &&  “ (z2 <> 0) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_entail_wit_19_2 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (grow: Z) (z2: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : (grow = (Grow (l)))) (PreH31 : (z2 = (h_pre + ((Zlength (hs)) * sizeof(UCHAR))))) (PreH32 : (((Zlength (hs)) - ending ) < grow)) (PreH33 : (z2 <> 0)) ,
  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (grow = (Grow (l))) ” 
  &&  “ (z2 = (h_pre + ((Zlength (hs)) * sizeof(UCHAR)))) ” 
  &&  “ (((Zlength (hs)) - ending ) < grow) ” 
  &&  “ (z2 <> 0) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_entail_wit_20_1 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (grow: Z) (z2: Z) (PreH1 : ((unsigned_last_nbits (((z2 - h ) ÷ sizeof(UCHAR) )) (32)) >= l)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off_2)) (PreH11 : (off_2 <= ending_2)) (PreH12 : (ending_2 <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off_2 )) (PreH27 : (EqRange hs ns off_2 0 mem )) (PreH28 : ((Zlength (bs_2)) = 8)) (PreH29 : ((Zlength (sh_2)) = 256)) (PreH30 : (Prepared ns l bs_2 sh_2 )) (PreH31 : (grow = (Grow (l)))) (PreH32 : (z2 = (h_pre + ((Zlength (hs)) * sizeof(UCHAR))))) (PreH33 : (((Zlength (hs)) - ending_2 ) < grow)) (PreH34 : (z2 <> 0)) ,
  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z2 = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
) \/
(
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (grow: Z) (z2: Z) (PreH1 : ((unsigned_last_nbits (((z2 - h ) ÷ sizeof(UCHAR) )) (32)) >= l)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off_2)) (PreH11 : (off_2 <= ending_2)) (PreH12 : (ending_2 <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off_2 )) (PreH27 : (EqRange hs ns off_2 0 mem )) (PreH28 : ((Zlength (bs_2)) = 8)) (PreH29 : ((Zlength (sh_2)) = 256)) (PreH30 : (Prepared ns l bs_2 sh_2 )) (PreH31 : (grow = (Grow (l)))) (PreH32 : (z2 = (h_pre + ((Zlength (hs)) * sizeof(UCHAR))))) (PreH33 : (((Zlength (hs)) - ending_2 ) < grow)) (PreH34 : (z2 <> 0)) ,
  TT && emp 
|--
  EX (ending: Z) ,
  “ (off_2 <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ ((h_pre + ((Zlength (hs)) * sizeof(UCHAR))) = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ ((off_2 + (Zlength (ns)) ) <= ending) ” 
  &&  “ (0 <= (Znth (((Zlength (ns)) - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth (((Zlength (ns)) - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth (((Zlength (ns)) - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth (((Zlength (ns)) - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_20_2 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (grow: Z) (z2: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off_2)) (PreH10 : (off_2 <= ending_2)) (PreH11 : (ending_2 <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off_2 )) (PreH26 : (EqRange hs ns off_2 0 mem )) (PreH27 : ((Zlength (bs_2)) = 8)) (PreH28 : ((Zlength (sh_2)) = 256)) (PreH29 : (Prepared ns l bs_2 sh_2 )) (PreH30 : (grow = (Grow (l)))) (PreH31 : (z2 = 0)) (PreH32 : (grow <= ((Zlength (hs)) - ending_2 ))) (PreH33 : (z2 = 0)) ,
  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ ((z + (grow * sizeof(UCHAR))) = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
) \/
(
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (grow: Z) (z2: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off_2)) (PreH10 : (off_2 <= ending_2)) (PreH11 : (ending_2 <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off_2 )) (PreH26 : (EqRange hs ns off_2 0 mem )) (PreH27 : ((Zlength (bs_2)) = 8)) (PreH28 : ((Zlength (sh_2)) = 256)) (PreH29 : (Prepared ns l bs_2 sh_2 )) (PreH30 : (grow = (Grow (l)))) (PreH31 : (z2 = 0)) (PreH32 : (grow <= ((Zlength (hs)) - ending_2 ))) (PreH33 : (z2 = 0)) ,
  TT && emp 
|--
  EX (ending: Z) ,
  “ (off_2 <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (((h_pre + (ending_2 * sizeof(UCHAR))) + ((Grow (l)) * sizeof(UCHAR))) = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ ((off_2 + (Zlength (ns)) ) <= ending) ” 
  &&  “ (0 <= (Znth (((Zlength (ns)) - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth (((Zlength (ns)) - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth (((Zlength (ns)) - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth (((Zlength (ns)) - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_20_3 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (grow: Z) (z2: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off_2)) (PreH10 : (off_2 <= ending_2)) (PreH11 : (ending_2 <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off_2 )) (PreH26 : (EqRange hs ns off_2 0 mem )) (PreH27 : ((Zlength (bs_2)) = 8)) (PreH28 : ((Zlength (sh_2)) = 256)) (PreH29 : (Prepared ns l bs_2 sh_2 )) (PreH30 : (grow = (Grow (l)))) (PreH31 : (z2 = (h_pre + ((Zlength (hs)) * sizeof(UCHAR))))) (PreH32 : (((Zlength (hs)) - ending_2 ) < grow)) (PreH33 : (z2 = 0)) ,
  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ ((z + (grow * sizeof(UCHAR))) = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
) \/
(
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (grow: Z) (z2: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off_2)) (PreH10 : (off_2 <= ending_2)) (PreH11 : (ending_2 <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off_2 )) (PreH26 : (EqRange hs ns off_2 0 mem )) (PreH27 : ((Zlength (bs_2)) = 8)) (PreH28 : ((Zlength (sh_2)) = 256)) (PreH29 : (Prepared ns l bs_2 sh_2 )) (PreH30 : (grow = (Grow (l)))) (PreH31 : (z2 = (h_pre + ((Zlength (hs)) * sizeof(UCHAR))))) (PreH32 : (((Zlength (hs)) - ending_2 ) < grow)) (PreH33 : (z2 = 0)) ,
  TT && emp 
|--
  EX (ending: Z) ,
  “ (off_2 <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (((h_pre + (ending_2 * sizeof(UCHAR))) + ((Grow (l)) * sizeof(UCHAR))) = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ ((off_2 + (Zlength (ns)) ) <= ending) ” 
  &&  “ (0 <= (Znth (((Zlength (ns)) - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth (((Zlength (ns)) - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth (((Zlength (ns)) - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth (((Zlength (ns)) - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_20_4 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh_2: (@list Z)) (bs_2: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending_2: Z) (off_2: Z) (l: Z) (PreH1 : ((unsigned_last_nbits (((z - h ) ÷ sizeof(UCHAR) )) (32)) >= l)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off_2)) (PreH11 : (off_2 <= ending_2)) (PreH12 : (ending_2 <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off_2 )) (PreH27 : (EqRange hs ns off_2 0 mem )) (PreH28 : ((Zlength (bs_2)) = 8)) (PreH29 : ((Zlength (sh_2)) = 256)) (PreH30 : (Prepared ns l bs_2 sh_2 )) ,
  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
) \/
(
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh_2: (@list Z)) (bs_2: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending_2: Z) (off_2: Z) (l: Z) (PreH1 : ((unsigned_last_nbits (((z - h ) ÷ sizeof(UCHAR) )) (32)) >= l)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off_2)) (PreH11 : (off_2 <= ending_2)) (PreH12 : (ending_2 <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off_2 )) (PreH27 : (EqRange hs ns off_2 0 mem )) (PreH28 : ((Zlength (bs_2)) = 8)) (PreH29 : ((Zlength (sh_2)) = 256)) (PreH30 : (Prepared ns l bs_2 sh_2 )) ,
  TT && emp 
|--
  EX (ending: Z) ,
  “ (off_2 <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ ((h_pre + (ending_2 * sizeof(UCHAR))) = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ ((off_2 + (Zlength (ns)) ) <= ending) ” 
  &&  “ (0 <= (Znth (((Zlength (ns)) - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth (((Zlength (ns)) - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth (((Zlength (ns)) - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth (((Zlength (ns)) - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_21_1 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : ((unsigned_last_nbits ((ms + 1 )) (32)) > mem)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off_2)) (PreH11 : (off_2 <= ending_2)) (PreH12 : (ending_2 <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off_2 )) (PreH27 : (EqRange hs ns off_2 0 mem )) (PreH28 : ((Zlength (bs_2)) = 8)) (PreH29 : ((Zlength (sh_2)) = 256)) (PreH30 : (Prepared ns l bs_2 sh_2 )) (PreH31 : ((off_2 + l ) <= ending_2)) (PreH32 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH33 : ((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH34 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH35 : (((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH36 : ((Z.land (Znth ((Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs_2 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32))) <> 0)) (PreH37 : ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh_2 0) )) (32)) = 0)) ,
  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
  **  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
|--
  EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= (unsigned_last_nbits ((ms + 1 )) (32))) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) <= l) ” 
  &&  “ ((Cut (ms)) <= (unsigned_last_nbits ((ms + 1 )) (32))) ” 
  &&  “ (mem <= (unsigned_last_nbits ((ms + 1 )) (32))) ” 
  &&  “ (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) (unsigned_last_nbits ((ms + 1 )) (32)) ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
) \/
(
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : ((unsigned_last_nbits ((ms + 1 )) (32)) > mem)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off_2)) (PreH11 : (off_2 <= ending_2)) (PreH12 : (ending_2 <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off_2 )) (PreH27 : (EqRange hs ns off_2 0 mem )) (PreH28 : ((Zlength (bs_2)) = 8)) (PreH29 : ((Zlength (sh_2)) = 256)) (PreH30 : (Prepared ns l bs_2 sh_2 )) (PreH31 : ((off_2 + l ) <= ending_2)) (PreH32 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH33 : ((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH34 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH35 : (((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH36 : ((Z.land (Znth ((Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs_2 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32))) <> 0)) (PreH37 : ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh_2 0) )) (32)) = 0)) ,
  TT && emp 
|--
  EX (ending: Z) ,
  “ (off_2 <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ ((h_pre + (ending_2 * sizeof(UCHAR))) = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ ((off_2 + (Zlength (ns)) ) <= ending) ” 
  &&  “ (0 <= (unsigned_last_nbits ((ms + 1 )) (32))) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) <= (Zlength (ns))) ” 
  &&  “ ((Cut (ms)) <= (unsigned_last_nbits ((ms + 1 )) (32))) ” 
  &&  “ (mem <= (unsigned_last_nbits ((ms + 1 )) (32))) ” 
  &&  “ (EqRange hs ns off_2 (Max2 ((Cut (ms))) (mem)) (unsigned_last_nbits ((ms + 1 )) (32)) ) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_21_2 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : ((unsigned_last_nbits ((ms + 1 )) (32)) <= mem)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off_2)) (PreH11 : (off_2 <= ending_2)) (PreH12 : (ending_2 <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off_2 )) (PreH27 : (EqRange hs ns off_2 0 mem )) (PreH28 : ((Zlength (bs_2)) = 8)) (PreH29 : ((Zlength (sh_2)) = 256)) (PreH30 : (Prepared ns l bs_2 sh_2 )) (PreH31 : ((off_2 + l ) <= ending_2)) (PreH32 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH33 : ((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH34 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH35 : (((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH36 : ((Z.land (Znth ((Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs_2 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32))) <> 0)) (PreH37 : ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh_2 0) )) (32)) = 0)) ,
  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
  **  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
|--
  EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= l) ” 
  &&  “ ((Cut (ms)) <= mem) ” 
  &&  “ (mem <= mem) ” 
  &&  “ (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) mem ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
) \/
(
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : ((unsigned_last_nbits ((ms + 1 )) (32)) <= mem)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off_2)) (PreH11 : (off_2 <= ending_2)) (PreH12 : (ending_2 <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off_2 )) (PreH27 : (EqRange hs ns off_2 0 mem )) (PreH28 : ((Zlength (bs_2)) = 8)) (PreH29 : ((Zlength (sh_2)) = 256)) (PreH30 : (Prepared ns l bs_2 sh_2 )) (PreH31 : ((off_2 + l ) <= ending_2)) (PreH32 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH33 : ((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH34 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH35 : (((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH36 : ((Z.land (Znth ((Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs_2 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32))) <> 0)) (PreH37 : ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh_2 0) )) (32)) = 0)) ,
  TT && emp 
|--
  EX (ending: Z) ,
  “ (off_2 <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ ((h_pre + (ending_2 * sizeof(UCHAR))) = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ ((off_2 + (Zlength (ns)) ) <= ending) ” 
  &&  “ (mem <= (Zlength (ns))) ” 
  &&  “ ((Cut (ms)) <= mem) ” 
  &&  “ (mem <= mem) ” 
  &&  “ (EqRange hs ns off_2 (Max2 ((Cut (ms))) (mem)) mem ) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_22 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh_2: (@list Z)) (bs_2: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending_2: Z) (off_2: Z) (l: Z) (PreH1 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth k (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (5 <= l)) (PreH11 : (0 <= off_2)) (PreH12 : (off_2 <= ending_2)) (PreH13 : (ending_2 <= (Zlength (hs)))) (PreH14 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH15 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH16 : (Plan ns ms p mem0 )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : (p <= l)) (PreH21 : (0 <= mem0)) (PreH22 : (mem0 < l)) (PreH23 : (0 <= mem)) (PreH24 : (mem <= mem0)) (PreH25 : (Memory mem mem0 )) (PreH26 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH27 : (NoEarlier hs ns off_2 )) (PreH28 : (EqRange hs ns off_2 0 mem )) (PreH29 : ((Zlength (bs_2)) = 8)) (PreH30 : ((Zlength (sh_2)) = 256)) (PreH31 : (Prepared ns l bs_2 sh_2 )) (PreH32 : ((off_2 + l ) <= ending_2)) (PreH33 : (0 <= k)) (PreH34 : (k <= l)) (PreH35 : ((Cut (ms)) <= k)) (PreH36 : (mem <= k)) (PreH37 : (EqRange hs ns off_2 (Max2 ((Cut (ms))) (mem)) k )) ,
  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= (unsigned_last_nbits ((k + 1 )) (32))) ” 
  &&  “ ((unsigned_last_nbits ((k + 1 )) (32)) <= l) ” 
  &&  “ ((Cut (ms)) <= (unsigned_last_nbits ((k + 1 )) (32))) ” 
  &&  “ (mem <= (unsigned_last_nbits ((k + 1 )) (32))) ” 
  &&  “ (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) (unsigned_last_nbits ((k + 1 )) (32)) ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
) \/
(
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh_2: (@list Z)) (bs_2: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending_2: Z) (off_2: Z) (l: Z) (PreH1 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth k (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (5 <= l)) (PreH11 : (0 <= off_2)) (PreH12 : (off_2 <= ending_2)) (PreH13 : (ending_2 <= (Zlength (hs)))) (PreH14 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH15 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH16 : (Plan ns ms p mem0 )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : (p <= l)) (PreH21 : (0 <= mem0)) (PreH22 : (mem0 < l)) (PreH23 : (0 <= mem)) (PreH24 : (mem <= mem0)) (PreH25 : (Memory mem mem0 )) (PreH26 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH27 : (NoEarlier hs ns off_2 )) (PreH28 : (EqRange hs ns off_2 0 mem )) (PreH29 : ((Zlength (bs_2)) = 8)) (PreH30 : ((Zlength (sh_2)) = 256)) (PreH31 : (Prepared ns l bs_2 sh_2 )) (PreH32 : ((off_2 + l ) <= ending_2)) (PreH33 : (0 <= k)) (PreH34 : (k <= l)) (PreH35 : ((Cut (ms)) <= k)) (PreH36 : (mem <= k)) (PreH37 : (EqRange hs ns off_2 (Max2 ((Cut (ms))) (mem)) k )) ,
  TT && emp 
|--
  EX (ending: Z) ,
  “ (off_2 <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ ((h_pre + (ending_2 * sizeof(UCHAR))) = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ ((off_2 + (Zlength (ns)) ) <= ending) ” 
  &&  “ (0 <= (unsigned_last_nbits ((k + 1 )) (32))) ” 
  &&  “ ((unsigned_last_nbits ((k + 1 )) (32)) <= (Zlength (ns))) ” 
  &&  “ ((Cut (ms)) <= (unsigned_last_nbits ((k + 1 )) (32))) ” 
  &&  “ (mem <= (unsigned_last_nbits ((k + 1 )) (32))) ” 
  &&  “ (EqRange hs ns off_2 (Max2 ((Cut (ms))) (mem)) (unsigned_last_nbits ((k + 1 )) (32)) ) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_23_1 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off)) (PreH11 : (off <= ending)) (PreH12 : (ending <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off )) (PreH27 : (EqRange hs ns off 0 mem )) (PreH28 : ((Zlength (bs)) = 8)) (PreH29 : ((Zlength (sh)) = 256)) (PreH30 : (Prepared ns l bs sh )) (PreH31 : ((off + l ) <= ending)) (PreH32 : (0 <= k)) (PreH33 : (k <= l)) (PreH34 : ((Cut (ms)) <= k)) (PreH35 : (mem <= k)) (PreH36 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k )) (PreH37 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) = 0) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= l) ” 
  &&  “ ((Cut (ms)) <= k) ” 
  &&  “ (mem <= k) ” 
  &&  “ (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k ) ” 
  &&  “ ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) = 0) ”
  &&  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_entail_wit_23_2 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth k (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (5 <= l)) (PreH11 : (0 <= off)) (PreH12 : (off <= ending)) (PreH13 : (ending <= (Zlength (hs)))) (PreH14 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH15 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH16 : (Plan ns ms p mem0 )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : (p <= l)) (PreH21 : (0 <= mem0)) (PreH22 : (mem0 < l)) (PreH23 : (0 <= mem)) (PreH24 : (mem <= mem0)) (PreH25 : (Memory mem mem0 )) (PreH26 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH27 : (NoEarlier hs ns off )) (PreH28 : (EqRange hs ns off 0 mem )) (PreH29 : ((Zlength (bs)) = 8)) (PreH30 : ((Zlength (sh)) = 256)) (PreH31 : (Prepared ns l bs sh )) (PreH32 : ((off + l ) <= ending)) (PreH33 : (0 <= k)) (PreH34 : (k <= l)) (PreH35 : ((Cut (ms)) <= k)) (PreH36 : (mem <= k)) (PreH37 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k )) (PreH38 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) = 0) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= l) ” 
  &&  “ ((Cut (ms)) <= k) ” 
  &&  “ (mem <= k) ” 
  &&  “ (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k ) ” 
  &&  “ ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) = 0) ”
  &&  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_entail_wit_24_1 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off)) (PreH11 : (off <= ending)) (PreH12 : (ending <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off )) (PreH27 : (EqRange hs ns off 0 mem )) (PreH28 : ((Zlength (bs)) = 8)) (PreH29 : ((Zlength (sh)) = 256)) (PreH30 : (Prepared ns l bs sh )) (PreH31 : ((off + l ) <= ending)) (PreH32 : (0 <= k)) (PreH33 : (k <= l)) (PreH34 : ((Cut (ms)) <= k)) (PreH35 : (mem <= k)) (PreH36 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k )) (PreH37 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth k (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0)) ” 
  &&  “ ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= l) ” 
  &&  “ ((Cut (ms)) <= k) ” 
  &&  “ (mem <= k) ” 
  &&  “ (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k ) ” 
  &&  “ ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0) ”
  &&  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_entail_wit_24_2 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth k (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (5 <= l)) (PreH11 : (0 <= off)) (PreH12 : (off <= ending)) (PreH13 : (ending <= (Zlength (hs)))) (PreH14 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH15 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH16 : (Plan ns ms p mem0 )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : (p <= l)) (PreH21 : (0 <= mem0)) (PreH22 : (mem0 < l)) (PreH23 : (0 <= mem)) (PreH24 : (mem <= mem0)) (PreH25 : (Memory mem mem0 )) (PreH26 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH27 : (NoEarlier hs ns off )) (PreH28 : (EqRange hs ns off 0 mem )) (PreH29 : ((Zlength (bs)) = 8)) (PreH30 : ((Zlength (sh)) = 256)) (PreH31 : (Prepared ns l bs sh )) (PreH32 : ((off + l ) <= ending)) (PreH33 : (0 <= k)) (PreH34 : (k <= l)) (PreH35 : ((Cut (ms)) <= k)) (PreH36 : (mem <= k)) (PreH37 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k )) (PreH38 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth k (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0)) ” 
  &&  “ ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= l) ” 
  &&  “ ((Cut (ms)) <= k) ” 
  &&  “ (mem <= k) ” 
  &&  “ (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k ) ” 
  &&  “ ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0) ”
  &&  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_entail_wit_25 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh_2: (@list Z)) (bs_2: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending_2: Z) (off_2: Z) (l: Z) (PreH1 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off_2)) (PreH11 : (off_2 <= ending_2)) (PreH12 : (ending_2 <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off_2 )) (PreH27 : (EqRange hs ns off_2 0 mem )) (PreH28 : ((Zlength (bs_2)) = 8)) (PreH29 : ((Zlength (sh_2)) = 256)) (PreH30 : (Prepared ns l bs_2 sh_2 )) (PreH31 : ((off_2 + l ) <= ending_2)) (PreH32 : (0 <= k)) (PreH33 : (k <= l)) (PreH34 : ((Cut (ms)) <= k)) (PreH35 : (mem <= k)) (PreH36 : (EqRange hs ns off_2 (Max2 ((Cut (ms))) (mem)) k )) (PreH37 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= (unsigned_last_nbits ((ms + 1 )) (32))) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) <= (Cut (ms))) ” 
  &&  “ (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) l ) ” 
  &&  “ (EqRange hs ns off (unsigned_last_nbits ((ms + 1 )) (32)) (Cut (ms)) ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
) \/
(
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh_2: (@list Z)) (bs_2: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending_2: Z) (off_2: Z) (l: Z) (PreH1 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off_2)) (PreH11 : (off_2 <= ending_2)) (PreH12 : (ending_2 <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off_2 )) (PreH27 : (EqRange hs ns off_2 0 mem )) (PreH28 : ((Zlength (bs_2)) = 8)) (PreH29 : ((Zlength (sh_2)) = 256)) (PreH30 : (Prepared ns l bs_2 sh_2 )) (PreH31 : ((off_2 + l ) <= ending_2)) (PreH32 : (0 <= k)) (PreH33 : (k <= l)) (PreH34 : ((Cut (ms)) <= k)) (PreH35 : (mem <= k)) (PreH36 : (EqRange hs ns off_2 (Max2 ((Cut (ms))) (mem)) k )) (PreH37 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) ,
  TT && emp 
|--
  EX (ending: Z) ,
  “ (off_2 <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ ((h_pre + (ending_2 * sizeof(UCHAR))) = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ ((off_2 + (Zlength (ns)) ) <= ending) ” 
  &&  “ (0 <= (unsigned_last_nbits ((ms + 1 )) (32))) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) <= (Cut (ms))) ” 
  &&  “ (EqRange hs ns off_2 (Max2 ((Cut (ms))) (mem)) (Zlength (ns)) ) ” 
  &&  “ (EqRange hs ns off_2 (unsigned_last_nbits ((ms + 1 )) (32)) (Cut (ms)) ) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_26 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh_2: (@list Z)) (bs_2: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending_2: Z) (off_2: Z) (l: Z) (PreH1 : ((Znth (k - 1 ) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (k - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (k > mem)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (5 <= l)) (PreH11 : (0 <= off_2)) (PreH12 : (off_2 <= ending_2)) (PreH13 : (ending_2 <= (Zlength (hs)))) (PreH14 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH15 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH16 : (Plan ns ms p mem0 )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : (p <= l)) (PreH21 : (0 <= mem0)) (PreH22 : (mem0 < l)) (PreH23 : (0 <= mem)) (PreH24 : (mem <= mem0)) (PreH25 : (Memory mem mem0 )) (PreH26 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH27 : (NoEarlier hs ns off_2 )) (PreH28 : (EqRange hs ns off_2 0 mem )) (PreH29 : ((Zlength (bs_2)) = 8)) (PreH30 : ((Zlength (sh_2)) = 256)) (PreH31 : (Prepared ns l bs_2 sh_2 )) (PreH32 : ((off_2 + l ) <= ending_2)) (PreH33 : (0 <= k)) (PreH34 : (k <= (Cut (ms)))) (PreH35 : (EqRange hs ns off_2 (Max2 ((Cut (ms))) (mem)) l )) (PreH36 : (EqRange hs ns off_2 k (Cut (ms)) )) ,
  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= (k - 1 )) ” 
  &&  “ ((k - 1 ) <= (Cut (ms))) ” 
  &&  “ (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) l ) ” 
  &&  “ (EqRange hs ns off (k - 1 ) (Cut (ms)) ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
) \/
(
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh_2: (@list Z)) (bs_2: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending_2: Z) (off_2: Z) (l: Z) (PreH1 : ((Znth (k - 1 ) (app (ns) ((cons (0) ((@nil Z))))) 0) = (Znth (k - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (k > mem)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (5 <= l)) (PreH11 : (0 <= off_2)) (PreH12 : (off_2 <= ending_2)) (PreH13 : (ending_2 <= (Zlength (hs)))) (PreH14 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH15 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH16 : (Plan ns ms p mem0 )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : (p <= l)) (PreH21 : (0 <= mem0)) (PreH22 : (mem0 < l)) (PreH23 : (0 <= mem)) (PreH24 : (mem <= mem0)) (PreH25 : (Memory mem mem0 )) (PreH26 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH27 : (NoEarlier hs ns off_2 )) (PreH28 : (EqRange hs ns off_2 0 mem )) (PreH29 : ((Zlength (bs_2)) = 8)) (PreH30 : ((Zlength (sh_2)) = 256)) (PreH31 : (Prepared ns l bs_2 sh_2 )) (PreH32 : ((off_2 + l ) <= ending_2)) (PreH33 : (0 <= k)) (PreH34 : (k <= (Cut (ms)))) (PreH35 : (EqRange hs ns off_2 (Max2 ((Cut (ms))) (mem)) l )) (PreH36 : (EqRange hs ns off_2 k (Cut (ms)) )) ,
  TT && emp 
|--
  EX (ending: Z) ,
  “ (off_2 <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ ((h_pre + (ending_2 * sizeof(UCHAR))) = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ ((off_2 + (Zlength (ns)) ) <= ending) ” 
  &&  “ (0 <= (k - 1 )) ” 
  &&  “ ((k - 1 ) <= (Cut (ms))) ” 
  &&  “ (EqRange hs ns off_2 (k - 1 ) (Cut (ms)) ) ”
  &&  emp
).

Definition twoway_strstr_entail_wit_27_1 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh_2: (@list Z)) (bs_2: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending_2: Z) (off_2: Z) (l: Z) (PreH1 : (k > mem)) (PreH2 : ((Znth (k - 1 ) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (k - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0))) (PreH3 : (k > mem)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l = (Zlength (ns)))) (PreH11 : (5 <= l)) (PreH12 : (0 <= off_2)) (PreH13 : (off_2 <= ending_2)) (PreH14 : (ending_2 <= (Zlength (hs)))) (PreH15 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH16 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH17 : (Plan ns ms p mem0 )) (PreH18 : (0 <= (Cut (ms)))) (PreH19 : ((Cut (ms)) < l)) (PreH20 : (1 <= p)) (PreH21 : (p <= l)) (PreH22 : (0 <= mem0)) (PreH23 : (mem0 < l)) (PreH24 : (0 <= mem)) (PreH25 : (mem <= mem0)) (PreH26 : (Memory mem mem0 )) (PreH27 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH28 : (NoEarlier hs ns off_2 )) (PreH29 : (EqRange hs ns off_2 0 mem )) (PreH30 : ((Zlength (bs_2)) = 8)) (PreH31 : ((Zlength (sh_2)) = 256)) (PreH32 : (Prepared ns l bs_2 sh_2 )) (PreH33 : ((off_2 + l ) <= ending_2)) (PreH34 : (0 <= k)) (PreH35 : (k <= (Cut (ms)))) (PreH36 : (EqRange hs ns off_2 (Max2 ((Cut (ms))) (mem)) l )) (PreH37 : (EqRange hs ns off_2 k (Cut (ms)) )) ,
  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ ((h + (p * sizeof(UCHAR))) = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 <= mem0) ” 
  &&  “ (Memory mem0 mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem0 ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full (h + (p * sizeof(UCHAR))) (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "k" ) )) # UInt  |->_)
) \/
(
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh_2: (@list Z)) (bs_2: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending_2: Z) (off_2: Z) (l: Z) (PreH1 : (k > mem)) (PreH2 : ((Znth (k - 1 ) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (k - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0))) (PreH3 : (k > mem)) (PreH4 : (nonzero_bytes hs )) (PreH5 : (nonzero_bytes ns )) (PreH6 : (5 <= (Zlength (ns)))) (PreH7 : (4 <= (Zlength (hs)))) (PreH8 : ((Zlength (ns)) <= UINT_MAX)) (PreH9 : ((Zlength (hs)) <= UINT_MAX)) (PreH10 : (l = (Zlength (ns)))) (PreH11 : (5 <= l)) (PreH12 : (0 <= off_2)) (PreH13 : (off_2 <= ending_2)) (PreH14 : (ending_2 <= (Zlength (hs)))) (PreH15 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH16 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH17 : (Plan ns ms p mem0 )) (PreH18 : (0 <= (Cut (ms)))) (PreH19 : ((Cut (ms)) < l)) (PreH20 : (1 <= p)) (PreH21 : (p <= l)) (PreH22 : (0 <= mem0)) (PreH23 : (mem0 < l)) (PreH24 : (0 <= mem)) (PreH25 : (mem <= mem0)) (PreH26 : (Memory mem mem0 )) (PreH27 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH28 : (NoEarlier hs ns off_2 )) (PreH29 : (EqRange hs ns off_2 0 mem )) (PreH30 : ((Zlength (bs_2)) = 8)) (PreH31 : ((Zlength (sh_2)) = 256)) (PreH32 : (Prepared ns l bs_2 sh_2 )) (PreH33 : ((off_2 + l ) <= ending_2)) (PreH34 : (0 <= k)) (PreH35 : (k <= (Cut (ms)))) (PreH36 : (EqRange hs ns off_2 (Max2 ((Cut (ms))) (mem)) l )) (PreH37 : (EqRange hs ns off_2 k (Cut (ms)) )) ,
  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
|--
  EX (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ ((h + (p * sizeof(UCHAR))) = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 <= mem0) ” 
  &&  “ (Memory mem0 mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem0 ) ” 
  &&  “ ((Zlength (bs_2)) = 8) ” 
  &&  “ ((Zlength (sh_2)) = 256) ” 
  &&  “ (Prepared ns l bs_2 sh_2 ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full (h + (p * sizeof(UCHAR))) (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
).

Definition twoway_strstr_entail_wit_27_2 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh_2 0) )) (32)) < mem)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off_2)) (PreH11 : (off_2 <= ending_2)) (PreH12 : (ending_2 <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off_2 )) (PreH27 : (EqRange hs ns off_2 0 mem )) (PreH28 : ((Zlength (bs_2)) = 8)) (PreH29 : ((Zlength (sh_2)) = 256)) (PreH30 : (Prepared ns l bs_2 sh_2 )) (PreH31 : ((off_2 + l ) <= ending_2)) (PreH32 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH33 : ((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH34 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH35 : (((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH36 : ((Z.land (Znth ((Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs_2 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32))) <> 0)) (PreH37 : ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh_2 0) )) (32)) <> 0)) ,
  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
  **  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "k" ) )) # UInt  |-> mem)
|--
  EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ ((h + (mem * sizeof(UCHAR))) = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (Memory 0 mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 0 ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full (h + (mem * sizeof(UCHAR))) (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "k" ) )) # UInt  |->_)
) \/
(
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh_2 0) )) (32)) < mem)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off_2)) (PreH11 : (off_2 <= ending_2)) (PreH12 : (ending_2 <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off_2 )) (PreH27 : (EqRange hs ns off_2 0 mem )) (PreH28 : ((Zlength (bs_2)) = 8)) (PreH29 : ((Zlength (sh_2)) = 256)) (PreH30 : (Prepared ns l bs_2 sh_2 )) (PreH31 : ((off_2 + l ) <= ending_2)) (PreH32 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH33 : ((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH34 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH35 : (((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH36 : ((Z.land (Znth ((Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs_2 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32))) <> 0)) (PreH37 : ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh_2 0) )) (32)) <> 0)) ,
  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
|--
  EX (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ ((h + (mem * sizeof(UCHAR))) = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (Memory 0 mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 0 ) ” 
  &&  “ ((Zlength (bs_2)) = 8) ” 
  &&  “ ((Zlength (sh_2)) = 256) ” 
  &&  “ (Prepared ns l bs_2 sh_2 ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full (h + (mem * sizeof(UCHAR))) (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
).

Definition twoway_strstr_entail_wit_27_3 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh_2 0) )) (32)) >= mem)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off_2)) (PreH11 : (off_2 <= ending_2)) (PreH12 : (ending_2 <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off_2 )) (PreH27 : (EqRange hs ns off_2 0 mem )) (PreH28 : ((Zlength (bs_2)) = 8)) (PreH29 : ((Zlength (sh_2)) = 256)) (PreH30 : (Prepared ns l bs_2 sh_2 )) (PreH31 : ((off_2 + l ) <= ending_2)) (PreH32 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH33 : ((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH34 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH35 : (((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH36 : ((Z.land (Znth ((Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs_2 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32))) <> 0)) (PreH37 : ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh_2 0) )) (32)) <> 0)) ,
  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
  **  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  ((( &( "k" ) )) # UInt  |-> (unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh_2 0) )) (32)))
|--
  EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ ((h + ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh_2 0) )) (32)) * sizeof(UCHAR))) = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (Memory 0 mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 0 ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full (h + ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh_2 0) )) (32)) * sizeof(UCHAR))) (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "k" ) )) # UInt  |->_)
) \/
(
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh_2 0) )) (32)) >= mem)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off_2)) (PreH11 : (off_2 <= ending_2)) (PreH12 : (ending_2 <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off_2 )) (PreH27 : (EqRange hs ns off_2 0 mem )) (PreH28 : ((Zlength (bs_2)) = 8)) (PreH29 : ((Zlength (sh_2)) = 256)) (PreH30 : (Prepared ns l bs_2 sh_2 )) (PreH31 : ((off_2 + l ) <= ending_2)) (PreH32 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH33 : ((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH34 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH35 : (((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH36 : ((Z.land (Znth ((Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs_2 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32))) <> 0)) (PreH37 : ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh_2 0) )) (32)) <> 0)) ,
  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
|--
  EX (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ ((h + ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh_2 0) )) (32)) * sizeof(UCHAR))) = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (Memory 0 mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 0 ) ” 
  &&  “ ((Zlength (bs_2)) = 8) ” 
  &&  “ ((Zlength (sh_2)) = 256) ” 
  &&  “ (Prepared ns l bs_2 sh_2 ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full (h + ((unsigned_last_nbits ((l - (Znth (Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh_2 0) )) (32)) * sizeof(UCHAR))) (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
).

Definition twoway_strstr_entail_wit_27_4 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off_2)) (PreH10 : (off_2 <= ending_2)) (PreH11 : (ending_2 <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off_2 )) (PreH26 : (EqRange hs ns off_2 0 mem )) (PreH27 : ((Zlength (bs_2)) = 8)) (PreH28 : ((Zlength (sh_2)) = 256)) (PreH29 : (Prepared ns l bs_2 sh_2 )) (PreH30 : ((off_2 + l ) <= ending_2)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH35 : ((Z.land (Znth ((Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs_2 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32))) = 0)) ,
  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ ((h + (l * sizeof(UCHAR))) = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (Memory 0 mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 0 ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full (h + (l * sizeof(UCHAR))) (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
) \/
(
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs_2: (@list Z)) (sh_2: (@list Z)) (off_2: Z) (ending_2: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off_2)) (PreH10 : (off_2 <= ending_2)) (PreH11 : (ending_2 <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off_2 )) (PreH26 : (EqRange hs ns off_2 0 mem )) (PreH27 : ((Zlength (bs_2)) = 8)) (PreH28 : ((Zlength (sh_2)) = 256)) (PreH29 : (Prepared ns l bs_2 sh_2 )) (PreH30 : ((off_2 + l ) <= ending_2)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH35 : ((Z.land (Znth ((Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs_2 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth (l - 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32))) = 0)) ,
  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
|--
  EX (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ ((h + (l * sizeof(UCHAR))) = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (Memory 0 mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 0 ) ” 
  &&  “ ((Zlength (bs_2)) = 8) ” 
  &&  “ ((Zlength (sh_2)) = 256) ” 
  &&  “ (Prepared ns l bs_2 sh_2 ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full (h + (l * sizeof(UCHAR))) (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
).

Definition twoway_strstr_entail_wit_27_5 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh_2: (@list Z)) (bs_2: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending_2: Z) (off_2: Z) (l: Z) (PreH1 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth k (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (5 <= l)) (PreH11 : (0 <= off_2)) (PreH12 : (off_2 <= ending_2)) (PreH13 : (ending_2 <= (Zlength (hs)))) (PreH14 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH15 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH16 : (Plan ns ms p mem0 )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : (p <= l)) (PreH21 : (0 <= mem0)) (PreH22 : (mem0 < l)) (PreH23 : (0 <= mem)) (PreH24 : (mem <= mem0)) (PreH25 : (Memory mem mem0 )) (PreH26 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH27 : (NoEarlier hs ns off_2 )) (PreH28 : (EqRange hs ns off_2 0 mem )) (PreH29 : ((Zlength (bs_2)) = 8)) (PreH30 : ((Zlength (sh_2)) = 256)) (PreH31 : (Prepared ns l bs_2 sh_2 )) (PreH32 : ((off_2 + l ) <= ending_2)) (PreH33 : (0 <= k)) (PreH34 : (k <= l)) (PreH35 : ((Cut (ms)) <= k)) (PreH36 : (mem <= k)) (PreH37 : (EqRange hs ns off_2 (Max2 ((Cut (ms))) (mem)) k )) (PreH38 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "k" ) )) # UInt  |-> k)
  **  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  EX (sh: (@list Z))  (bs: (@list Z))  (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ ((h + ((unsigned_last_nbits ((k - ms )) (32)) * sizeof(UCHAR))) = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (Memory 0 mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 0 ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full (h + ((unsigned_last_nbits ((k - ms )) (32)) * sizeof(UCHAR))) (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "k" ) )) # UInt  |->_)
) \/
(
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh_2: (@list Z)) (bs_2: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending_2: Z) (off_2: Z) (l: Z) (PreH1 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth k (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (5 <= l)) (PreH11 : (0 <= off_2)) (PreH12 : (off_2 <= ending_2)) (PreH13 : (ending_2 <= (Zlength (hs)))) (PreH14 : (h = (h_pre + (off_2 * sizeof(UCHAR))))) (PreH15 : (z = (h_pre + (ending_2 * sizeof(UCHAR))))) (PreH16 : (Plan ns ms p mem0 )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : (p <= l)) (PreH21 : (0 <= mem0)) (PreH22 : (mem0 < l)) (PreH23 : (0 <= mem)) (PreH24 : (mem <= mem0)) (PreH25 : (Memory mem mem0 )) (PreH26 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH27 : (NoEarlier hs ns off_2 )) (PreH28 : (EqRange hs ns off_2 0 mem )) (PreH29 : ((Zlength (bs_2)) = 8)) (PreH30 : ((Zlength (sh_2)) = 256)) (PreH31 : (Prepared ns l bs_2 sh_2 )) (PreH32 : ((off_2 + l ) <= ending_2)) (PreH33 : (0 <= k)) (PreH34 : (k <= l)) (PreH35 : ((Cut (ms)) <= k)) (PreH36 : (mem <= k)) (PreH37 : (EqRange hs ns off_2 (Max2 ((Cut (ms))) (mem)) k )) (PreH38 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) ,
  (UCharArray.full h (((Zlength (hs)) - off_2 ) + 1 ) (app ((sublist (off_2) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off_2 (sublist (0) (off_2) (hs)) )
|--
  EX (ending: Z)  (off: Z) ,
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ ((h + ((unsigned_last_nbits ((k - ms )) (32)) * sizeof(UCHAR))) = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (Memory 0 mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 0 ) ” 
  &&  “ ((Zlength (bs_2)) = 8) ” 
  &&  “ ((Zlength (sh_2)) = 256) ” 
  &&  “ (Prepared ns l bs_2 sh_2 ) ”
  &&  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full (h + ((unsigned_last_nbits ((k - ms )) (32)) * sizeof(UCHAR))) (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
).

Definition twoway_strstr_return_wit_1 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : (k <= mem)) (PreH2 : (k <= mem)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (5 <= l)) (PreH11 : (0 <= off)) (PreH12 : (off <= ending)) (PreH13 : (ending <= (Zlength (hs)))) (PreH14 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH15 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH16 : (Plan ns ms p mem0 )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : (p <= l)) (PreH21 : (0 <= mem0)) (PreH22 : (mem0 < l)) (PreH23 : (0 <= mem)) (PreH24 : (mem <= mem0)) (PreH25 : (Memory mem mem0 )) (PreH26 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH27 : (NoEarlier hs ns off )) (PreH28 : (EqRange hs ns off 0 mem )) (PreH29 : ((Zlength (bs)) = 8)) (PreH30 : ((Zlength (sh)) = 256)) (PreH31 : (Prepared ns l bs sh )) (PreH32 : ((off + l ) <= ending)) (PreH33 : (0 <= k)) (PreH34 : (k <= (Cut (ms)))) (PreH35 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) l )) (PreH36 : (EqRange hs ns off k (Cut (ms)) )) ,
  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
|--
  “ (strstr_result hs ns h_pre h ) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
) \/
(
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : (k <= mem)) (PreH2 : (k <= mem)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (5 <= l)) (PreH11 : (0 <= off)) (PreH12 : (off <= ending)) (PreH13 : (ending <= (Zlength (hs)))) (PreH14 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH15 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH16 : (Plan ns ms p mem0 )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : (p <= l)) (PreH21 : (0 <= mem0)) (PreH22 : (mem0 < l)) (PreH23 : (0 <= mem)) (PreH24 : (mem <= mem0)) (PreH25 : (Memory mem mem0 )) (PreH26 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH27 : (NoEarlier hs ns off )) (PreH28 : (EqRange hs ns off 0 mem )) (PreH29 : ((Zlength (bs)) = 8)) (PreH30 : ((Zlength (sh)) = 256)) (PreH31 : (Prepared ns l bs sh )) (PreH32 : ((off + l ) <= ending)) (PreH33 : (0 <= k)) (PreH34 : (k <= (Cut (ms)))) (PreH35 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) l )) (PreH36 : (EqRange hs ns off k (Cut (ms)) )) ,
  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
|--
  “ (strstr_result hs ns h_pre h ) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
).

Definition twoway_strstr_return_wit_1_split_goal_1 := 
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : (k <= mem)) (PreH2 : (k <= mem)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (5 <= l)) (PreH11 : (0 <= off)) (PreH12 : (off <= ending)) (PreH13 : (ending <= (Zlength (hs)))) (PreH14 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH15 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH16 : (Plan ns ms p mem0 )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : (p <= l)) (PreH21 : (0 <= mem0)) (PreH22 : (mem0 < l)) (PreH23 : (0 <= mem)) (PreH24 : (mem <= mem0)) (PreH25 : (Memory mem mem0 )) (PreH26 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH27 : (NoEarlier hs ns off )) (PreH28 : (EqRange hs ns off 0 mem )) (PreH29 : ((Zlength (bs)) = 8)) (PreH30 : ((Zlength (sh)) = 256)) (PreH31 : (Prepared ns l bs sh )) (PreH32 : ((off + l ) <= ending)) (PreH33 : (0 <= k)) (PreH34 : (k <= (Cut (ms)))) (PreH35 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) l )) (PreH36 : (EqRange hs ns off k (Cut (ms)) )) ,
  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
|--
  “ (strstr_result hs ns h_pre h ) ”
.

Definition twoway_strstr_return_wit_1_split_goal_spatial := 
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : (k <= mem)) (PreH2 : (k <= mem)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (5 <= l)) (PreH11 : (0 <= off)) (PreH12 : (off <= ending)) (PreH13 : (ending <= (Zlength (hs)))) (PreH14 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH15 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH16 : (Plan ns ms p mem0 )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : (p <= l)) (PreH21 : (0 <= mem0)) (PreH22 : (mem0 < l)) (PreH23 : (0 <= mem)) (PreH24 : (mem <= mem0)) (PreH25 : (Memory mem mem0 )) (PreH26 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH27 : (NoEarlier hs ns off )) (PreH28 : (EqRange hs ns off 0 mem )) (PreH29 : ((Zlength (bs)) = 8)) (PreH30 : ((Zlength (sh)) = 256)) (PreH31 : (Prepared ns l bs sh )) (PreH32 : ((off + l ) <= ending)) (PreH33 : (0 <= k)) (PreH34 : (k <= (Cut (ms)))) (PreH35 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) l )) (PreH36 : (EqRange hs ns off k (Cut (ms)) )) ,
  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
|--
  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
.

Definition twoway_strstr_return_wit_2 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (grow: Z) (z2: Z) (PreH1 : ((unsigned_last_nbits (((z2 - h ) ÷ sizeof(UCHAR) )) (32)) < l)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off)) (PreH11 : (off <= ending)) (PreH12 : (ending <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off )) (PreH27 : (EqRange hs ns off 0 mem )) (PreH28 : ((Zlength (bs)) = 8)) (PreH29 : ((Zlength (sh)) = 256)) (PreH30 : (Prepared ns l bs sh )) (PreH31 : (grow = (Grow (l)))) (PreH32 : (z2 = (h_pre + ((Zlength (hs)) * sizeof(UCHAR))))) (PreH33 : (((Zlength (hs)) - ending ) < grow)) (PreH34 : (z2 <> 0)) ,
  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
|--
  “ (strstr_result hs ns h_pre 0 ) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
) \/
(
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (grow: Z) (z2: Z) (PreH1 : ((unsigned_last_nbits (((z2 - h ) ÷ sizeof(UCHAR) )) (32)) < l)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off)) (PreH11 : (off <= ending)) (PreH12 : (ending <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off )) (PreH27 : (EqRange hs ns off 0 mem )) (PreH28 : ((Zlength (bs)) = 8)) (PreH29 : ((Zlength (sh)) = 256)) (PreH30 : (Prepared ns l bs sh )) (PreH31 : (grow = (Grow (l)))) (PreH32 : (z2 = (h_pre + ((Zlength (hs)) * sizeof(UCHAR))))) (PreH33 : (((Zlength (hs)) - ending ) < grow)) (PreH34 : (z2 <> 0)) ,
  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
|--
  “ (strstr_result hs ns h_pre 0 ) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
).

Definition twoway_strstr_return_wit_2_split_goal_1 := 
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (grow: Z) (z2: Z) (PreH1 : ((unsigned_last_nbits (((z2 - h ) ÷ sizeof(UCHAR) )) (32)) < l)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off)) (PreH11 : (off <= ending)) (PreH12 : (ending <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off )) (PreH27 : (EqRange hs ns off 0 mem )) (PreH28 : ((Zlength (bs)) = 8)) (PreH29 : ((Zlength (sh)) = 256)) (PreH30 : (Prepared ns l bs sh )) (PreH31 : (grow = (Grow (l)))) (PreH32 : (z2 = (h_pre + ((Zlength (hs)) * sizeof(UCHAR))))) (PreH33 : (((Zlength (hs)) - ending ) < grow)) (PreH34 : (z2 <> 0)) ,
  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
|--
  “ (strstr_result hs ns h_pre 0 ) ”
.

Definition twoway_strstr_return_wit_2_split_goal_spatial := 
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (grow: Z) (z2: Z) (PreH1 : ((unsigned_last_nbits (((z2 - h ) ÷ sizeof(UCHAR) )) (32)) < l)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off)) (PreH11 : (off <= ending)) (PreH12 : (ending <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off )) (PreH27 : (EqRange hs ns off 0 mem )) (PreH28 : ((Zlength (bs)) = 8)) (PreH29 : ((Zlength (sh)) = 256)) (PreH30 : (Prepared ns l bs sh )) (PreH31 : (grow = (Grow (l)))) (PreH32 : (z2 = (h_pre + ((Zlength (hs)) * sizeof(UCHAR))))) (PreH33 : (((Zlength (hs)) - ending ) < grow)) (PreH34 : (z2 <> 0)) ,
  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
|--
  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
.

Definition twoway_strstr_return_wit_3 := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh: (@list Z)) (bs: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (hs) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (0 <= l)) (PreH10 : (l <= (Zlength (ns)))) (PreH11 : (l <= (Zlength (hs)))) (PreH12 : ((Zlength (bs)) = 8)) (PreH13 : ((Zlength (sh)) = 256)) (PreH14 : (Prepared ns l bs sh )) (PreH15 : (nonzero_bytes hs )) (PreH16 : (nonzero_bytes ns )) (PreH17 : (5 <= (Zlength (ns)))) (PreH18 : (4 <= (Zlength (hs)))) (PreH19 : ((Zlength (ns)) <= UINT_MAX)) (PreH20 : ((Zlength (hs)) <= UINT_MAX)) (PreH21 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
|--
  “ (strstr_result hs ns h_pre 0 ) ”
  &&  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
) \/
(
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh: (@list Z)) (bs: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (hs) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (0 <= l)) (PreH10 : (l <= (Zlength (ns)))) (PreH11 : (l <= (Zlength (hs)))) (PreH12 : ((Zlength (bs)) = 8)) (PreH13 : ((Zlength (sh)) = 256)) (PreH14 : (Prepared ns l bs sh )) (PreH15 : (nonzero_bytes hs )) (PreH16 : (nonzero_bytes ns )) (PreH17 : (5 <= (Zlength (ns)))) (PreH18 : (4 <= (Zlength (hs)))) (PreH19 : ((Zlength (ns)) <= UINT_MAX)) (PreH20 : ((Zlength (hs)) <= UINT_MAX)) (PreH21 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) ,
  TT && emp 
|--
  “ (strstr_result hs ns h_pre 0 ) ”
  &&  emp
).

Definition twoway_strstr_return_wit_3_split_goal_1 := 
forall (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh: (@list Z)) (bs: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (hs) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (0 <= l)) (PreH10 : (l <= (Zlength (ns)))) (PreH11 : (l <= (Zlength (hs)))) (PreH12 : ((Zlength (bs)) = 8)) (PreH13 : ((Zlength (sh)) = 256)) (PreH14 : (Prepared ns l bs sh )) (PreH15 : (nonzero_bytes hs )) (PreH16 : (nonzero_bytes ns )) (PreH17 : (5 <= (Zlength (ns)))) (PreH18 : (4 <= (Zlength (hs)))) (PreH19 : ((Zlength (ns)) <= UINT_MAX)) (PreH20 : ((Zlength (hs)) <= UINT_MAX)) (PreH21 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) ,
  (strstr_result hs ns h_pre 0 )
.

Definition twoway_strstr_partial_solve_wit_1 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh: (@list Z)) (bs: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l <= (Zlength (ns)))) (PreH9 : (l <= (Zlength (hs)))) (PreH10 : ((Zlength (bs)) = 8)) (PreH11 : ((Zlength (sh)) = 256)) (PreH12 : (Prepared ns l bs sh )) (PreH13 : (nonzero_bytes hs )) (PreH14 : (nonzero_bytes ns )) (PreH15 : (5 <= (Zlength (ns)))) (PreH16 : (4 <= (Zlength (hs)))) (PreH17 : ((Zlength (ns)) <= UINT_MAX)) (PreH18 : ((Zlength (hs)) <= UINT_MAX)) ,
  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (0 <= l) ” 
  &&  “ (l <= (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ”
  &&  (((n_pre + (l * sizeof(UCHAR)))) # UChar  |-> (Znth l (app (ns) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i n_pre l 0 ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_2 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh: (@list Z)) (bs: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (0 <= l)) (PreH9 : (l <= (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : ((Zlength (bs)) = 8)) (PreH12 : ((Zlength (sh)) = 256)) (PreH13 : (Prepared ns l bs sh )) (PreH14 : (nonzero_bytes hs )) (PreH15 : (nonzero_bytes ns )) (PreH16 : (5 <= (Zlength (ns)))) (PreH17 : (4 <= (Zlength (hs)))) (PreH18 : ((Zlength (ns)) <= UINT_MAX)) (PreH19 : ((Zlength (hs)) <= UINT_MAX)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (0 <= l) ” 
  &&  “ (l <= (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ”
  &&  (((h_pre + (l * sizeof(UCHAR)))) # UChar  |-> (Znth l (app (hs) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i h_pre l 0 ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_3 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (0 <= l) ” 
  &&  “ (l < (Zlength (ns))) ” 
  &&  “ (l < (Zlength (hs))) ” 
  &&  “ (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (((n_pre + (l * sizeof(UCHAR)))) # UChar  |-> (Znth l (app (ns) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i n_pre l 0 ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_4 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (0 <= l) ” 
  &&  “ (l < (Zlength (ns))) ” 
  &&  “ (l < (Zlength (hs))) ” 
  &&  “ (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (((n_pre + (l * sizeof(UCHAR)))) # UChar  |-> (Znth l (app (ns) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i n_pre l 0 ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_5 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (0 <= l) ” 
  &&  “ (l < (Zlength (ns))) ” 
  &&  “ (l < (Zlength (hs))) ” 
  &&  “ (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (((( &( "byteset" ) ) + (((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) * sizeof(UINT)))) # UInt  |-> (Znth ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs 0))
  **  (UIntArray.missing_i ( &( "byteset" ) ) ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) 0 8 bs )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_6 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (0 <= l) ” 
  &&  “ (l < (Zlength (ns))) ” 
  &&  “ (l < (Zlength (hs))) ” 
  &&  “ (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (((n_pre + (l * sizeof(UCHAR)))) # UChar  |-> (Znth l (app (ns) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i n_pre l 0 ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_7 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (0 <= l) ” 
  &&  “ (l < (Zlength (ns))) ” 
  &&  “ (l < (Zlength (hs))) ” 
  &&  “ (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (((( &( "byteset" ) ) + (((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i ( &( "byteset" ) ) ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) 0 8 bs )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_8 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UIntArray.full ( &( "byteset" ) ) 8 (replace_Znth (((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) )) ((Z.lor (Znth ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32)))) (bs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (0 <= l) ” 
  &&  “ (l < (Zlength (ns))) ” 
  &&  “ (l < (Zlength (hs))) ” 
  &&  “ (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (((n_pre + (l * sizeof(UCHAR)))) # UChar  |-> (Znth l (app (ns) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i n_pre l 0 ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 (replace_Znth (((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) )) ((Z.lor (Znth ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32)))) (bs)) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_9 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (0 <= l)) (PreH8 : (l < (Zlength (ns)))) (PreH9 : (l < (Zlength (hs)))) (PreH10 : (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)))) (PreH11 : ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH12 : (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH13 : (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH14 : ((Zlength (bs)) = 8)) (PreH15 : ((Zlength (sh)) = 256)) (PreH16 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 (replace_Znth (((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) )) ((Z.lor (Znth ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32)))) (bs)) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (0 <= l) ” 
  &&  “ (l < (Zlength (ns))) ” 
  &&  “ (l < (Zlength (hs))) ” 
  &&  “ (0 <= (Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth (l) ((app (ns) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (((( &( "shift" ) ) + ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i ( &( "shift" ) ) (Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) 0 256 sh )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 (replace_Znth (((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) )) ((Z.lor (Znth ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32)))) (bs)) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
.

Definition twoway_strstr_partial_solve_wit_10 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh: (@list Z)) (bs: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (0 <= l)) (PreH9 : (l <= (Zlength (ns)))) (PreH10 : (l <= (Zlength (hs)))) (PreH11 : ((Zlength (bs)) = 8)) (PreH12 : ((Zlength (sh)) = 256)) (PreH13 : (Prepared ns l bs sh )) (PreH14 : (nonzero_bytes hs )) (PreH15 : (nonzero_bytes ns )) (PreH16 : (5 <= (Zlength (ns)))) (PreH17 : (4 <= (Zlength (hs)))) (PreH18 : ((Zlength (ns)) <= UINT_MAX)) (PreH19 : ((Zlength (hs)) <= UINT_MAX)) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) = 0) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (0 <= l) ” 
  &&  “ (l <= (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ”
  &&  (((n_pre + (l * sizeof(UCHAR)))) # UChar  |-> (Znth l (app (ns) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i n_pre l 0 ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_11 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (sh: (@list Z)) (bs: (@list Z)) (l: Z) (PreH1 : ((Znth l (app (hs) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (0 <= l)) (PreH10 : (l <= (Zlength (ns)))) (PreH11 : (l <= (Zlength (hs)))) (PreH12 : ((Zlength (bs)) = 8)) (PreH13 : ((Zlength (sh)) = 256)) (PreH14 : (Prepared ns l bs sh )) (PreH15 : (nonzero_bytes hs )) (PreH16 : (nonzero_bytes ns )) (PreH17 : (5 <= (Zlength (ns)))) (PreH18 : (4 <= (Zlength (hs)))) (PreH19 : ((Zlength (ns)) <= UINT_MAX)) (PreH20 : ((Zlength (hs)) <= UINT_MAX)) ,
  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ ((Znth l (app (hs) ((cons (0) ((@nil Z))))) 0) = 0) ” 
  &&  “ ((Znth l (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (0 <= l) ” 
  &&  “ (l <= (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ”
  &&  (((n_pre + (l * sizeof(UCHAR)))) # UChar  |-> (Znth l (app (ns) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i n_pre l 0 ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_12 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((jp + k ) < l_2)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l_2 = (Zlength (ns)))) (PreH9 : (l_2 <= (Zlength (hs)))) (PreH10 : (0 <= ip)) (PreH11 : (ip <= UINT_MAX)) (PreH12 : ((-1) <= (Idx (ip)))) (PreH13 : ((Idx (ip)) < jp)) (PreH14 : (0 <= jp)) (PreH15 : (1 <= k)) (PreH16 : (k <= p)) (PreH17 : ((jp + k ) <= l_2)) (PreH18 : (p <= l_2)) (PreH19 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH20 : (0 <= ((Idx (ip)) + k ))) (PreH21 : (((Idx (ip)) + k ) < l_2)) (PreH22 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH23 : (Prepared ns l_2 bs_2 sh_2 )) (PreH24 : (Scan ns 1 l_2 ip jp k p )) (PreH25 : (nonzero_bytes hs )) (PreH26 : (nonzero_bytes ns )) (PreH27 : (5 <= (Zlength (ns)))) (PreH28 : (4 <= (Zlength (hs)))) (PreH29 : ((Zlength (ns)) <= UINT_MAX)) (PreH30 : ((Zlength (hs)) <= UINT_MAX)) (PreH31 : (l = (Zlength (ns)))) (PreH32 : (5 <= l)) (PreH33 : (l <= (Zlength (hs)))) (PreH34 : (Prepared ns l bs sh )) ,
  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  “ ((jp + k ) < l_2) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l_2 = (Zlength (ns))) ” 
  &&  “ (l_2 <= (Zlength (hs))) ” 
  &&  “ (0 <= ip) ” 
  &&  “ (ip <= UINT_MAX) ” 
  &&  “ ((-1) <= (Idx (ip))) ” 
  &&  “ ((Idx (ip)) < jp) ” 
  &&  “ (0 <= jp) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k <= p) ” 
  &&  “ ((jp + k ) <= l_2) ” 
  &&  “ (p <= l_2) ” 
  &&  “ ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k )) ” 
  &&  “ (0 <= ((Idx (ip)) + k )) ” 
  &&  “ (((Idx (ip)) + k ) < l_2) ” 
  &&  “ ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k )) ” 
  &&  “ (Prepared ns l_2 bs_2 sh_2 ) ” 
  &&  “ (Scan ns 1 l_2 ip jp k p ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (((n_pre + ((unsigned_last_nbits ((ip + k )) (32)) * sizeof(UCHAR)))) # UChar  |-> (Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i n_pre (unsigned_last_nbits ((ip + k )) (32)) 0 ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
.

Definition twoway_strstr_partial_solve_wit_13 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((jp + k ) < l_2)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l_2 = (Zlength (ns)))) (PreH9 : (l_2 <= (Zlength (hs)))) (PreH10 : (0 <= ip)) (PreH11 : (ip <= UINT_MAX)) (PreH12 : ((-1) <= (Idx (ip)))) (PreH13 : ((Idx (ip)) < jp)) (PreH14 : (0 <= jp)) (PreH15 : (1 <= k)) (PreH16 : (k <= p)) (PreH17 : ((jp + k ) <= l_2)) (PreH18 : (p <= l_2)) (PreH19 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH20 : (0 <= ((Idx (ip)) + k ))) (PreH21 : (((Idx (ip)) + k ) < l_2)) (PreH22 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH23 : (Prepared ns l_2 bs_2 sh_2 )) (PreH24 : (Scan ns 1 l_2 ip jp k p )) (PreH25 : (nonzero_bytes hs )) (PreH26 : (nonzero_bytes ns )) (PreH27 : (5 <= (Zlength (ns)))) (PreH28 : (4 <= (Zlength (hs)))) (PreH29 : ((Zlength (ns)) <= UINT_MAX)) (PreH30 : ((Zlength (hs)) <= UINT_MAX)) (PreH31 : (l = (Zlength (ns)))) (PreH32 : (5 <= l)) (PreH33 : (l <= (Zlength (hs)))) (PreH34 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  “ ((jp + k ) < l_2) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l_2 = (Zlength (ns))) ” 
  &&  “ (l_2 <= (Zlength (hs))) ” 
  &&  “ (0 <= ip) ” 
  &&  “ (ip <= UINT_MAX) ” 
  &&  “ ((-1) <= (Idx (ip))) ” 
  &&  “ ((Idx (ip)) < jp) ” 
  &&  “ (0 <= jp) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k <= p) ” 
  &&  “ ((jp + k ) <= l_2) ” 
  &&  “ (p <= l_2) ” 
  &&  “ ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k )) ” 
  &&  “ (0 <= ((Idx (ip)) + k )) ” 
  &&  “ (((Idx (ip)) + k ) < l_2) ” 
  &&  “ ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k )) ” 
  &&  “ (Prepared ns l_2 bs_2 sh_2 ) ” 
  &&  “ (Scan ns 1 l_2 ip jp k p ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (((n_pre + ((jp + k ) * sizeof(UCHAR)))) # UChar  |-> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i n_pre (jp + k ) 0 ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
.

Definition twoway_strstr_partial_solve_wit_14 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((jp + k ) < l_2)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l_2 = (Zlength (ns)))) (PreH10 : (l_2 <= (Zlength (hs)))) (PreH11 : (0 <= ip)) (PreH12 : (ip <= UINT_MAX)) (PreH13 : ((-1) <= (Idx (ip)))) (PreH14 : ((Idx (ip)) < jp)) (PreH15 : (0 <= jp)) (PreH16 : (1 <= k)) (PreH17 : (k <= p)) (PreH18 : ((jp + k ) <= l_2)) (PreH19 : (p <= l_2)) (PreH20 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH21 : (0 <= ((Idx (ip)) + k ))) (PreH22 : (((Idx (ip)) + k ) < l_2)) (PreH23 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH24 : (Prepared ns l_2 bs_2 sh_2 )) (PreH25 : (Scan ns 1 l_2 ip jp k p )) (PreH26 : (nonzero_bytes hs )) (PreH27 : (nonzero_bytes ns )) (PreH28 : (5 <= (Zlength (ns)))) (PreH29 : (4 <= (Zlength (hs)))) (PreH30 : ((Zlength (ns)) <= UINT_MAX)) (PreH31 : ((Zlength (hs)) <= UINT_MAX)) (PreH32 : (l = (Zlength (ns)))) (PreH33 : (5 <= l)) (PreH34 : (l <= (Zlength (hs)))) (PreH35 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  “ ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0)) ” 
  &&  “ ((jp + k ) < l_2) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l_2 = (Zlength (ns))) ” 
  &&  “ (l_2 <= (Zlength (hs))) ” 
  &&  “ (0 <= ip) ” 
  &&  “ (ip <= UINT_MAX) ” 
  &&  “ ((-1) <= (Idx (ip))) ” 
  &&  “ ((Idx (ip)) < jp) ” 
  &&  “ (0 <= jp) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k <= p) ” 
  &&  “ ((jp + k ) <= l_2) ” 
  &&  “ (p <= l_2) ” 
  &&  “ ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k )) ” 
  &&  “ (0 <= ((Idx (ip)) + k )) ” 
  &&  “ (((Idx (ip)) + k ) < l_2) ” 
  &&  “ ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k )) ” 
  &&  “ (Prepared ns l_2 bs_2 sh_2 ) ” 
  &&  “ (Scan ns 1 l_2 ip jp k p ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (((n_pre + ((unsigned_last_nbits ((ip + k )) (32)) * sizeof(UCHAR)))) # UChar  |-> (Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i n_pre (unsigned_last_nbits ((ip + k )) (32)) 0 ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
.

Definition twoway_strstr_partial_solve_wit_15 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (p: Z) (k: Z) (jp: Z) (ip: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((jp + k ) < l_2)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l_2 = (Zlength (ns)))) (PreH10 : (l_2 <= (Zlength (hs)))) (PreH11 : (0 <= ip)) (PreH12 : (ip <= UINT_MAX)) (PreH13 : ((-1) <= (Idx (ip)))) (PreH14 : ((Idx (ip)) < jp)) (PreH15 : (0 <= jp)) (PreH16 : (1 <= k)) (PreH17 : (k <= p)) (PreH18 : ((jp + k ) <= l_2)) (PreH19 : (p <= l_2)) (PreH20 : ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k ))) (PreH21 : (0 <= ((Idx (ip)) + k ))) (PreH22 : (((Idx (ip)) + k ) < l_2)) (PreH23 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH24 : (Prepared ns l_2 bs_2 sh_2 )) (PreH25 : (Scan ns 1 l_2 ip jp k p )) (PreH26 : (nonzero_bytes hs )) (PreH27 : (nonzero_bytes ns )) (PreH28 : (5 <= (Zlength (ns)))) (PreH29 : (4 <= (Zlength (hs)))) (PreH30 : ((Zlength (ns)) <= UINT_MAX)) (PreH31 : ((Zlength (hs)) <= UINT_MAX)) (PreH32 : (l = (Zlength (ns)))) (PreH33 : (5 <= l)) (PreH34 : (l <= (Zlength (hs)))) (PreH35 : (Prepared ns l bs sh )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  “ ((Znth (unsigned_last_nbits ((ip + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0)) ” 
  &&  “ ((jp + k ) < l_2) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l_2 = (Zlength (ns))) ” 
  &&  “ (l_2 <= (Zlength (hs))) ” 
  &&  “ (0 <= ip) ” 
  &&  “ (ip <= UINT_MAX) ” 
  &&  “ ((-1) <= (Idx (ip))) ” 
  &&  “ ((Idx (ip)) < jp) ” 
  &&  “ (0 <= jp) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k <= p) ” 
  &&  “ ((jp + k ) <= l_2) ” 
  &&  “ (p <= l_2) ” 
  &&  “ ((unsigned_last_nbits ((ip + k )) (32)) = ((Idx (ip)) + k )) ” 
  &&  “ (0 <= ((Idx (ip)) + k )) ” 
  &&  “ (((Idx (ip)) + k ) < l_2) ” 
  &&  “ ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k )) ” 
  &&  “ (Prepared ns l_2 bs_2 sh_2 ) ” 
  &&  “ (Scan ns 1 l_2 ip jp k p ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ”
  &&  (((n_pre + ((jp + k ) * sizeof(UCHAR)))) # UChar  |-> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i n_pre (jp + k ) 0 ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
.

Definition twoway_strstr_partial_solve_wit_16 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((jp + k ) < l_2)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l_2 = (Zlength (ns)))) (PreH9 : (l_2 <= (Zlength (hs)))) (PreH10 : (0 <= ip_2)) (PreH11 : (ip_2 <= UINT_MAX)) (PreH12 : ((-1) <= (Idx (ip_2)))) (PreH13 : ((Idx (ip_2)) < jp)) (PreH14 : (0 <= jp)) (PreH15 : (1 <= k)) (PreH16 : (k <= p_2)) (PreH17 : ((jp + k ) <= l_2)) (PreH18 : (p_2 <= l_2)) (PreH19 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH20 : (0 <= ((Idx (ip_2)) + k ))) (PreH21 : (((Idx (ip_2)) + k ) < l_2)) (PreH22 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH23 : (Prepared ns l_2 bs_2 sh_2 )) (PreH24 : (Suffix ns 1 ms p0 )) (PreH25 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH26 : (nonzero_bytes hs )) (PreH27 : (nonzero_bytes ns )) (PreH28 : (5 <= (Zlength (ns)))) (PreH29 : (4 <= (Zlength (hs)))) (PreH30 : ((Zlength (ns)) <= UINT_MAX)) (PreH31 : ((Zlength (hs)) <= UINT_MAX)) (PreH32 : (l = (Zlength (ns)))) (PreH33 : (l <= (Zlength (hs)))) (PreH34 : (Prepared ns l bs sh )) (PreH35 : (Suffix ns 1 ip p )) ,
  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  “ ((jp + k ) < l_2) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l_2 = (Zlength (ns))) ” 
  &&  “ (l_2 <= (Zlength (hs))) ” 
  &&  “ (0 <= ip_2) ” 
  &&  “ (ip_2 <= UINT_MAX) ” 
  &&  “ ((-1) <= (Idx (ip_2))) ” 
  &&  “ ((Idx (ip_2)) < jp) ” 
  &&  “ (0 <= jp) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k <= p_2) ” 
  &&  “ ((jp + k ) <= l_2) ” 
  &&  “ (p_2 <= l_2) ” 
  &&  “ ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k )) ” 
  &&  “ (0 <= ((Idx (ip_2)) + k )) ” 
  &&  “ (((Idx (ip_2)) + k ) < l_2) ” 
  &&  “ ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k )) ” 
  &&  “ (Prepared ns l_2 bs_2 sh_2 ) ” 
  &&  “ (Suffix ns 1 ms p0 ) ” 
  &&  “ (Scan ns (-1) l_2 ip_2 jp k p_2 ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (Suffix ns 1 ip p ) ”
  &&  (((n_pre + ((unsigned_last_nbits ((ip_2 + k )) (32)) * sizeof(UCHAR)))) # UChar  |-> (Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i n_pre (unsigned_last_nbits ((ip_2 + k )) (32)) 0 ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
.

Definition twoway_strstr_partial_solve_wit_17 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((jp + k ) < l_2)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l_2 = (Zlength (ns)))) (PreH9 : (l_2 <= (Zlength (hs)))) (PreH10 : (0 <= ip_2)) (PreH11 : (ip_2 <= UINT_MAX)) (PreH12 : ((-1) <= (Idx (ip_2)))) (PreH13 : ((Idx (ip_2)) < jp)) (PreH14 : (0 <= jp)) (PreH15 : (1 <= k)) (PreH16 : (k <= p_2)) (PreH17 : ((jp + k ) <= l_2)) (PreH18 : (p_2 <= l_2)) (PreH19 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH20 : (0 <= ((Idx (ip_2)) + k ))) (PreH21 : (((Idx (ip_2)) + k ) < l_2)) (PreH22 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH23 : (Prepared ns l_2 bs_2 sh_2 )) (PreH24 : (Suffix ns 1 ms p0 )) (PreH25 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH26 : (nonzero_bytes hs )) (PreH27 : (nonzero_bytes ns )) (PreH28 : (5 <= (Zlength (ns)))) (PreH29 : (4 <= (Zlength (hs)))) (PreH30 : ((Zlength (ns)) <= UINT_MAX)) (PreH31 : ((Zlength (hs)) <= UINT_MAX)) (PreH32 : (l = (Zlength (ns)))) (PreH33 : (l <= (Zlength (hs)))) (PreH34 : (Prepared ns l bs sh )) (PreH35 : (Suffix ns 1 ip p )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  “ ((jp + k ) < l_2) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l_2 = (Zlength (ns))) ” 
  &&  “ (l_2 <= (Zlength (hs))) ” 
  &&  “ (0 <= ip_2) ” 
  &&  “ (ip_2 <= UINT_MAX) ” 
  &&  “ ((-1) <= (Idx (ip_2))) ” 
  &&  “ ((Idx (ip_2)) < jp) ” 
  &&  “ (0 <= jp) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k <= p_2) ” 
  &&  “ ((jp + k ) <= l_2) ” 
  &&  “ (p_2 <= l_2) ” 
  &&  “ ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k )) ” 
  &&  “ (0 <= ((Idx (ip_2)) + k )) ” 
  &&  “ (((Idx (ip_2)) + k ) < l_2) ” 
  &&  “ ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k )) ” 
  &&  “ (Prepared ns l_2 bs_2 sh_2 ) ” 
  &&  “ (Suffix ns 1 ms p0 ) ” 
  &&  “ (Scan ns (-1) l_2 ip_2 jp k p_2 ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (Suffix ns 1 ip p ) ”
  &&  (((n_pre + ((jp + k ) * sizeof(UCHAR)))) # UChar  |-> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i n_pre (jp + k ) 0 ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
.

Definition twoway_strstr_partial_solve_wit_18 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((jp + k ) < l_2)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l_2 = (Zlength (ns)))) (PreH10 : (l_2 <= (Zlength (hs)))) (PreH11 : (0 <= ip_2)) (PreH12 : (ip_2 <= UINT_MAX)) (PreH13 : ((-1) <= (Idx (ip_2)))) (PreH14 : ((Idx (ip_2)) < jp)) (PreH15 : (0 <= jp)) (PreH16 : (1 <= k)) (PreH17 : (k <= p_2)) (PreH18 : ((jp + k ) <= l_2)) (PreH19 : (p_2 <= l_2)) (PreH20 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH21 : (0 <= ((Idx (ip_2)) + k ))) (PreH22 : (((Idx (ip_2)) + k ) < l_2)) (PreH23 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH24 : (Prepared ns l_2 bs_2 sh_2 )) (PreH25 : (Suffix ns 1 ms p0 )) (PreH26 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (l <= (Zlength (hs)))) (PreH35 : (Prepared ns l bs sh )) (PreH36 : (Suffix ns 1 ip p )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  “ ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0)) ” 
  &&  “ ((jp + k ) < l_2) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l_2 = (Zlength (ns))) ” 
  &&  “ (l_2 <= (Zlength (hs))) ” 
  &&  “ (0 <= ip_2) ” 
  &&  “ (ip_2 <= UINT_MAX) ” 
  &&  “ ((-1) <= (Idx (ip_2))) ” 
  &&  “ ((Idx (ip_2)) < jp) ” 
  &&  “ (0 <= jp) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k <= p_2) ” 
  &&  “ ((jp + k ) <= l_2) ” 
  &&  “ (p_2 <= l_2) ” 
  &&  “ ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k )) ” 
  &&  “ (0 <= ((Idx (ip_2)) + k )) ” 
  &&  “ (((Idx (ip_2)) + k ) < l_2) ” 
  &&  “ ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k )) ” 
  &&  “ (Prepared ns l_2 bs_2 sh_2 ) ” 
  &&  “ (Suffix ns 1 ms p0 ) ” 
  &&  “ (Scan ns (-1) l_2 ip_2 jp k p_2 ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (Suffix ns 1 ip p ) ”
  &&  (((n_pre + ((unsigned_last_nbits ((ip_2 + k )) (32)) * sizeof(UCHAR)))) # UChar  |-> (Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i n_pre (unsigned_last_nbits ((ip_2 + k )) (32)) 0 ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
.

Definition twoway_strstr_partial_solve_wit_19 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ip: Z) (ms: Z) (p0: Z) (bs_2: (@list Z)) (sh_2: (@list Z)) (p_2: Z) (k: Z) (jp: Z) (ip_2: Z) (l_2: Z) (PreH1 : ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((jp + k ) < l_2)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l_2 = (Zlength (ns)))) (PreH10 : (l_2 <= (Zlength (hs)))) (PreH11 : (0 <= ip_2)) (PreH12 : (ip_2 <= UINT_MAX)) (PreH13 : ((-1) <= (Idx (ip_2)))) (PreH14 : ((Idx (ip_2)) < jp)) (PreH15 : (0 <= jp)) (PreH16 : (1 <= k)) (PreH17 : (k <= p_2)) (PreH18 : ((jp + k ) <= l_2)) (PreH19 : (p_2 <= l_2)) (PreH20 : ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k ))) (PreH21 : (0 <= ((Idx (ip_2)) + k ))) (PreH22 : (((Idx (ip_2)) + k ) < l_2)) (PreH23 : ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k ))) (PreH24 : (Prepared ns l_2 bs_2 sh_2 )) (PreH25 : (Suffix ns 1 ms p0 )) (PreH26 : (Scan ns (-1) l_2 ip_2 jp k p_2 )) (PreH27 : (nonzero_bytes hs )) (PreH28 : (nonzero_bytes ns )) (PreH29 : (5 <= (Zlength (ns)))) (PreH30 : (4 <= (Zlength (hs)))) (PreH31 : ((Zlength (ns)) <= UINT_MAX)) (PreH32 : ((Zlength (hs)) <= UINT_MAX)) (PreH33 : (l = (Zlength (ns)))) (PreH34 : (l <= (Zlength (hs)))) (PreH35 : (Prepared ns l bs sh )) (PreH36 : (Suffix ns 1 ip p )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
|--
  “ ((Znth (unsigned_last_nbits ((ip_2 + k )) (32)) (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0)) ” 
  &&  “ ((jp + k ) < l_2) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l_2 = (Zlength (ns))) ” 
  &&  “ (l_2 <= (Zlength (hs))) ” 
  &&  “ (0 <= ip_2) ” 
  &&  “ (ip_2 <= UINT_MAX) ” 
  &&  “ ((-1) <= (Idx (ip_2))) ” 
  &&  “ ((Idx (ip_2)) < jp) ” 
  &&  “ (0 <= jp) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k <= p_2) ” 
  &&  “ ((jp + k ) <= l_2) ” 
  &&  “ (p_2 <= l_2) ” 
  &&  “ ((unsigned_last_nbits ((ip_2 + k )) (32)) = ((Idx (ip_2)) + k )) ” 
  &&  “ (0 <= ((Idx (ip_2)) + k )) ” 
  &&  “ (((Idx (ip_2)) + k ) < l_2) ” 
  &&  “ ((unsigned_last_nbits ((jp + k )) (32)) = (jp + k )) ” 
  &&  “ (Prepared ns l_2 bs_2 sh_2 ) ” 
  &&  “ (Suffix ns 1 ms p0 ) ” 
  &&  “ (Scan ns (-1) l_2 ip_2 jp k p_2 ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (Suffix ns 1 ip p ) ”
  &&  (((n_pre + ((jp + k ) * sizeof(UCHAR)))) # UChar  |-> (Znth (jp + k ) (app (ns) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i n_pre (jp + k ) 0 ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs_2 )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh_2 )
.

Definition twoway_strstr_partial_solve_wit_20_pure := 
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ms: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (l <= (Zlength (hs)))) (PreH9 : (Prepared ns l bs sh )) (PreH10 : (Candidate ns ms p )) (PreH11 : (0 <= (Cut (ms)))) (PreH12 : ((Cut (ms)) < l)) (PreH13 : (1 <= p)) (PreH14 : ((p + (Cut (ms)) ) <= l)) (PreH15 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  EX (off: Z) ,
  “ ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 )) ” 
  &&  “ ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= (l + 1 )) ” 
  &&  “ (0 <= off) ” 
  &&  “ ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off * sizeof(UCHAR)))) ”
) \/
(
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ms: Z) (PreH1 : (ms <= UINT_MAX)) (PreH2 : (p <= UINT_MAX)) (PreH3 : (l <= UINT_MAX)) (PreH4 : (ms >= 0)) (PreH5 : (p >= 0)) (PreH6 : (l >= 0)) (PreH7 : (nonzero_bytes hs )) (PreH8 : (nonzero_bytes ns )) (PreH9 : (5 <= (Zlength (ns)))) (PreH10 : (4 <= (Zlength (hs)))) (PreH11 : ((Zlength (ns)) <= UINT_MAX)) (PreH12 : ((Zlength (hs)) <= UINT_MAX)) (PreH13 : (l = (Zlength (ns)))) (PreH14 : (l <= (Zlength (hs)))) (PreH15 : (Prepared ns l bs sh )) (PreH16 : (Candidate ns ms p )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : ((p + (Cut (ms)) ) <= l)) (PreH21 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) ,
  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "h" ) )) # Ptr  |-> h_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
  **  ((( &( "mem" ) )) # UInt  |->_)
  **  ((( &( "mem0" ) )) # UInt  |->_)
|--
  EX (off: Z) ,
  “ ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 )) ” 
  &&  “ ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 )) ” 
  &&  “ (0 <= off) ” 
  &&  “ ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off * sizeof(UCHAR)))) ”
).

Definition twoway_strstr_partial_solve_wit_20_aux := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (l: Z) (p: Z) (ms: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (l <= (Zlength (hs)))) (PreH9 : (Prepared ns l bs sh )) (PreH10 : (Candidate ns ms p )) (PreH11 : (0 <= (Cut (ms)))) (PreH12 : ((Cut (ms)) < l)) (PreH13 : (1 <= p)) (PreH14 : ((p + (Cut (ms)) ) <= l)) (PreH15 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) ,
  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  EX (off: Z) ,
  “ ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= ((Zlength (ns)) + 1 )) ” 
  &&  “ ((off + (unsigned_last_nbits ((ms + 1 )) (32)) ) <= (l + 1 )) ” 
  &&  “ (0 <= off) ” 
  &&  “ ((n_pre + (p * sizeof(UCHAR))) = (n_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (l <= (Zlength (hs))) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (Candidate ns ms p ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ ((p + (Cut (ms)) ) <= l) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ”
  &&  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ((Zlength (hs)) + 1 ) (app (hs) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_20 := twoway_strstr_partial_solve_wit_20_pure -> twoway_strstr_partial_solve_wit_20_aux.

Definition twoway_strstr_partial_solve_wit_21_pure := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (grow: Z) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : (grow = (Grow (l)))) (PreH31 : (nonzero_bytes (sublist (ending) ((Zlength (hs))) (hs)) )) (PreH32 : ((Zlength ((sublist (ending) ((Zlength (hs))) (hs)))) = ((Zlength (hs)) - ending ))) ,
  ((( &( "z2" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "l" ) )) # UInt  |-> l)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "mem0" ) )) # UInt  |-> mem0)
  **  ((( &( "p" ) )) # UInt  |-> p)
  **  ((( &( "ms" ) )) # UInt  |-> ms)
  **  ((( &( "mem" ) )) # UInt  |-> mem)
  **  ((( &( "grow" ) )) # UInt  |-> grow)
  **  (UCharArray.full h_pre ending (sublist (0) (ending) (hs)) )
  **  (UCharArray.full z ((Zlength ((sublist (ending) ((Zlength (hs))) (hs)))) + 1 ) (app ((sublist (ending) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
  **  ((( &( "ip" ) )) # UInt  |->_)
  **  ((( &( "jp" ) )) # UInt  |->_)
  **  ((( &( "k" ) )) # UInt  |->_)
  **  ((( &( "p0" ) )) # UInt  |->_)
|--
  “ (0 = 0) ” 
  &&  “ (nonzero_bytes (sublist (ending) ((Zlength (hs))) (hs)) ) ”
.

Definition twoway_strstr_partial_solve_wit_21_aux := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (grow: Z) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : (grow = (Grow (l)))) (PreH31 : (nonzero_bytes (sublist (ending) ((Zlength (hs))) (hs)) )) (PreH32 : ((Zlength ((sublist (ending) ((Zlength (hs))) (hs)))) = ((Zlength (hs)) - ending ))) ,
  (UCharArray.full h_pre ending (sublist (0) (ending) (hs)) )
  **  (UCharArray.full z ((Zlength ((sublist (ending) ((Zlength (hs))) (hs)))) + 1 ) (app ((sublist (ending) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (0 = 0) ” 
  &&  “ (nonzero_bytes (sublist (ending) ((Zlength (hs))) (hs)) ) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ (grow = (Grow (l))) ” 
  &&  “ (nonzero_bytes (sublist (ending) ((Zlength (hs))) (hs)) ) ” 
  &&  “ ((Zlength ((sublist (ending) ((Zlength (hs))) (hs)))) = ((Zlength (hs)) - ending )) ”
  &&  (UCharArray.full z ((Zlength ((sublist (ending) ((Zlength (hs))) (hs)))) + 1 ) (app ((sublist (ending) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre ending (sublist (0) (ending) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_21 := twoway_strstr_partial_solve_wit_21_pure -> twoway_strstr_partial_solve_wit_21_aux.

Definition twoway_strstr_partial_solve_wit_22 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) ,
  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ”
  &&  (((h + ((l - 1 ) * sizeof(UCHAR)))) # UChar  |-> (Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i h (l - 1 ) 0 (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_23 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) ,
  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ”
  &&  (((( &( "byteset" ) ) + (((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) * sizeof(UINT)))) # UInt  |-> (Znth ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs 0))
  **  (UIntArray.missing_i ( &( "byteset" ) ) ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) 0 8 bs )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_24 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) ,
  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ”
  &&  (((h + ((l - 1 ) * sizeof(UCHAR)))) # UChar  |-> (Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i h (l - 1 ) 0 (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_25 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH35 : ((Z.land (Znth ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32))) <> 0)) ,
  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ” 
  &&  “ ((Z.land (Znth ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32))) <> 0) ”
  &&  (((h + ((l - 1 ) * sizeof(UCHAR)))) # UChar  |-> (Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i h (l - 1 ) 0 (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_26 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (bs: (@list Z)) (sh: (@list Z)) (off: Z) (ending: Z) (l: Z) (h: Z) (z: Z) (mem0: Z) (p: Z) (ms: Z) (mem: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)))) (PreH32 : ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256)) (PreH33 : (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ))) (PreH34 : (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8)) (PreH35 : ((Z.land (Znth ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32))) <> 0)) ,
  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= (Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) < 256) ” 
  &&  “ (0 <= ((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 )) ” 
  &&  “ (((Znth ((l - 1 )) ((app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z)))))) (0)) ÷ 32 ) < 8) ” 
  &&  “ ((Z.land (Znth ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) ÷ (8 * 4 ) ) bs 0) (unsigned_last_nbits ((Z.shiftl 1 ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) % ( (8 * 4 ) ) ))) (32))) <> 0) ”
  &&  (((( &( "shift" ) ) + ((Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) * sizeof(UINT)))) # UInt  |-> (Znth (Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) sh 0))
  **  (UIntArray.missing_i ( &( "shift" ) ) (Znth (l - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0) 0 256 sh )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
.

Definition twoway_strstr_partial_solve_wit_27 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : (nonzero_bytes hs )) (PreH2 : (nonzero_bytes ns )) (PreH3 : (5 <= (Zlength (ns)))) (PreH4 : (4 <= (Zlength (hs)))) (PreH5 : ((Zlength (ns)) <= UINT_MAX)) (PreH6 : ((Zlength (hs)) <= UINT_MAX)) (PreH7 : (l = (Zlength (ns)))) (PreH8 : (5 <= l)) (PreH9 : (0 <= off)) (PreH10 : (off <= ending)) (PreH11 : (ending <= (Zlength (hs)))) (PreH12 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH13 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH14 : (Plan ns ms p mem0 )) (PreH15 : (0 <= (Cut (ms)))) (PreH16 : ((Cut (ms)) < l)) (PreH17 : (1 <= p)) (PreH18 : (p <= l)) (PreH19 : (0 <= mem0)) (PreH20 : (mem0 < l)) (PreH21 : (0 <= mem)) (PreH22 : (mem <= mem0)) (PreH23 : (Memory mem mem0 )) (PreH24 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH25 : (NoEarlier hs ns off )) (PreH26 : (EqRange hs ns off 0 mem )) (PreH27 : ((Zlength (bs)) = 8)) (PreH28 : ((Zlength (sh)) = 256)) (PreH29 : (Prepared ns l bs sh )) (PreH30 : ((off + l ) <= ending)) (PreH31 : (0 <= k)) (PreH32 : (k <= l)) (PreH33 : ((Cut (ms)) <= k)) (PreH34 : (mem <= k)) (PreH35 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k )) ,
  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= l) ” 
  &&  “ ((Cut (ms)) <= k) ” 
  &&  “ (mem <= k) ” 
  &&  “ (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k ) ”
  &&  (((n_pre + (k * sizeof(UCHAR)))) # UChar  |-> (Znth k (app (ns) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i n_pre k 0 ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_28 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off)) (PreH11 : (off <= ending)) (PreH12 : (ending <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off )) (PreH27 : (EqRange hs ns off 0 mem )) (PreH28 : ((Zlength (bs)) = 8)) (PreH29 : ((Zlength (sh)) = 256)) (PreH30 : (Prepared ns l bs sh )) (PreH31 : ((off + l ) <= ending)) (PreH32 : (0 <= k)) (PreH33 : (k <= l)) (PreH34 : ((Cut (ms)) <= k)) (PreH35 : (mem <= k)) (PreH36 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= l) ” 
  &&  “ ((Cut (ms)) <= k) ” 
  &&  “ (mem <= k) ” 
  &&  “ (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k ) ”
  &&  (((n_pre + (k * sizeof(UCHAR)))) # UChar  |-> (Znth k (app (ns) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i n_pre k 0 ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_29 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off)) (PreH11 : (off <= ending)) (PreH12 : (ending <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off )) (PreH27 : (EqRange hs ns off 0 mem )) (PreH28 : ((Zlength (bs)) = 8)) (PreH29 : ((Zlength (sh)) = 256)) (PreH30 : (Prepared ns l bs sh )) (PreH31 : ((off + l ) <= ending)) (PreH32 : (0 <= k)) (PreH33 : (k <= l)) (PreH34 : ((Cut (ms)) <= k)) (PreH35 : (mem <= k)) (PreH36 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= l) ” 
  &&  “ ((Cut (ms)) <= k) ” 
  &&  “ (mem <= k) ” 
  &&  “ (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k ) ”
  &&  (((h + (k * sizeof(UCHAR)))) # UChar  |-> (Znth k (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i h k 0 (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_30 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) = 0)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off)) (PreH11 : (off <= ending)) (PreH12 : (ending <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off )) (PreH27 : (EqRange hs ns off 0 mem )) (PreH28 : ((Zlength (bs)) = 8)) (PreH29 : ((Zlength (sh)) = 256)) (PreH30 : (Prepared ns l bs sh )) (PreH31 : ((off + l ) <= ending)) (PreH32 : (0 <= k)) (PreH33 : (k <= l)) (PreH34 : ((Cut (ms)) <= k)) (PreH35 : (mem <= k)) (PreH36 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) = 0) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= l) ” 
  &&  “ ((Cut (ms)) <= k) ” 
  &&  “ (mem <= k) ” 
  &&  “ (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k ) ”
  &&  (((n_pre + (k * sizeof(UCHAR)))) # UChar  |-> (Znth k (app (ns) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i n_pre k 0 ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_31 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth k (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0)) (PreH3 : (nonzero_bytes hs )) (PreH4 : (nonzero_bytes ns )) (PreH5 : (5 <= (Zlength (ns)))) (PreH6 : (4 <= (Zlength (hs)))) (PreH7 : ((Zlength (ns)) <= UINT_MAX)) (PreH8 : ((Zlength (hs)) <= UINT_MAX)) (PreH9 : (l = (Zlength (ns)))) (PreH10 : (5 <= l)) (PreH11 : (0 <= off)) (PreH12 : (off <= ending)) (PreH13 : (ending <= (Zlength (hs)))) (PreH14 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH15 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH16 : (Plan ns ms p mem0 )) (PreH17 : (0 <= (Cut (ms)))) (PreH18 : ((Cut (ms)) < l)) (PreH19 : (1 <= p)) (PreH20 : (p <= l)) (PreH21 : (0 <= mem0)) (PreH22 : (mem0 < l)) (PreH23 : (0 <= mem)) (PreH24 : (mem <= mem0)) (PreH25 : (Memory mem mem0 )) (PreH26 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH27 : (NoEarlier hs ns off )) (PreH28 : (EqRange hs ns off 0 mem )) (PreH29 : ((Zlength (bs)) = 8)) (PreH30 : ((Zlength (sh)) = 256)) (PreH31 : (Prepared ns l bs sh )) (PreH32 : ((off + l ) <= ending)) (PreH33 : (0 <= k)) (PreH34 : (k <= l)) (PreH35 : ((Cut (ms)) <= k)) (PreH36 : (mem <= k)) (PreH37 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k )) ,
  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> (Znth k (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0)) ” 
  &&  “ ((Znth k (app (ns) ((cons (0) ((@nil Z))))) 0) <> 0) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= l) ” 
  &&  “ ((Cut (ms)) <= k) ” 
  &&  “ (mem <= k) ” 
  &&  “ (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) k ) ”
  &&  (((n_pre + (k * sizeof(UCHAR)))) # UChar  |-> (Znth k (app (ns) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i n_pre k 0 ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_32 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : (k > mem)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off)) (PreH11 : (off <= ending)) (PreH12 : (ending <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off )) (PreH27 : (EqRange hs ns off 0 mem )) (PreH28 : ((Zlength (bs)) = 8)) (PreH29 : ((Zlength (sh)) = 256)) (PreH30 : (Prepared ns l bs sh )) (PreH31 : ((off + l ) <= ending)) (PreH32 : (0 <= k)) (PreH33 : (k <= (Cut (ms)))) (PreH34 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) l )) (PreH35 : (EqRange hs ns off k (Cut (ms)) )) ,
  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (k > mem) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= (Cut (ms))) ” 
  &&  “ (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) l ) ” 
  &&  “ (EqRange hs ns off k (Cut (ms)) ) ”
  &&  (((n_pre + ((k - 1 ) * sizeof(UCHAR)))) # UChar  |-> (Znth (k - 1 ) (app (ns) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i n_pre (k - 1 ) 0 ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Definition twoway_strstr_partial_solve_wit_33 := 
forall (n_pre: Z) (h_pre: Z) (ns: (@list Z)) (hs: (@list Z)) (k: Z) (sh: (@list Z)) (bs: (@list Z)) (mem: Z) (ms: Z) (p: Z) (mem0: Z) (z: Z) (h: Z) (ending: Z) (off: Z) (l: Z) (PreH1 : (k > mem)) (PreH2 : (nonzero_bytes hs )) (PreH3 : (nonzero_bytes ns )) (PreH4 : (5 <= (Zlength (ns)))) (PreH5 : (4 <= (Zlength (hs)))) (PreH6 : ((Zlength (ns)) <= UINT_MAX)) (PreH7 : ((Zlength (hs)) <= UINT_MAX)) (PreH8 : (l = (Zlength (ns)))) (PreH9 : (5 <= l)) (PreH10 : (0 <= off)) (PreH11 : (off <= ending)) (PreH12 : (ending <= (Zlength (hs)))) (PreH13 : (h = (h_pre + (off * sizeof(UCHAR))))) (PreH14 : (z = (h_pre + (ending * sizeof(UCHAR))))) (PreH15 : (Plan ns ms p mem0 )) (PreH16 : (0 <= (Cut (ms)))) (PreH17 : ((Cut (ms)) < l)) (PreH18 : (1 <= p)) (PreH19 : (p <= l)) (PreH20 : (0 <= mem0)) (PreH21 : (mem0 < l)) (PreH22 : (0 <= mem)) (PreH23 : (mem <= mem0)) (PreH24 : (Memory mem mem0 )) (PreH25 : ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms)))) (PreH26 : (NoEarlier hs ns off )) (PreH27 : (EqRange hs ns off 0 mem )) (PreH28 : ((Zlength (bs)) = 8)) (PreH29 : ((Zlength (sh)) = 256)) (PreH30 : (Prepared ns l bs sh )) (PreH31 : ((off + l ) <= ending)) (PreH32 : (0 <= k)) (PreH33 : (k <= (Cut (ms)))) (PreH34 : (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) l )) (PreH35 : (EqRange hs ns off k (Cut (ms)) )) ,
  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UCharArray.full h (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
|--
  “ (k > mem) ” 
  &&  “ (nonzero_bytes hs ) ” 
  &&  “ (nonzero_bytes ns ) ” 
  &&  “ (5 <= (Zlength (ns))) ” 
  &&  “ (4 <= (Zlength (hs))) ” 
  &&  “ ((Zlength (ns)) <= UINT_MAX) ” 
  &&  “ ((Zlength (hs)) <= UINT_MAX) ” 
  &&  “ (l = (Zlength (ns))) ” 
  &&  “ (5 <= l) ” 
  &&  “ (0 <= off) ” 
  &&  “ (off <= ending) ” 
  &&  “ (ending <= (Zlength (hs))) ” 
  &&  “ (h = (h_pre + (off * sizeof(UCHAR)))) ” 
  &&  “ (z = (h_pre + (ending * sizeof(UCHAR)))) ” 
  &&  “ (Plan ns ms p mem0 ) ” 
  &&  “ (0 <= (Cut (ms))) ” 
  &&  “ ((Cut (ms)) < l) ” 
  &&  “ (1 <= p) ” 
  &&  “ (p <= l) ” 
  &&  “ (0 <= mem0) ” 
  &&  “ (mem0 < l) ” 
  &&  “ (0 <= mem) ” 
  &&  “ (mem <= mem0) ” 
  &&  “ (Memory mem mem0 ) ” 
  &&  “ ((unsigned_last_nbits ((ms + 1 )) (32)) = (Cut (ms))) ” 
  &&  “ (NoEarlier hs ns off ) ” 
  &&  “ (EqRange hs ns off 0 mem ) ” 
  &&  “ ((Zlength (bs)) = 8) ” 
  &&  “ ((Zlength (sh)) = 256) ” 
  &&  “ (Prepared ns l bs sh ) ” 
  &&  “ ((off + l ) <= ending) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= (Cut (ms))) ” 
  &&  “ (EqRange hs ns off (Max2 ((Cut (ms))) (mem)) l ) ” 
  &&  “ (EqRange hs ns off k (Cut (ms)) ) ”
  &&  (((h + ((k - 1 ) * sizeof(UCHAR)))) # UChar  |-> (Znth (k - 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) 0))
  **  (UCharArray.missing_i h (k - 1 ) 0 (((Zlength (hs)) - off ) + 1 ) (app ((sublist (off) ((Zlength (hs))) (hs))) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full n_pre ((Zlength (ns)) + 1 ) (app (ns) ((cons (0) ((@nil Z))))) )
  **  (UCharArray.full h_pre off (sublist (0) (off) (hs)) )
  **  (UIntArray.full ( &( "byteset" ) ) 8 bs )
  **  (UIntArray.full ( &( "shift" ) ) 256 sh )
.

Module Type VC_Correct.


Axiom proof_of_twoway_strstr_safety_wit_1 : twoway_strstr_safety_wit_1.
Axiom proof_of_twoway_strstr_safety_wit_2 : twoway_strstr_safety_wit_2.
Axiom proof_of_twoway_strstr_safety_wit_3 : twoway_strstr_safety_wit_3.
Axiom proof_of_twoway_strstr_safety_wit_4 : twoway_strstr_safety_wit_4.
Axiom proof_of_twoway_strstr_safety_wit_5 : twoway_strstr_safety_wit_5.
Axiom proof_of_twoway_strstr_safety_wit_6 : twoway_strstr_safety_wit_6.
Axiom proof_of_twoway_strstr_safety_wit_7 : twoway_strstr_safety_wit_7.
Axiom proof_of_twoway_strstr_safety_wit_8 : twoway_strstr_safety_wit_8.
Axiom proof_of_twoway_strstr_safety_wit_9 : twoway_strstr_safety_wit_9.
Axiom proof_of_twoway_strstr_safety_wit_10 : twoway_strstr_safety_wit_10.
Axiom proof_of_twoway_strstr_safety_wit_11 : twoway_strstr_safety_wit_11.
Axiom proof_of_twoway_strstr_safety_wit_12 : twoway_strstr_safety_wit_12.
Axiom proof_of_twoway_strstr_safety_wit_13 : twoway_strstr_safety_wit_13.
Axiom proof_of_twoway_strstr_safety_wit_14 : twoway_strstr_safety_wit_14.
Axiom proof_of_twoway_strstr_safety_wit_15 : twoway_strstr_safety_wit_15.
Axiom proof_of_twoway_strstr_safety_wit_16 : twoway_strstr_safety_wit_16.
Axiom proof_of_twoway_strstr_safety_wit_17 : twoway_strstr_safety_wit_17.
Axiom proof_of_twoway_strstr_safety_wit_18 : twoway_strstr_safety_wit_18.
Axiom proof_of_twoway_strstr_safety_wit_19 : twoway_strstr_safety_wit_19.
Axiom proof_of_twoway_strstr_safety_wit_20 : twoway_strstr_safety_wit_20.
Axiom proof_of_twoway_strstr_safety_wit_21 : twoway_strstr_safety_wit_21.
Axiom proof_of_twoway_strstr_safety_wit_22 : twoway_strstr_safety_wit_22.
Axiom proof_of_twoway_strstr_safety_wit_23 : twoway_strstr_safety_wit_23.
Axiom proof_of_twoway_strstr_safety_wit_24 : twoway_strstr_safety_wit_24.
Axiom proof_of_twoway_strstr_safety_wit_25 : twoway_strstr_safety_wit_25.
Axiom proof_of_twoway_strstr_safety_wit_26 : twoway_strstr_safety_wit_26.
Axiom proof_of_twoway_strstr_safety_wit_27 : twoway_strstr_safety_wit_27.
Axiom proof_of_twoway_strstr_safety_wit_28 : twoway_strstr_safety_wit_28.
Axiom proof_of_twoway_strstr_safety_wit_29 : twoway_strstr_safety_wit_29.
Axiom proof_of_twoway_strstr_safety_wit_30 : twoway_strstr_safety_wit_30.
Axiom proof_of_twoway_strstr_safety_wit_31 : twoway_strstr_safety_wit_31.
Axiom proof_of_twoway_strstr_safety_wit_32 : twoway_strstr_safety_wit_32.
Axiom proof_of_twoway_strstr_safety_wit_33 : twoway_strstr_safety_wit_33.
Axiom proof_of_twoway_strstr_safety_wit_34 : twoway_strstr_safety_wit_34.
Axiom proof_of_twoway_strstr_safety_wit_35 : twoway_strstr_safety_wit_35.
Axiom proof_of_twoway_strstr_safety_wit_36 : twoway_strstr_safety_wit_36.
Axiom proof_of_twoway_strstr_safety_wit_37 : twoway_strstr_safety_wit_37.
Axiom proof_of_twoway_strstr_safety_wit_38 : twoway_strstr_safety_wit_38.
Axiom proof_of_twoway_strstr_safety_wit_39 : twoway_strstr_safety_wit_39.
Axiom proof_of_twoway_strstr_safety_wit_40 : twoway_strstr_safety_wit_40.
Axiom proof_of_twoway_strstr_safety_wit_41 : twoway_strstr_safety_wit_41.
Axiom proof_of_twoway_strstr_safety_wit_42 : twoway_strstr_safety_wit_42.
Axiom proof_of_twoway_strstr_safety_wit_43 : twoway_strstr_safety_wit_43.
Axiom proof_of_twoway_strstr_safety_wit_44 : twoway_strstr_safety_wit_44.
Axiom proof_of_twoway_strstr_safety_wit_45 : twoway_strstr_safety_wit_45.
Axiom proof_of_twoway_strstr_safety_wit_46 : twoway_strstr_safety_wit_46.
Axiom proof_of_twoway_strstr_safety_wit_47 : twoway_strstr_safety_wit_47.
Axiom proof_of_twoway_strstr_safety_wit_48 : twoway_strstr_safety_wit_48.
Axiom proof_of_twoway_strstr_safety_wit_49 : twoway_strstr_safety_wit_49.
Axiom proof_of_twoway_strstr_safety_wit_50 : twoway_strstr_safety_wit_50.
Axiom proof_of_twoway_strstr_safety_wit_51 : twoway_strstr_safety_wit_51.
Axiom proof_of_twoway_strstr_safety_wit_52 : twoway_strstr_safety_wit_52.
Axiom proof_of_twoway_strstr_safety_wit_53 : twoway_strstr_safety_wit_53.
Axiom proof_of_twoway_strstr_safety_wit_54 : twoway_strstr_safety_wit_54.
Axiom proof_of_twoway_strstr_safety_wit_55 : twoway_strstr_safety_wit_55.
Axiom proof_of_twoway_strstr_safety_wit_56 : twoway_strstr_safety_wit_56.
Axiom proof_of_twoway_strstr_safety_wit_57 : twoway_strstr_safety_wit_57.
Axiom proof_of_twoway_strstr_safety_wit_58 : twoway_strstr_safety_wit_58.
Axiom proof_of_twoway_strstr_safety_wit_59 : twoway_strstr_safety_wit_59.
Axiom proof_of_twoway_strstr_safety_wit_60 : twoway_strstr_safety_wit_60.
Axiom proof_of_twoway_strstr_safety_wit_61 : twoway_strstr_safety_wit_61.
Axiom proof_of_twoway_strstr_safety_wit_62 : twoway_strstr_safety_wit_62.
Axiom proof_of_twoway_strstr_safety_wit_63 : twoway_strstr_safety_wit_63.
Axiom proof_of_twoway_strstr_safety_wit_64 : twoway_strstr_safety_wit_64.
Axiom proof_of_twoway_strstr_safety_wit_65 : twoway_strstr_safety_wit_65.
Axiom proof_of_twoway_strstr_safety_wit_66 : twoway_strstr_safety_wit_66.
Axiom proof_of_twoway_strstr_safety_wit_67 : twoway_strstr_safety_wit_67.
Axiom proof_of_twoway_strstr_safety_wit_68 : twoway_strstr_safety_wit_68.
Axiom proof_of_twoway_strstr_safety_wit_69 : twoway_strstr_safety_wit_69.
Axiom proof_of_twoway_strstr_safety_wit_70 : twoway_strstr_safety_wit_70.
Axiom proof_of_twoway_strstr_safety_wit_71 : twoway_strstr_safety_wit_71.
Axiom proof_of_twoway_strstr_safety_wit_72 : twoway_strstr_safety_wit_72.
Axiom proof_of_twoway_strstr_safety_wit_73 : twoway_strstr_safety_wit_73.
Axiom proof_of_twoway_strstr_safety_wit_74 : twoway_strstr_safety_wit_74.
Axiom proof_of_twoway_strstr_safety_wit_75 : twoway_strstr_safety_wit_75.
Axiom proof_of_twoway_strstr_safety_wit_76 : twoway_strstr_safety_wit_76.
Axiom proof_of_twoway_strstr_safety_wit_77 : twoway_strstr_safety_wit_77.
Axiom proof_of_twoway_strstr_safety_wit_78 : twoway_strstr_safety_wit_78.
Axiom proof_of_twoway_strstr_safety_wit_79 : twoway_strstr_safety_wit_79.
Axiom proof_of_twoway_strstr_safety_wit_80 : twoway_strstr_safety_wit_80.
Axiom proof_of_twoway_strstr_safety_wit_81 : twoway_strstr_safety_wit_81.
Axiom proof_of_twoway_strstr_entail_wit_1 : twoway_strstr_entail_wit_1.
Axiom proof_of_twoway_strstr_entail_wit_2 : twoway_strstr_entail_wit_2.
Axiom proof_of_twoway_strstr_entail_wit_3 : twoway_strstr_entail_wit_3.
Axiom proof_of_twoway_strstr_entail_wit_4_1 : twoway_strstr_entail_wit_4_1.
Axiom proof_of_twoway_strstr_entail_wit_4_2 : twoway_strstr_entail_wit_4_2.
Axiom proof_of_twoway_strstr_entail_wit_5_1 : twoway_strstr_entail_wit_5_1.
Axiom proof_of_twoway_strstr_entail_wit_5_2 : twoway_strstr_entail_wit_5_2.
Axiom proof_of_twoway_strstr_entail_wit_6 : twoway_strstr_entail_wit_6.
Axiom proof_of_twoway_strstr_entail_wit_7 : twoway_strstr_entail_wit_7.
Axiom proof_of_twoway_strstr_entail_wit_8_1 : twoway_strstr_entail_wit_8_1.
Axiom proof_of_twoway_strstr_entail_wit_8_2 : twoway_strstr_entail_wit_8_2.
Axiom proof_of_twoway_strstr_entail_wit_8_3 : twoway_strstr_entail_wit_8_3.
Axiom proof_of_twoway_strstr_entail_wit_8_4 : twoway_strstr_entail_wit_8_4.
Axiom proof_of_twoway_strstr_entail_wit_9 : twoway_strstr_entail_wit_9.
Axiom proof_of_twoway_strstr_entail_wit_10 : twoway_strstr_entail_wit_10.
Axiom proof_of_twoway_strstr_entail_wit_11_1 : twoway_strstr_entail_wit_11_1.
Axiom proof_of_twoway_strstr_entail_wit_11_2 : twoway_strstr_entail_wit_11_2.
Axiom proof_of_twoway_strstr_entail_wit_11_3 : twoway_strstr_entail_wit_11_3.
Axiom proof_of_twoway_strstr_entail_wit_11_4 : twoway_strstr_entail_wit_11_4.
Axiom proof_of_twoway_strstr_entail_wit_12_1 : twoway_strstr_entail_wit_12_1.
Axiom proof_of_twoway_strstr_entail_wit_12_2 : twoway_strstr_entail_wit_12_2.
Axiom proof_of_twoway_strstr_entail_wit_13_1 : twoway_strstr_entail_wit_13_1.
Axiom proof_of_twoway_strstr_entail_wit_13_2 : twoway_strstr_entail_wit_13_2.
Axiom proof_of_twoway_strstr_entail_wit_14_1 : twoway_strstr_entail_wit_14_1.
Axiom proof_of_twoway_strstr_entail_wit_14_2 : twoway_strstr_entail_wit_14_2.
Axiom proof_of_twoway_strstr_entail_wit_15_1 : twoway_strstr_entail_wit_15_1.
Axiom proof_of_twoway_strstr_entail_wit_15_2 : twoway_strstr_entail_wit_15_2.
Axiom proof_of_twoway_strstr_entail_wit_15_3 : twoway_strstr_entail_wit_15_3.
Axiom proof_of_twoway_strstr_entail_wit_16 : twoway_strstr_entail_wit_16.
Axiom proof_of_twoway_strstr_entail_wit_17 : twoway_strstr_entail_wit_17.
Axiom proof_of_twoway_strstr_entail_wit_18_1 : twoway_strstr_entail_wit_18_1.
Axiom proof_of_twoway_strstr_entail_wit_18_2 : twoway_strstr_entail_wit_18_2.
Axiom proof_of_twoway_strstr_entail_wit_19_1 : twoway_strstr_entail_wit_19_1.
Axiom proof_of_twoway_strstr_entail_wit_19_2 : twoway_strstr_entail_wit_19_2.
Axiom proof_of_twoway_strstr_entail_wit_20_1 : twoway_strstr_entail_wit_20_1.
Axiom proof_of_twoway_strstr_entail_wit_20_2 : twoway_strstr_entail_wit_20_2.
Axiom proof_of_twoway_strstr_entail_wit_20_3 : twoway_strstr_entail_wit_20_3.
Axiom proof_of_twoway_strstr_entail_wit_20_4 : twoway_strstr_entail_wit_20_4.
Axiom proof_of_twoway_strstr_entail_wit_21_1 : twoway_strstr_entail_wit_21_1.
Axiom proof_of_twoway_strstr_entail_wit_21_2 : twoway_strstr_entail_wit_21_2.
Axiom proof_of_twoway_strstr_entail_wit_22 : twoway_strstr_entail_wit_22.
Axiom proof_of_twoway_strstr_entail_wit_23_1 : twoway_strstr_entail_wit_23_1.
Axiom proof_of_twoway_strstr_entail_wit_23_2 : twoway_strstr_entail_wit_23_2.
Axiom proof_of_twoway_strstr_entail_wit_24_1 : twoway_strstr_entail_wit_24_1.
Axiom proof_of_twoway_strstr_entail_wit_24_2 : twoway_strstr_entail_wit_24_2.
Axiom proof_of_twoway_strstr_entail_wit_25 : twoway_strstr_entail_wit_25.
Axiom proof_of_twoway_strstr_entail_wit_26 : twoway_strstr_entail_wit_26.
Axiom proof_of_twoway_strstr_entail_wit_27_1 : twoway_strstr_entail_wit_27_1.
Axiom proof_of_twoway_strstr_entail_wit_27_2 : twoway_strstr_entail_wit_27_2.
Axiom proof_of_twoway_strstr_entail_wit_27_3 : twoway_strstr_entail_wit_27_3.
Axiom proof_of_twoway_strstr_entail_wit_27_4 : twoway_strstr_entail_wit_27_4.
Axiom proof_of_twoway_strstr_entail_wit_27_5 : twoway_strstr_entail_wit_27_5.
Axiom proof_of_twoway_strstr_return_wit_1 : twoway_strstr_return_wit_1.
Axiom proof_of_twoway_strstr_return_wit_2 : twoway_strstr_return_wit_2.
Axiom proof_of_twoway_strstr_return_wit_3 : twoway_strstr_return_wit_3.
Axiom proof_of_twoway_strstr_partial_solve_wit_1 : twoway_strstr_partial_solve_wit_1.
Axiom proof_of_twoway_strstr_partial_solve_wit_2 : twoway_strstr_partial_solve_wit_2.
Axiom proof_of_twoway_strstr_partial_solve_wit_3 : twoway_strstr_partial_solve_wit_3.
Axiom proof_of_twoway_strstr_partial_solve_wit_4 : twoway_strstr_partial_solve_wit_4.
Axiom proof_of_twoway_strstr_partial_solve_wit_5 : twoway_strstr_partial_solve_wit_5.
Axiom proof_of_twoway_strstr_partial_solve_wit_6 : twoway_strstr_partial_solve_wit_6.
Axiom proof_of_twoway_strstr_partial_solve_wit_7 : twoway_strstr_partial_solve_wit_7.
Axiom proof_of_twoway_strstr_partial_solve_wit_8 : twoway_strstr_partial_solve_wit_8.
Axiom proof_of_twoway_strstr_partial_solve_wit_9 : twoway_strstr_partial_solve_wit_9.
Axiom proof_of_twoway_strstr_partial_solve_wit_10 : twoway_strstr_partial_solve_wit_10.
Axiom proof_of_twoway_strstr_partial_solve_wit_11 : twoway_strstr_partial_solve_wit_11.
Axiom proof_of_twoway_strstr_partial_solve_wit_12 : twoway_strstr_partial_solve_wit_12.
Axiom proof_of_twoway_strstr_partial_solve_wit_13 : twoway_strstr_partial_solve_wit_13.
Axiom proof_of_twoway_strstr_partial_solve_wit_14 : twoway_strstr_partial_solve_wit_14.
Axiom proof_of_twoway_strstr_partial_solve_wit_15 : twoway_strstr_partial_solve_wit_15.
Axiom proof_of_twoway_strstr_partial_solve_wit_16 : twoway_strstr_partial_solve_wit_16.
Axiom proof_of_twoway_strstr_partial_solve_wit_17 : twoway_strstr_partial_solve_wit_17.
Axiom proof_of_twoway_strstr_partial_solve_wit_18 : twoway_strstr_partial_solve_wit_18.
Axiom proof_of_twoway_strstr_partial_solve_wit_19 : twoway_strstr_partial_solve_wit_19.
Axiom proof_of_twoway_strstr_partial_solve_wit_20_pure : twoway_strstr_partial_solve_wit_20_pure.
Axiom proof_of_twoway_strstr_partial_solve_wit_20 : twoway_strstr_partial_solve_wit_20.
Axiom proof_of_twoway_strstr_partial_solve_wit_21_pure : twoway_strstr_partial_solve_wit_21_pure.
Axiom proof_of_twoway_strstr_partial_solve_wit_21 : twoway_strstr_partial_solve_wit_21.
Axiom proof_of_twoway_strstr_partial_solve_wit_22 : twoway_strstr_partial_solve_wit_22.
Axiom proof_of_twoway_strstr_partial_solve_wit_23 : twoway_strstr_partial_solve_wit_23.
Axiom proof_of_twoway_strstr_partial_solve_wit_24 : twoway_strstr_partial_solve_wit_24.
Axiom proof_of_twoway_strstr_partial_solve_wit_25 : twoway_strstr_partial_solve_wit_25.
Axiom proof_of_twoway_strstr_partial_solve_wit_26 : twoway_strstr_partial_solve_wit_26.
Axiom proof_of_twoway_strstr_partial_solve_wit_27 : twoway_strstr_partial_solve_wit_27.
Axiom proof_of_twoway_strstr_partial_solve_wit_28 : twoway_strstr_partial_solve_wit_28.
Axiom proof_of_twoway_strstr_partial_solve_wit_29 : twoway_strstr_partial_solve_wit_29.
Axiom proof_of_twoway_strstr_partial_solve_wit_30 : twoway_strstr_partial_solve_wit_30.
Axiom proof_of_twoway_strstr_partial_solve_wit_31 : twoway_strstr_partial_solve_wit_31.
Axiom proof_of_twoway_strstr_partial_solve_wit_32 : twoway_strstr_partial_solve_wit_32.
Axiom proof_of_twoway_strstr_partial_solve_wit_33 : twoway_strstr_partial_solve_wit_33.

End VC_Correct.
