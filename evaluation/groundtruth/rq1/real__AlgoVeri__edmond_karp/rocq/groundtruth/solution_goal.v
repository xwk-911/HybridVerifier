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
Require Import PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq.operational.
Require Import PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq.heap_support.
Require Import PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq.spec_lib.
Require Import PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq.helper_lib.
Local Open Scope sac.

(*----- Function algoveri_edmond_karp -----*)

Definition algoveri_edmond_karp_safety_wit_1 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (retval: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) ,
  ((( &( "flow" ) )) # Int64  |->_)
  **  (Int64Array.full retval (n_pre * n_pre ) (Zeros ((n_pre * n_pre ))) )
  **  ((( &( "cap" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_edmond_karp_safety_wit_2 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (retval: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "flow" ) )) # Int64  |-> 0)
  **  (Int64Array.full retval (n_pre * n_pre ) (Zeros ((n_pre * n_pre ))) )
  **  ((( &( "cap" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_edmond_karp_safety_wit_3 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_2: (@list Z)) (flow: Z) (i: Z) (cap: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (flow = 0)) (PreH13 : (0 <= i)) (PreH14 : (i < m_pre)) (PreH15 : (0 <= (Znth (i) (us) (0)))) (PreH16 : ((Znth (i) (us) (0)) < n_pre)) (PreH17 : (0 <= (Znth (i) (vs) (0)))) (PreH18 : ((Znth (i) (vs) (0)) < n_pre)) (PreH19 : (0 <= (Znth (i) (cs) (0)))) (PreH20 : ((Znth (i) (cs) (0)) <= 100000)) (PreH21 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH22 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH23 : (BuildState n_pre us vs cs i ek_matrix_2 )) ,
  (Int64Array.full cap (n_pre * n_pre ) (replace_Znth ((((Znth i us 0) * n_pre ) + (Znth i vs 0) )) (((Znth (((Znth i us 0) * n_pre ) + (Znth i vs 0) ) ek_matrix_2 0) + (Znth i cs 0) )) (ek_matrix_2)) )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition algoveri_edmond_karp_safety_wit_4 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_2: (@list Z)) (flow: Z) (i: Z) (cap: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (flow = 0)) (PreH13 : (0 <= i)) (PreH14 : (i < m_pre)) (PreH15 : (0 <= (Znth (i) (us) (0)))) (PreH16 : ((Znth (i) (us) (0)) < n_pre)) (PreH17 : (0 <= (Znth (i) (vs) (0)))) (PreH18 : ((Znth (i) (vs) (0)) < n_pre)) (PreH19 : (0 <= (Znth (i) (cs) (0)))) (PreH20 : ((Znth (i) (cs) (0)) <= 100000)) (PreH21 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH22 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH23 : (BuildState n_pre us vs cs i ek_matrix_2 )) ,
  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_matrix_2 )
|--
  “ ((((Znth i us 0) * n_pre ) + (Znth i vs 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i us 0) * n_pre ) + (Znth i vs 0) )) ”
.

Definition algoveri_edmond_karp_safety_wit_5 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_2: (@list Z)) (flow: Z) (i: Z) (cap: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (flow = 0)) (PreH13 : (0 <= i)) (PreH14 : (i < m_pre)) (PreH15 : (0 <= (Znth (i) (us) (0)))) (PreH16 : ((Znth (i) (us) (0)) < n_pre)) (PreH17 : (0 <= (Znth (i) (vs) (0)))) (PreH18 : ((Znth (i) (vs) (0)) < n_pre)) (PreH19 : (0 <= (Znth (i) (cs) (0)))) (PreH20 : ((Znth (i) (cs) (0)) <= 100000)) (PreH21 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH22 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH23 : (BuildState n_pre us vs cs i ek_matrix_2 )) ,
  (IntArray.full u_pre m_pre us )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_matrix_2 )
|--
  “ (((Znth i us 0) * n_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i us 0) * n_pre )) ”
.

Definition algoveri_edmond_karp_safety_wit_6 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_2: (@list Z)) (flow: Z) (i: Z) (cap: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (flow = 0)) (PreH13 : (0 <= i)) (PreH14 : (i < m_pre)) (PreH15 : (0 <= (Znth (i) (us) (0)))) (PreH16 : ((Znth (i) (us) (0)) < n_pre)) (PreH17 : (0 <= (Znth (i) (vs) (0)))) (PreH18 : ((Znth (i) (vs) (0)) < n_pre)) (PreH19 : (0 <= (Znth (i) (cs) (0)))) (PreH20 : ((Znth (i) (cs) (0)) <= 100000)) (PreH21 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH22 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH23 : (BuildState n_pre us vs cs i ek_matrix_2 )) ,
  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_matrix_2 )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
|--
  “ (((Znth (((Znth i us 0) * n_pre ) + (Znth i vs 0) ) ek_matrix_2 0) + (Znth i cs 0) ) <= INT64_MAX) ” 
  &&  “ ((INT64_MIN) <= ((Znth (((Znth i us 0) * n_pre ) + (Znth i vs 0) ) ek_matrix_2 0) + (Znth i cs 0) )) ”
) \/
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_2: (@list Z)) (flow: Z) (i: Z) (cap: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (flow = 0)) (PreH13 : (0 <= i)) (PreH14 : (i < m_pre)) (PreH15 : (0 <= (Znth (i) (us) (0)))) (PreH16 : ((Znth (i) (us) (0)) < n_pre)) (PreH17 : (0 <= (Znth (i) (vs) (0)))) (PreH18 : ((Znth (i) (vs) (0)) < n_pre)) (PreH19 : (0 <= (Znth (i) (cs) (0)))) (PreH20 : ((Znth (i) (cs) (0)) <= 100000)) (PreH21 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH22 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH23 : (BuildState n_pre us vs cs i ek_matrix_2 )) ,
  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_matrix_2 )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
|--
  “ (((Znth (((Znth i us 0) * n_pre ) + (Znth i vs 0) ) ek_matrix_2 0) + (Znth i cs 0) ) <= INT64_MAX) ” 
  &&  “ ((INT64_MIN) <= ((Znth (((Znth i us 0) * n_pre ) + (Znth i vs 0) ) ek_matrix_2 0) + (Znth i cs 0) )) ”
).

Definition algoveri_edmond_karp_safety_wit_6_split_goal_1 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_2: (@list Z)) (flow: Z) (i: Z) (cap: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (flow = 0)) (PreH13 : (0 <= i)) (PreH14 : (i < m_pre)) (PreH15 : (0 <= (Znth (i) (us) (0)))) (PreH16 : ((Znth (i) (us) (0)) < n_pre)) (PreH17 : (0 <= (Znth (i) (vs) (0)))) (PreH18 : ((Znth (i) (vs) (0)) < n_pre)) (PreH19 : (0 <= (Znth (i) (cs) (0)))) (PreH20 : ((Znth (i) (cs) (0)) <= 100000)) (PreH21 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH22 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH23 : (BuildState n_pre us vs cs i ek_matrix_2 )) ,
  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_matrix_2 )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
|--
  “ (((Znth (((Znth i us 0) * n_pre ) + (Znth i vs 0) ) ek_matrix_2 0) + (Znth i cs 0) ) <= INT64_MAX) ”
.

Definition algoveri_edmond_karp_safety_wit_6_split_goal_2 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_2: (@list Z)) (flow: Z) (i: Z) (cap: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (flow = 0)) (PreH13 : (0 <= i)) (PreH14 : (i < m_pre)) (PreH15 : (0 <= (Znth (i) (us) (0)))) (PreH16 : ((Znth (i) (us) (0)) < n_pre)) (PreH17 : (0 <= (Znth (i) (vs) (0)))) (PreH18 : ((Znth (i) (vs) (0)) < n_pre)) (PreH19 : (0 <= (Znth (i) (cs) (0)))) (PreH20 : ((Znth (i) (cs) (0)) <= 100000)) (PreH21 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH22 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH23 : (BuildState n_pre us vs cs i ek_matrix_2 )) ,
  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_matrix_2 )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
|--
  “ ((INT64_MIN) <= ((Znth (((Znth i us 0) * n_pre ) + (Znth i vs 0) ) ek_matrix_2 0) + (Znth i cs 0) )) ”
.

Definition algoveri_edmond_karp_safety_wit_7 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow: Z) (cap: Z) (ek_base_4: (@list Z)) (flow_2: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow_2)) (PreH13 : (flow_2 <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH15 : (1 <= n_pre)) (PreH16 : (n_pre <= 1000)) (PreH17 : (0 <= s_pre)) (PreH18 : (s_pre < n_pre)) (PreH19 : (0 <= t_pre)) (PreH20 : (t_pre < n_pre)) (PreH21 : (s_pre <> t_pre)) (PreH22 : (0 <= m_pre)) (PreH23 : (m_pre <= INT_MAX)) (PreH24 : (m_pre = (Zlength (us)))) (PreH25 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH26 : (0 <= flow)) (PreH27 : (flow <= (100000 * n_pre ))) (PreH28 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow_2)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_edmond_karp_safety_wit_8 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow: Z) (cap: Z) (flow_2: Z) (ek_base_4: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow_2)) (PreH13 : (flow_2 <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH15 : (1 <= n_pre)) (PreH16 : (n_pre <= 1000)) (PreH17 : (0 <= s_pre)) (PreH18 : (s_pre < n_pre)) (PreH19 : (0 <= t_pre)) (PreH20 : (t_pre < n_pre)) (PreH21 : (s_pre <> t_pre)) (PreH22 : (0 <= m_pre)) (PreH23 : (m_pre <= INT_MAX)) (PreH24 : (m_pre = (Zlength (us)))) (PreH25 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH26 : (0 <= flow)) (PreH27 : (flow <= (100000 * n_pre ))) (PreH28 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((( &( "q" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval n_pre )
  **  ((( &( "par" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow_2)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_edmond_karp_safety_wit_9 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow: Z) (flow_2: Z) (ek_base_4: (@list Z)) (q: Z) (par: Z) (cap: Z) (i: Z) (flow_3: Z) (PreH1 : (i < n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow_3)) (PreH14 : (flow_3 <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_3 )) (PreH16 : (0 <= i)) (PreH17 : (i <= n_pre)) (PreH18 : (1 <= n_pre)) (PreH19 : (n_pre <= 1000)) (PreH20 : (0 <= s_pre)) (PreH21 : (s_pre < n_pre)) (PreH22 : (0 <= t_pre)) (PreH23 : (t_pre < n_pre)) (PreH24 : (s_pre <> t_pre)) (PreH25 : (0 <= m_pre)) (PreH26 : (m_pre <= INT_MAX)) (PreH27 : (m_pre = (Zlength (us)))) (PreH28 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH29 : (0 <= flow_2)) (PreH30 : (flow_2 <= (100000 * n_pre ))) (PreH31 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH32 : (1 <= n_pre)) (PreH33 : (n_pre <= 1000)) (PreH34 : (0 <= s_pre)) (PreH35 : (s_pre < n_pre)) (PreH36 : (0 <= t_pre)) (PreH37 : (t_pre < n_pre)) (PreH38 : (s_pre <> t_pre)) (PreH39 : (0 <= m_pre)) (PreH40 : (m_pre <= INT_MAX)) (PreH41 : (m_pre = (Zlength (us)))) (PreH42 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH43 : (0 <= flow)) (PreH44 : (flow <= (100000 * n_pre ))) (PreH45 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow )) ,
  (IntArray.full par (i + 1 ) (app ((Unseen (i))) ((cons ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg par (i + 1 ) n_pre )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow_3)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.undef_full q n_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition algoveri_edmond_karp_safety_wit_10 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow: Z) (flow_2: Z) (ek_base_4: (@list Z)) (q: Z) (par: Z) (cap: Z) (i: Z) (flow_3: Z) (PreH1 : (i < n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow_3)) (PreH14 : (flow_3 <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_3 )) (PreH16 : (0 <= i)) (PreH17 : (i <= n_pre)) (PreH18 : (1 <= n_pre)) (PreH19 : (n_pre <= 1000)) (PreH20 : (0 <= s_pre)) (PreH21 : (s_pre < n_pre)) (PreH22 : (0 <= t_pre)) (PreH23 : (t_pre < n_pre)) (PreH24 : (s_pre <> t_pre)) (PreH25 : (0 <= m_pre)) (PreH26 : (m_pre <= INT_MAX)) (PreH27 : (m_pre = (Zlength (us)))) (PreH28 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH29 : (0 <= flow_2)) (PreH30 : (flow_2 <= (100000 * n_pre ))) (PreH31 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH32 : (1 <= n_pre)) (PreH33 : (n_pre <= 1000)) (PreH34 : (0 <= s_pre)) (PreH35 : (s_pre < n_pre)) (PreH36 : (0 <= t_pre)) (PreH37 : (t_pre < n_pre)) (PreH38 : (s_pre <> t_pre)) (PreH39 : (0 <= m_pre)) (PreH40 : (m_pre <= INT_MAX)) (PreH41 : (m_pre = (Zlength (us)))) (PreH42 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH43 : (0 <= flow)) (PreH44 : (flow <= (100000 * n_pre ))) (PreH45 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow_3)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  (IntArray.full par i (Unseen (i)) )
  **  (IntArray.undef_seg par i n_pre )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.undef_full q n_pre )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition algoveri_edmond_karp_safety_wit_11 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow: Z) (flow_2: Z) (ek_base_4: (@list Z)) (q: Z) (par: Z) (cap: Z) (i: Z) (flow_3: Z) (PreH1 : (i < n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow_3)) (PreH14 : (flow_3 <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_3 )) (PreH16 : (0 <= i)) (PreH17 : (i <= n_pre)) (PreH18 : (1 <= n_pre)) (PreH19 : (n_pre <= 1000)) (PreH20 : (0 <= s_pre)) (PreH21 : (s_pre < n_pre)) (PreH22 : (0 <= t_pre)) (PreH23 : (t_pre < n_pre)) (PreH24 : (s_pre <> t_pre)) (PreH25 : (0 <= m_pre)) (PreH26 : (m_pre <= INT_MAX)) (PreH27 : (m_pre = (Zlength (us)))) (PreH28 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH29 : (0 <= flow_2)) (PreH30 : (flow_2 <= (100000 * n_pre ))) (PreH31 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH32 : (1 <= n_pre)) (PreH33 : (n_pre <= 1000)) (PreH34 : (0 <= s_pre)) (PreH35 : (s_pre < n_pre)) (PreH36 : (0 <= t_pre)) (PreH37 : (t_pre < n_pre)) (PreH38 : (s_pre <> t_pre)) (PreH39 : (0 <= m_pre)) (PreH40 : (m_pre <= INT_MAX)) (PreH41 : (m_pre = (Zlength (us)))) (PreH42 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH43 : (0 <= flow)) (PreH44 : (flow <= (100000 * n_pre ))) (PreH45 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow_3)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  (IntArray.full par i (Unseen (i)) )
  **  (IntArray.undef_seg par i n_pre )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.undef_full q n_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_edmond_karp_safety_wit_12 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow: Z) (flow_2: Z) (ek_base_4: (@list Z)) (q: Z) (par: Z) (cap: Z) (i: Z) (flow_3: Z) (PreH1 : (i >= n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow_3)) (PreH14 : (flow_3 <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_3 )) (PreH16 : (0 <= i)) (PreH17 : (i <= n_pre)) (PreH18 : (1 <= n_pre)) (PreH19 : (n_pre <= 1000)) (PreH20 : (0 <= s_pre)) (PreH21 : (s_pre < n_pre)) (PreH22 : (0 <= t_pre)) (PreH23 : (t_pre < n_pre)) (PreH24 : (s_pre <> t_pre)) (PreH25 : (0 <= m_pre)) (PreH26 : (m_pre <= INT_MAX)) (PreH27 : (m_pre = (Zlength (us)))) (PreH28 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH29 : (0 <= flow_2)) (PreH30 : (flow_2 <= (100000 * n_pre ))) (PreH31 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH32 : (1 <= n_pre)) (PreH33 : (n_pre <= 1000)) (PreH34 : (0 <= s_pre)) (PreH35 : (s_pre < n_pre)) (PreH36 : (0 <= t_pre)) (PreH37 : (t_pre < n_pre)) (PreH38 : (s_pre <> t_pre)) (PreH39 : (0 <= m_pre)) (PreH40 : (m_pre <= INT_MAX)) (PreH41 : (m_pre = (Zlength (us)))) (PreH42 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH43 : (0 <= flow)) (PreH44 : (flow <= (100000 * n_pre ))) (PreH45 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow )) ,
  ((( &( "qt" ) )) # Int  |->_)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow_3)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  (IntArray.full par i (Unseen (i)) )
  **  (IntArray.undef_seg par i n_pre )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.undef_full q n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_edmond_karp_safety_wit_13 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow: Z) (flow_2: Z) (ek_base_4: (@list Z)) (q: Z) (par: Z) (cap: Z) (i: Z) (flow_3: Z) (PreH1 : (i >= n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow_3)) (PreH14 : (flow_3 <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_3 )) (PreH16 : (0 <= i)) (PreH17 : (i <= n_pre)) (PreH18 : (1 <= n_pre)) (PreH19 : (n_pre <= 1000)) (PreH20 : (0 <= s_pre)) (PreH21 : (s_pre < n_pre)) (PreH22 : (0 <= t_pre)) (PreH23 : (t_pre < n_pre)) (PreH24 : (s_pre <> t_pre)) (PreH25 : (0 <= m_pre)) (PreH26 : (m_pre <= INT_MAX)) (PreH27 : (m_pre = (Zlength (us)))) (PreH28 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH29 : (0 <= flow_2)) (PreH30 : (flow_2 <= (100000 * n_pre ))) (PreH31 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH32 : (1 <= n_pre)) (PreH33 : (n_pre <= 1000)) (PreH34 : (0 <= s_pre)) (PreH35 : (s_pre < n_pre)) (PreH36 : (0 <= t_pre)) (PreH37 : (t_pre < n_pre)) (PreH38 : (s_pre <> t_pre)) (PreH39 : (0 <= m_pre)) (PreH40 : (m_pre <= INT_MAX)) (PreH41 : (m_pre = (Zlength (us)))) (PreH42 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH43 : (0 <= flow)) (PreH44 : (flow <= (100000 * n_pre ))) (PreH45 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow )) ,
  ((( &( "h" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow_3)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  (IntArray.full par i (Unseen (i)) )
  **  (IntArray.undef_seg par i n_pre )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.undef_full q n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_edmond_karp_safety_wit_14 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow: Z) (h: Z) (qt: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (h = 0)) (PreH16 : (qt = 0)) ,
  (IntArray.full q (0 + 1 ) (app ((@nil Z)) ((cons (s_pre) ((@nil Z))))) )
  **  (IntArray.undef_seg q (0 + 1 ) n_pre )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  (IntArray.full par n_pre (Unseen (n_pre)) )
  **  ((( &( "q" ) )) # Ptr  |-> q)
|--
  “ ((qt + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (qt + 1 )) ”
.

Definition algoveri_edmond_karp_safety_wit_15 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow: Z) (h: Z) (qt: Z) (q: Z) (par: Z) (cap: Z) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (h_2: Z) (qt_2: Z) (flow_2: Z) (PreH1 : (h_2 < qt_2)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow_2)) (PreH14 : (flow_2 <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH16 : (0 <= qt_2)) (PreH17 : (qt_2 <= n_pre)) (PreH18 : (0 <= h_2)) (PreH19 : (h_2 <= qt_2)) (PreH20 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h_2 )) (PreH21 : (1 <= n_pre)) (PreH22 : (n_pre <= 1000)) (PreH23 : (0 <= s_pre)) (PreH24 : (s_pre < n_pre)) (PreH25 : (0 <= t_pre)) (PreH26 : (t_pre < n_pre)) (PreH27 : (s_pre <> t_pre)) (PreH28 : (0 <= m_pre)) (PreH29 : (m_pre <= INT_MAX)) (PreH30 : (m_pre = (Zlength (us)))) (PreH31 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH32 : (0 <= flow)) (PreH33 : (flow <= (100000 * n_pre ))) (PreH34 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH35 : (h = 0)) (PreH36 : (qt = 0)) ,
  (IntArray.full par n_pre ek_parents_5 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow_2)
  **  ((( &( "qt" ) )) # Int  |-> qt_2)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt_2 ek_queue_6 )
  **  (IntArray.undef_seg q qt_2 n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_edmond_karp_safety_wit_16 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (h < qt)) (PreH20 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH21 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH22 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  (IntArray.full q qt ek_queue_6 )
  **  ((( &( "x" ) )) # Int  |-> (Znth h ek_queue_6 0))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  (IntArray.full par n_pre ek_parents_5 )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ ((h + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition algoveri_edmond_karp_safety_wit_17 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (h < qt)) (PreH20 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH21 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH22 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  ((( &( "y" ) )) # Int  |->_)
  **  (IntArray.full q qt ek_queue_6 )
  **  ((( &( "x" ) )) # Int  |-> (Znth h ek_queue_6 0))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> (h + 1 ))
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  (IntArray.full par n_pre ek_parents_5 )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_edmond_karp_safety_wit_18 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (q: Z) (par: Z) (cap: Z) (ek_parents_7: (@list Z)) (ek_queue_8: (@list Z)) (y: Z) (x: Z) (h_2: Z) (qt_2: Z) (flow_2: Z) (PreH1 : (y < n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow_2)) (PreH14 : (flow_2 <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH16 : (0 <= qt_2)) (PreH17 : (qt_2 <= n_pre)) (PreH18 : (0 <= h_2)) (PreH19 : (h_2 <= qt_2)) (PreH20 : (1 <= h_2)) (PreH21 : (0 <= x)) (PreH22 : (x < n_pre)) (PreH23 : (0 <= (x * n_pre ))) (PreH24 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH25 : (0 <= y)) (PreH26 : (y <= n_pre)) (PreH27 : (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h_2 x y )) (PreH28 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) (PreH29 : (1 <= n_pre)) (PreH30 : (n_pre <= 1000)) (PreH31 : (0 <= s_pre)) (PreH32 : (s_pre < n_pre)) (PreH33 : (0 <= t_pre)) (PreH34 : (t_pre < n_pre)) (PreH35 : (s_pre <> t_pre)) (PreH36 : (0 <= m_pre)) (PreH37 : (m_pre <= INT_MAX)) (PreH38 : (m_pre = (Zlength (us)))) (PreH39 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH40 : (0 <= flow)) (PreH41 : (flow <= (100000 * n_pre ))) (PreH42 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH43 : (0 <= qt)) (PreH44 : (qt <= n_pre)) (PreH45 : (0 <= h)) (PreH46 : (h <= qt)) (PreH47 : (h < qt)) (PreH48 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH49 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH50 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  (IntArray.full par n_pre ek_parents_7 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow_2)
  **  ((( &( "qt" ) )) # Int  |-> qt_2)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt_2 ek_queue_8 )
  **  (IntArray.undef_seg q qt_2 n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_edmond_karp_safety_wit_19 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (q: Z) (par: Z) (cap: Z) (ek_parents_7: (@list Z)) (ek_queue_8: (@list Z)) (y: Z) (x: Z) (h_2: Z) (qt_2: Z) (flow_2: Z) (PreH1 : ((Znth y ek_parents_7 0) < 0)) (PreH2 : (y < n_pre)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 1000)) (PreH5 : (0 <= s_pre)) (PreH6 : (s_pre < n_pre)) (PreH7 : (0 <= t_pre)) (PreH8 : (t_pre < n_pre)) (PreH9 : (s_pre <> t_pre)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH14 : (0 <= flow_2)) (PreH15 : (flow_2 <= (100000 * n_pre ))) (PreH16 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH17 : (0 <= qt_2)) (PreH18 : (qt_2 <= n_pre)) (PreH19 : (0 <= h_2)) (PreH20 : (h_2 <= qt_2)) (PreH21 : (1 <= h_2)) (PreH22 : (0 <= x)) (PreH23 : (x < n_pre)) (PreH24 : (0 <= (x * n_pre ))) (PreH25 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH26 : (0 <= y)) (PreH27 : (y <= n_pre)) (PreH28 : (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h_2 x y )) (PreH29 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) (PreH30 : (1 <= n_pre)) (PreH31 : (n_pre <= 1000)) (PreH32 : (0 <= s_pre)) (PreH33 : (s_pre < n_pre)) (PreH34 : (0 <= t_pre)) (PreH35 : (t_pre < n_pre)) (PreH36 : (s_pre <> t_pre)) (PreH37 : (0 <= m_pre)) (PreH38 : (m_pre <= INT_MAX)) (PreH39 : (m_pre = (Zlength (us)))) (PreH40 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH41 : (0 <= flow)) (PreH42 : (flow <= (100000 * n_pre ))) (PreH43 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH44 : (0 <= qt)) (PreH45 : (qt <= n_pre)) (PreH46 : (0 <= h)) (PreH47 : (h <= qt)) (PreH48 : (h < qt)) (PreH49 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH50 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH51 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  (IntArray.full par n_pre ek_parents_7 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow_2)
  **  ((( &( "qt" ) )) # Int  |-> qt_2)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt_2 ek_queue_8 )
  **  (IntArray.undef_seg q qt_2 n_pre )
|--
  “ (((x * n_pre ) + y ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((x * n_pre ) + y )) ”
.

Definition algoveri_edmond_karp_safety_wit_20 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (q: Z) (par: Z) (cap: Z) (ek_parents_7: (@list Z)) (ek_queue_8: (@list Z)) (y: Z) (x: Z) (h_2: Z) (qt_2: Z) (flow_2: Z) (PreH1 : ((Znth y ek_parents_7 0) < 0)) (PreH2 : (y < n_pre)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 1000)) (PreH5 : (0 <= s_pre)) (PreH6 : (s_pre < n_pre)) (PreH7 : (0 <= t_pre)) (PreH8 : (t_pre < n_pre)) (PreH9 : (s_pre <> t_pre)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH14 : (0 <= flow_2)) (PreH15 : (flow_2 <= (100000 * n_pre ))) (PreH16 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH17 : (0 <= qt_2)) (PreH18 : (qt_2 <= n_pre)) (PreH19 : (0 <= h_2)) (PreH20 : (h_2 <= qt_2)) (PreH21 : (1 <= h_2)) (PreH22 : (0 <= x)) (PreH23 : (x < n_pre)) (PreH24 : (0 <= (x * n_pre ))) (PreH25 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH26 : (0 <= y)) (PreH27 : (y <= n_pre)) (PreH28 : (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h_2 x y )) (PreH29 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) (PreH30 : (1 <= n_pre)) (PreH31 : (n_pre <= 1000)) (PreH32 : (0 <= s_pre)) (PreH33 : (s_pre < n_pre)) (PreH34 : (0 <= t_pre)) (PreH35 : (t_pre < n_pre)) (PreH36 : (s_pre <> t_pre)) (PreH37 : (0 <= m_pre)) (PreH38 : (m_pre <= INT_MAX)) (PreH39 : (m_pre = (Zlength (us)))) (PreH40 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH41 : (0 <= flow)) (PreH42 : (flow <= (100000 * n_pre ))) (PreH43 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH44 : (0 <= qt)) (PreH45 : (qt <= n_pre)) (PreH46 : (0 <= h)) (PreH47 : (h <= qt)) (PreH48 : (h < qt)) (PreH49 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH50 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH51 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  (IntArray.full par n_pre ek_parents_7 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow_2)
  **  ((( &( "qt" ) )) # Int  |-> qt_2)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt_2 ek_queue_8 )
  **  (IntArray.undef_seg q qt_2 n_pre )
|--
  “ ((x * n_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x * n_pre )) ”
.

Definition algoveri_edmond_karp_safety_wit_21 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (q: Z) (par: Z) (cap: Z) (ek_parents_7: (@list Z)) (ek_queue_8: (@list Z)) (y: Z) (x: Z) (h_2: Z) (qt_2: Z) (flow_2: Z) (PreH1 : ((Znth y ek_parents_7 0) < 0)) (PreH2 : (y < n_pre)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 1000)) (PreH5 : (0 <= s_pre)) (PreH6 : (s_pre < n_pre)) (PreH7 : (0 <= t_pre)) (PreH8 : (t_pre < n_pre)) (PreH9 : (s_pre <> t_pre)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH14 : (0 <= flow_2)) (PreH15 : (flow_2 <= (100000 * n_pre ))) (PreH16 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH17 : (0 <= qt_2)) (PreH18 : (qt_2 <= n_pre)) (PreH19 : (0 <= h_2)) (PreH20 : (h_2 <= qt_2)) (PreH21 : (1 <= h_2)) (PreH22 : (0 <= x)) (PreH23 : (x < n_pre)) (PreH24 : (0 <= (x * n_pre ))) (PreH25 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH26 : (0 <= y)) (PreH27 : (y <= n_pre)) (PreH28 : (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h_2 x y )) (PreH29 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) (PreH30 : (1 <= n_pre)) (PreH31 : (n_pre <= 1000)) (PreH32 : (0 <= s_pre)) (PreH33 : (s_pre < n_pre)) (PreH34 : (0 <= t_pre)) (PreH35 : (t_pre < n_pre)) (PreH36 : (s_pre <> t_pre)) (PreH37 : (0 <= m_pre)) (PreH38 : (m_pre <= INT_MAX)) (PreH39 : (m_pre = (Zlength (us)))) (PreH40 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH41 : (0 <= flow)) (PreH42 : (flow <= (100000 * n_pre ))) (PreH43 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH44 : (0 <= qt)) (PreH45 : (qt <= n_pre)) (PreH46 : (0 <= h)) (PreH47 : (h <= qt)) (PreH48 : (h < qt)) (PreH49 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH50 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH51 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_7 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow_2)
  **  ((( &( "qt" ) )) # Int  |-> qt_2)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt_2 ek_queue_8 )
  **  (IntArray.undef_seg q qt_2 n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_edmond_karp_safety_wit_22 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (x: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (ek_parents_9: (@list Z)) (ek_queue_10: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (qt < n_pre)) (PreH20 : (1 <= h)) (PreH21 : (0 <= x)) (PreH22 : (x < n_pre)) (PreH23 : (0 <= (x * n_pre ))) (PreH24 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (PushReady n_pre s_pre ek_base_4 ek_parents_9 ek_queue_10 h x y )) (PreH28 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) ,
  (IntArray.full q (qt + 1 ) (app (ek_queue_10) ((cons (y) ((@nil Z))))) )
  **  (IntArray.undef_seg q (qt + 1 ) n_pre )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  (IntArray.full par n_pre ek_parents_9 )
  **  ((( &( "q" ) )) # Ptr  |-> q)
|--
  “ ((qt + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (qt + 1 )) ”
.

Definition algoveri_edmond_karp_safety_wit_23 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (x: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (ek_parents_9: (@list Z)) (ek_queue_10: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (qt < n_pre)) (PreH20 : (1 <= h)) (PreH21 : (0 <= x)) (PreH22 : (x < n_pre)) (PreH23 : (0 <= (x * n_pre ))) (PreH24 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (PushReady n_pre s_pre ek_base_4 ek_parents_9 ek_queue_10 h x y )) (PreH28 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) ,
  (IntArray.full q (qt + 1 ) (app (ek_queue_10) ((cons (y) ((@nil Z))))) )
  **  (IntArray.undef_seg q (qt + 1 ) n_pre )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> (qt + 1 ))
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  (IntArray.full par n_pre ek_parents_9 )
  **  ((( &( "q" ) )) # Ptr  |-> q)
|--
  “ ((y + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition algoveri_edmond_karp_safety_wit_24 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (q: Z) (par: Z) (cap: Z) (ek_parents_7: (@list Z)) (ek_queue_8: (@list Z)) (y: Z) (x: Z) (h_2: Z) (qt_2: Z) (flow_2: Z) (PreH1 : ((Znth y ek_parents_7 0) >= 0)) (PreH2 : (y < n_pre)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 1000)) (PreH5 : (0 <= s_pre)) (PreH6 : (s_pre < n_pre)) (PreH7 : (0 <= t_pre)) (PreH8 : (t_pre < n_pre)) (PreH9 : (s_pre <> t_pre)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH14 : (0 <= flow_2)) (PreH15 : (flow_2 <= (100000 * n_pre ))) (PreH16 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH17 : (0 <= qt_2)) (PreH18 : (qt_2 <= n_pre)) (PreH19 : (0 <= h_2)) (PreH20 : (h_2 <= qt_2)) (PreH21 : (1 <= h_2)) (PreH22 : (0 <= x)) (PreH23 : (x < n_pre)) (PreH24 : (0 <= (x * n_pre ))) (PreH25 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH26 : (0 <= y)) (PreH27 : (y <= n_pre)) (PreH28 : (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h_2 x y )) (PreH29 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) (PreH30 : (1 <= n_pre)) (PreH31 : (n_pre <= 1000)) (PreH32 : (0 <= s_pre)) (PreH33 : (s_pre < n_pre)) (PreH34 : (0 <= t_pre)) (PreH35 : (t_pre < n_pre)) (PreH36 : (s_pre <> t_pre)) (PreH37 : (0 <= m_pre)) (PreH38 : (m_pre <= INT_MAX)) (PreH39 : (m_pre = (Zlength (us)))) (PreH40 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH41 : (0 <= flow)) (PreH42 : (flow <= (100000 * n_pre ))) (PreH43 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH44 : (0 <= qt)) (PreH45 : (qt <= n_pre)) (PreH46 : (0 <= h)) (PreH47 : (h <= qt)) (PreH48 : (h < qt)) (PreH49 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH50 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH51 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  (IntArray.full par n_pre ek_parents_7 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow_2)
  **  ((( &( "qt" ) )) # Int  |-> qt_2)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt_2 ek_queue_8 )
  **  (IntArray.undef_seg q qt_2 n_pre )
|--
  “ ((y + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition algoveri_edmond_karp_safety_wit_25 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (q: Z) (par: Z) (cap: Z) (ek_parents_7: (@list Z)) (ek_queue_8: (@list Z)) (y: Z) (x: Z) (h_2: Z) (qt_2: Z) (flow_2: Z) (PreH1 : ((Znth ((x * n_pre ) + y ) ek_base_4 0) <= 0)) (PreH2 : ((Znth y ek_parents_7 0) < 0)) (PreH3 : (y < n_pre)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 1000)) (PreH6 : (0 <= s_pre)) (PreH7 : (s_pre < n_pre)) (PreH8 : (0 <= t_pre)) (PreH9 : (t_pre < n_pre)) (PreH10 : (s_pre <> t_pre)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH15 : (0 <= flow_2)) (PreH16 : (flow_2 <= (100000 * n_pre ))) (PreH17 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH18 : (0 <= qt_2)) (PreH19 : (qt_2 <= n_pre)) (PreH20 : (0 <= h_2)) (PreH21 : (h_2 <= qt_2)) (PreH22 : (1 <= h_2)) (PreH23 : (0 <= x)) (PreH24 : (x < n_pre)) (PreH25 : (0 <= (x * n_pre ))) (PreH26 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH27 : (0 <= y)) (PreH28 : (y <= n_pre)) (PreH29 : (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h_2 x y )) (PreH30 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) (PreH31 : (1 <= n_pre)) (PreH32 : (n_pre <= 1000)) (PreH33 : (0 <= s_pre)) (PreH34 : (s_pre < n_pre)) (PreH35 : (0 <= t_pre)) (PreH36 : (t_pre < n_pre)) (PreH37 : (s_pre <> t_pre)) (PreH38 : (0 <= m_pre)) (PreH39 : (m_pre <= INT_MAX)) (PreH40 : (m_pre = (Zlength (us)))) (PreH41 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH42 : (0 <= flow)) (PreH43 : (flow <= (100000 * n_pre ))) (PreH44 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH45 : (0 <= qt)) (PreH46 : (qt <= n_pre)) (PreH47 : (0 <= h)) (PreH48 : (h <= qt)) (PreH49 : (h < qt)) (PreH50 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH51 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH52 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_7 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow_2)
  **  ((( &( "qt" ) )) # Int  |-> qt_2)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt_2 ek_queue_8 )
  **  (IntArray.undef_seg q qt_2 n_pre )
|--
  “ ((y + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition algoveri_edmond_karp_safety_wit_26 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow: Z) (qt: Z) (h: Z) (cap: Z) (par: Z) (q: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h )) (PreH20 : (h = qt)) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_edmond_karp_safety_wit_27 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow: Z) (qt: Z) (h: Z) (cap: Z) (par: Z) (q: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h )) (PreH20 : (0 <= (Znth (t_pre) (ek_parents_11) ((-1))))) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_edmond_karp_safety_wit_28 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow: Z) (qt: Z) (h: Z) (cap: Z) (par: Z) (q: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (PreH1 : ((Znth t_pre ek_parents_11 0) < 0)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h )) (PreH21 : (0 <= (Znth (t_pre) (ek_parents_11) ((-1))))) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ False ”
.

Definition algoveri_edmond_karp_safety_wit_29 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow: Z) (qt: Z) (h: Z) (cap: Z) (par: Z) (q: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (PreH1 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h )) (PreH21 : (h = qt)) ,
  ((( &( "aug" ) )) # Int64  |->_)
  **  (IntArray.full par n_pre ek_parents_11 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (INT64_MAX <= INT64_MAX) ” 
  &&  “ ((INT64_MIN) <= INT64_MAX) ”
.

Definition algoveri_edmond_karp_safety_wit_30 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow: Z) (qt: Z) (h: Z) (cap: Z) (par: Z) (q: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (PreH1 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h )) (PreH21 : (0 <= (Znth (t_pre) (ek_parents_11) ((-1))))) ,
  ((( &( "aug" ) )) # Int64  |->_)
  **  (IntArray.full par n_pre ek_parents_11 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (INT64_MAX <= INT64_MAX) ” 
  &&  “ ((INT64_MIN) <= INT64_MAX) ”
.

Definition algoveri_edmond_karp_safety_wit_31 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : ((-1) <= aug)) (PreH20 : (aug <= INT64_MAX)) (PreH21 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH22 : (0 <= y)) (PreH23 : (y < n_pre)) (PreH24 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH26 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH27 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH28 : (y <> s_pre)) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "aug" ) )) # Int64  |-> aug)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ ((((Znth y ek_parents_11 0) * n_pre ) + y ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth y ek_parents_11 0) * n_pre ) + y )) ”
.

Definition algoveri_edmond_karp_safety_wit_32 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : ((-1) <= aug)) (PreH20 : (aug <= INT64_MAX)) (PreH21 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH22 : (0 <= y)) (PreH23 : (y < n_pre)) (PreH24 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH26 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH27 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH28 : (y <> s_pre)) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "aug" ) )) # Int64  |-> aug)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (((Znth y ek_parents_11 0) * n_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth y ek_parents_11 0) * n_pre )) ”
.

Definition algoveri_edmond_karp_safety_wit_33 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : ((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_base_4 0) < aug)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : ((-1) <= aug)) (PreH21 : (aug <= INT64_MAX)) (PreH22 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH23 : (0 <= y)) (PreH24 : (y < n_pre)) (PreH25 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH26 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH27 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH28 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : (y <> s_pre)) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "aug" ) )) # Int64  |-> aug)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ ((((Znth y ek_parents_11 0) * n_pre ) + y ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth y ek_parents_11 0) * n_pre ) + y )) ”
.

Definition algoveri_edmond_karp_safety_wit_34 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : ((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_base_4 0) < aug)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : ((-1) <= aug)) (PreH21 : (aug <= INT64_MAX)) (PreH22 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH23 : (0 <= y)) (PreH24 : (y < n_pre)) (PreH25 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH26 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH27 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH28 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : (y <> s_pre)) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "aug" ) )) # Int64  |-> aug)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (((Znth y ek_parents_11 0) * n_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth y ek_parents_11 0) * n_pre )) ”
.

Definition algoveri_edmond_karp_safety_wit_35 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (ek_current_13: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH24 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) <> y)) (PreH26 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH27 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH28 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH29 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH30 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH31 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH32 : (y <> s_pre)) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "aug" ) )) # Int64  |-> aug)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_13 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ ((((Znth y ek_parents_11 0) * n_pre ) + y ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth y ek_parents_11 0) * n_pre ) + y )) ”
.

Definition algoveri_edmond_karp_safety_wit_36 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (ek_current_13: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH24 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) <> y)) (PreH26 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH27 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH28 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH29 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH30 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH31 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH32 : (y <> s_pre)) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "aug" ) )) # Int64  |-> aug)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_13 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (((Znth y ek_parents_11 0) * n_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth y ek_parents_11 0) * n_pre )) ”
.

Definition algoveri_edmond_karp_safety_wit_37 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (ek_current_13: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH24 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) <> y)) (PreH26 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH27 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH28 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH29 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH30 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH31 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH32 : (y <> s_pre)) ,
  (Int64Array.full cap (n_pre * n_pre ) ek_current_13 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "aug" ) )) # Int64  |-> aug)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_current_13 0) - aug ) <= INT64_MAX) ” 
  &&  “ ((INT64_MIN) <= ((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_current_13 0) - aug )) ”
) \/
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (ek_current_13: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH24 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) <> y)) (PreH26 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH27 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH28 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH29 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH30 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH31 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH32 : (y <> s_pre)) ,
  (Int64Array.full cap (n_pre * n_pre ) ek_current_13 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "aug" ) )) # Int64  |-> aug)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_current_13 0) - aug ) <= INT64_MAX) ” 
  &&  “ ((INT64_MIN) <= ((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_current_13 0) - aug )) ”
).

Definition algoveri_edmond_karp_safety_wit_37_split_goal_1 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (ek_current_13: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH24 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) <> y)) (PreH26 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH27 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH28 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH29 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH30 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH31 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH32 : (y <> s_pre)) ,
  (Int64Array.full cap (n_pre * n_pre ) ek_current_13 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "aug" ) )) # Int64  |-> aug)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_current_13 0) - aug ) <= INT64_MAX) ”
.

Definition algoveri_edmond_karp_safety_wit_37_split_goal_2 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (ek_current_13: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH24 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) <> y)) (PreH26 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH27 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH28 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH29 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH30 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH31 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH32 : (y <> s_pre)) ,
  (Int64Array.full cap (n_pre * n_pre ) ek_current_13 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "aug" ) )) # Int64  |-> aug)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ ((INT64_MIN) <= ((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_current_13 0) - aug )) ”
.

Definition algoveri_edmond_karp_safety_wit_38 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (ek_current_14: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (HalfState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_14 y )) (PreH22 : (0 <= y)) (PreH23 : (y < n_pre)) (PreH24 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH26 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH27 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH28 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH29 : (y <> s_pre)) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "aug" ) )) # Int64  |-> aug)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_14 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (((y * n_pre ) + (Znth y ek_parents_11 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((y * n_pre ) + (Znth y ek_parents_11 0) )) ”
.

Definition algoveri_edmond_karp_safety_wit_39 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (ek_current_14: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (HalfState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_14 y )) (PreH22 : (0 <= y)) (PreH23 : (y < n_pre)) (PreH24 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH26 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH27 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH28 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH29 : (y <> s_pre)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "aug" ) )) # Int64  |-> aug)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_14 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  (IntArray.full par n_pre ek_parents_11 )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ ((y * n_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y * n_pre )) ”
.

Definition algoveri_edmond_karp_safety_wit_40 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (ek_current_14: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (HalfState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_14 y )) (PreH22 : (0 <= y)) (PreH23 : (y < n_pre)) (PreH24 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH26 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH27 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH28 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH29 : (y <> s_pre)) ,
  (Int64Array.full cap (n_pre * n_pre ) ek_current_14 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "aug" ) )) # Int64  |-> aug)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (((Znth ((y * n_pre ) + (Znth y ek_parents_11 0) ) ek_current_14 0) + aug ) <= INT64_MAX) ” 
  &&  “ ((INT64_MIN) <= ((Znth ((y * n_pre ) + (Znth y ek_parents_11 0) ) ek_current_14 0) + aug )) ”
) \/
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (ek_current_14: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (HalfState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_14 y )) (PreH22 : (0 <= y)) (PreH23 : (y < n_pre)) (PreH24 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH26 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH27 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH28 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH29 : (y <> s_pre)) ,
  (Int64Array.full cap (n_pre * n_pre ) ek_current_14 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "aug" ) )) # Int64  |-> aug)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (((Znth ((y * n_pre ) + (Znth y ek_parents_11 0) ) ek_current_14 0) + aug ) <= INT64_MAX) ” 
  &&  “ ((INT64_MIN) <= ((Znth ((y * n_pre ) + (Znth y ek_parents_11 0) ) ek_current_14 0) + aug )) ”
).

Definition algoveri_edmond_karp_safety_wit_40_split_goal_1 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (ek_current_14: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (HalfState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_14 y )) (PreH22 : (0 <= y)) (PreH23 : (y < n_pre)) (PreH24 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH26 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH27 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH28 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH29 : (y <> s_pre)) ,
  (Int64Array.full cap (n_pre * n_pre ) ek_current_14 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "aug" ) )) # Int64  |-> aug)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (((Znth ((y * n_pre ) + (Znth y ek_parents_11 0) ) ek_current_14 0) + aug ) <= INT64_MAX) ”
.

Definition algoveri_edmond_karp_safety_wit_40_split_goal_2 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (ek_current_14: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (HalfState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_14 y )) (PreH22 : (0 <= y)) (PreH23 : (y < n_pre)) (PreH24 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH26 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH27 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH28 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH29 : (y <> s_pre)) ,
  (Int64Array.full cap (n_pre * n_pre ) ek_current_14 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "aug" ) )) # Int64  |-> aug)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ ((INT64_MIN) <= ((Znth ((y * n_pre ) + (Znth y ek_parents_11 0) ) ek_current_14 0) + aug )) ”
.

Definition algoveri_edmond_karp_safety_wit_41 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (qt: Z) (h: Z) (aug: Z) (flow: Z) (cap: Z) (par: Z) (q: Z) (ek_current_15: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= qt)) (PreH13 : (qt <= n_pre)) (PreH14 : (0 <= h)) (PreH15 : (h <= qt)) (PreH16 : (1 <= aug)) (PreH17 : (aug <= 200000)) (PreH18 : (0 <= flow)) (PreH19 : (flow <= (100000 * n_pre ))) (PreH20 : (0 <= (flow + aug ))) (PreH21 : ((flow + aug ) <= (100000 * n_pre ))) (PreH22 : (OuterState n_pre s_pre t_pre us vs cs ek_current_15 (flow + aug ) )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "aug" ) )) # Int64  |-> aug)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_15 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  (IntArray.full par n_pre ek_parents_11 )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ ((flow + aug ) <= INT64_MAX) ” 
  &&  “ ((INT64_MIN) <= (flow + aug )) ”
.

Definition algoveri_edmond_karp_entail_wit_1 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (retval: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) ,
  (Int64Array.full retval (n_pre * n_pre ) (Zeros ((n_pre * n_pre ))) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
|--
  EX (ek_matrix_1: (@list Z)) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (BuildState n_pre us vs cs 0 ek_matrix_1 ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full retval (n_pre * n_pre ) ek_matrix_1 )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) ,
  TT && emp 
|--
  “ (BuildState n_pre us vs cs 0 (Zeros ((n_pre * n_pre ))) ) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_1_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) ,
  (BuildState n_pre us vs cs 0 (Zeros ((n_pre * n_pre ))) )
.

Definition algoveri_edmond_karp_entail_wit_2 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (cap: Z) (ek_matrix_1: (@list Z)) (i: Z) (flow: Z) (PreH1 : (i < m_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (flow = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= m_pre)) (PreH16 : (BuildState n_pre us vs cs i ek_matrix_1 )) (PreH17 : (1 <= n_pre)) (PreH18 : (n_pre <= 1000)) (PreH19 : (0 <= s_pre)) (PreH20 : (s_pre < n_pre)) (PreH21 : (0 <= t_pre)) (PreH22 : (t_pre < n_pre)) (PreH23 : (s_pre <> t_pre)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre s_pre t_pre us vs cs )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_matrix_1 )
|--
  EX (ek_matrix_2: (@list Z)) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (flow = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < m_pre) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (vs) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (cs) (0))) ” 
  &&  “ ((Znth (i) (cs) (0)) <= 100000) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre )) ” 
  &&  “ (BuildState n_pre us vs cs i ek_matrix_2 ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_matrix_2 )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_1: (@list Z)) (i: Z) (flow: Z) (PreH1 : (i < m_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (flow = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= m_pre)) (PreH16 : (BuildState n_pre us vs cs i ek_matrix_1 )) (PreH17 : (1 <= n_pre)) (PreH18 : (n_pre <= 1000)) (PreH19 : (0 <= s_pre)) (PreH20 : (s_pre < n_pre)) (PreH21 : (0 <= t_pre)) (PreH22 : (t_pre < n_pre)) (PreH23 : (s_pre <> t_pre)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre s_pre t_pre us vs cs )) ,
  TT && emp 
|--
  “ ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre )) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((Znth (i) (cs) (0)) <= 100000) ” 
  &&  “ (0 <= (Znth (i) (cs) (0))) ” 
  &&  “ ((Znth (i) (vs) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_2_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_1: (@list Z)) (i: Z) (flow: Z) (PreH1 : (i < m_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (flow = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= m_pre)) (PreH16 : (BuildState n_pre us vs cs i ek_matrix_1 )) (PreH17 : (1 <= n_pre)) (PreH18 : (n_pre <= 1000)) (PreH19 : (0 <= s_pre)) (PreH20 : (s_pre < n_pre)) (PreH21 : (0 <= t_pre)) (PreH22 : (t_pre < n_pre)) (PreH23 : (s_pre <> t_pre)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre s_pre t_pre us vs cs )) ,
  ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))
.

Definition algoveri_edmond_karp_entail_wit_2_split_goal_2 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_1: (@list Z)) (i: Z) (flow: Z) (PreH1 : (i < m_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (flow = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= m_pre)) (PreH16 : (BuildState n_pre us vs cs i ek_matrix_1 )) (PreH17 : (1 <= n_pre)) (PreH18 : (n_pre <= 1000)) (PreH19 : (0 <= s_pre)) (PreH20 : (s_pre < n_pre)) (PreH21 : (0 <= t_pre)) (PreH22 : (t_pre < n_pre)) (PreH23 : (s_pre <> t_pre)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre s_pre t_pre us vs cs )) ,
  (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))
.

Definition algoveri_edmond_karp_entail_wit_2_split_goal_3 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_1: (@list Z)) (i: Z) (flow: Z) (PreH1 : (i < m_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (flow = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= m_pre)) (PreH16 : (BuildState n_pre us vs cs i ek_matrix_1 )) (PreH17 : (1 <= n_pre)) (PreH18 : (n_pre <= 1000)) (PreH19 : (0 <= s_pre)) (PreH20 : (s_pre < n_pre)) (PreH21 : (0 <= t_pre)) (PreH22 : (t_pre < n_pre)) (PreH23 : (s_pre <> t_pre)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre s_pre t_pre us vs cs )) ,
  ((Znth (i) (cs) (0)) <= 100000)
.

Definition algoveri_edmond_karp_entail_wit_2_split_goal_4 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_1: (@list Z)) (i: Z) (flow: Z) (PreH1 : (i < m_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (flow = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= m_pre)) (PreH16 : (BuildState n_pre us vs cs i ek_matrix_1 )) (PreH17 : (1 <= n_pre)) (PreH18 : (n_pre <= 1000)) (PreH19 : (0 <= s_pre)) (PreH20 : (s_pre < n_pre)) (PreH21 : (0 <= t_pre)) (PreH22 : (t_pre < n_pre)) (PreH23 : (s_pre <> t_pre)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre s_pre t_pre us vs cs )) ,
  (0 <= (Znth (i) (cs) (0)))
.

Definition algoveri_edmond_karp_entail_wit_2_split_goal_5 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_1: (@list Z)) (i: Z) (flow: Z) (PreH1 : (i < m_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (flow = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= m_pre)) (PreH16 : (BuildState n_pre us vs cs i ek_matrix_1 )) (PreH17 : (1 <= n_pre)) (PreH18 : (n_pre <= 1000)) (PreH19 : (0 <= s_pre)) (PreH20 : (s_pre < n_pre)) (PreH21 : (0 <= t_pre)) (PreH22 : (t_pre < n_pre)) (PreH23 : (s_pre <> t_pre)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre s_pre t_pre us vs cs )) ,
  ((Znth (i) (vs) (0)) < n_pre)
.

Definition algoveri_edmond_karp_entail_wit_2_split_goal_6 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_1: (@list Z)) (i: Z) (flow: Z) (PreH1 : (i < m_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (flow = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= m_pre)) (PreH16 : (BuildState n_pre us vs cs i ek_matrix_1 )) (PreH17 : (1 <= n_pre)) (PreH18 : (n_pre <= 1000)) (PreH19 : (0 <= s_pre)) (PreH20 : (s_pre < n_pre)) (PreH21 : (0 <= t_pre)) (PreH22 : (t_pre < n_pre)) (PreH23 : (s_pre <> t_pre)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre s_pre t_pre us vs cs )) ,
  (0 <= (Znth (i) (vs) (0)))
.

Definition algoveri_edmond_karp_entail_wit_2_split_goal_7 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_1: (@list Z)) (i: Z) (flow: Z) (PreH1 : (i < m_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (flow = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= m_pre)) (PreH16 : (BuildState n_pre us vs cs i ek_matrix_1 )) (PreH17 : (1 <= n_pre)) (PreH18 : (n_pre <= 1000)) (PreH19 : (0 <= s_pre)) (PreH20 : (s_pre < n_pre)) (PreH21 : (0 <= t_pre)) (PreH22 : (t_pre < n_pre)) (PreH23 : (s_pre <> t_pre)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre s_pre t_pre us vs cs )) ,
  ((Znth (i) (us) (0)) < n_pre)
.

Definition algoveri_edmond_karp_entail_wit_2_split_goal_8 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_1: (@list Z)) (i: Z) (flow: Z) (PreH1 : (i < m_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (flow = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= m_pre)) (PreH16 : (BuildState n_pre us vs cs i ek_matrix_1 )) (PreH17 : (1 <= n_pre)) (PreH18 : (n_pre <= 1000)) (PreH19 : (0 <= s_pre)) (PreH20 : (s_pre < n_pre)) (PreH21 : (0 <= t_pre)) (PreH22 : (t_pre < n_pre)) (PreH23 : (s_pre <> t_pre)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre s_pre t_pre us vs cs )) ,
  (0 <= (Znth (i) (us) (0)))
.

Definition algoveri_edmond_karp_entail_wit_3 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_2: (@list Z)) (flow: Z) (i: Z) (cap: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (flow = 0)) (PreH13 : (0 <= i)) (PreH14 : (i < m_pre)) (PreH15 : (0 <= (Znth (i) (us) (0)))) (PreH16 : ((Znth (i) (us) (0)) < n_pre)) (PreH17 : (0 <= (Znth (i) (vs) (0)))) (PreH18 : ((Znth (i) (vs) (0)) < n_pre)) (PreH19 : (0 <= (Znth (i) (cs) (0)))) (PreH20 : ((Znth (i) (cs) (0)) <= 100000)) (PreH21 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH22 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH23 : (BuildState n_pre us vs cs i ek_matrix_2 )) ,
  (Int64Array.full cap (n_pre * n_pre ) (replace_Znth ((((Znth i us 0) * n_pre ) + (Znth i vs 0) )) (((Znth (((Znth i us 0) * n_pre ) + (Znth i vs 0) ) ek_matrix_2 0) + (Znth i cs 0) )) (ek_matrix_2)) )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
|--
  EX (ek_matrix_1: (@list Z)) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (flow = 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= m_pre) ” 
  &&  “ (BuildState n_pre us vs cs (i + 1 ) ek_matrix_1 ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_matrix_1 )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_2: (@list Z)) (flow: Z) (i: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (flow = 0)) (PreH13 : (0 <= i)) (PreH14 : (i < m_pre)) (PreH15 : (0 <= (Znth (i) (us) (0)))) (PreH16 : ((Znth (i) (us) (0)) < n_pre)) (PreH17 : (0 <= (Znth (i) (vs) (0)))) (PreH18 : ((Znth (i) (vs) (0)) < n_pre)) (PreH19 : (0 <= (Znth (i) (cs) (0)))) (PreH20 : ((Znth (i) (cs) (0)) <= 100000)) (PreH21 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH22 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH23 : (BuildState n_pre us vs cs i ek_matrix_2 )) ,
  TT && emp 
|--
  “ (BuildState n_pre us vs cs (i + 1 ) (replace_Znth ((((Znth i us 0) * n_pre ) + (Znth i vs 0) )) (((Znth (((Znth i us 0) * n_pre ) + (Znth i vs 0) ) ek_matrix_2 0) + (Znth i cs 0) )) (ek_matrix_2)) ) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_3_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_2: (@list Z)) (flow: Z) (i: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (flow = 0)) (PreH13 : (0 <= i)) (PreH14 : (i < m_pre)) (PreH15 : (0 <= (Znth (i) (us) (0)))) (PreH16 : ((Znth (i) (us) (0)) < n_pre)) (PreH17 : (0 <= (Znth (i) (vs) (0)))) (PreH18 : ((Znth (i) (vs) (0)) < n_pre)) (PreH19 : (0 <= (Znth (i) (cs) (0)))) (PreH20 : ((Znth (i) (cs) (0)) <= 100000)) (PreH21 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH22 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH23 : (BuildState n_pre us vs cs i ek_matrix_2 )) ,
  (BuildState n_pre us vs cs (i + 1 ) (replace_Znth ((((Znth i us 0) * n_pre ) + (Znth i vs 0) )) (((Znth (((Znth i us 0) * n_pre ) + (Znth i vs 0) ) ek_matrix_2 0) + (Znth i cs 0) )) (ek_matrix_2)) )
.

Definition algoveri_edmond_karp_entail_wit_4 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (cap: Z) (ek_matrix_1: (@list Z)) (i: Z) (flow: Z) (PreH1 : (i >= m_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (flow = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= m_pre)) (PreH16 : (BuildState n_pre us vs cs i ek_matrix_1 )) (PreH17 : (1 <= n_pre)) (PreH18 : (n_pre <= 1000)) (PreH19 : (0 <= s_pre)) (PreH20 : (s_pre < n_pre)) (PreH21 : (0 <= t_pre)) (PreH22 : (t_pre < n_pre)) (PreH23 : (s_pre <> t_pre)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre s_pre t_pre us vs cs )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_matrix_1 )
|--
  EX (ek_base_3: (@list Z)) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_3 )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_1: (@list Z)) (i: Z) (flow: Z) (PreH1 : (i >= m_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (flow = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= m_pre)) (PreH16 : (BuildState n_pre us vs cs i ek_matrix_1 )) (PreH17 : (1 <= n_pre)) (PreH18 : (n_pre <= 1000)) (PreH19 : (0 <= s_pre)) (PreH20 : (s_pre < n_pre)) (PreH21 : (0 <= t_pre)) (PreH22 : (t_pre < n_pre)) (PreH23 : (s_pre <> t_pre)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre s_pre t_pre us vs cs )) ,
  TT && emp 
|--
  “ (OuterState n_pre s_pre t_pre us vs cs ek_matrix_1 0 ) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_4_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_1: (@list Z)) (i: Z) (flow: Z) (PreH1 : (i >= m_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (flow = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= m_pre)) (PreH16 : (BuildState n_pre us vs cs i ek_matrix_1 )) (PreH17 : (1 <= n_pre)) (PreH18 : (n_pre <= 1000)) (PreH19 : (0 <= s_pre)) (PreH20 : (s_pre < n_pre)) (PreH21 : (0 <= t_pre)) (PreH22 : (t_pre < n_pre)) (PreH23 : (s_pre <> t_pre)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre s_pre t_pre us vs cs )) ,
  (OuterState n_pre s_pre t_pre us vs cs ek_matrix_1 0 )
.

Definition algoveri_edmond_karp_entail_wit_5 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow: Z) (cap: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_3 )
|--
  EX (ek_base_4: (@list Z)) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
.

Definition algoveri_edmond_karp_entail_wit_6 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow: Z) (cap: Z) (flow_2: Z) (ek_base_4: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow_2)) (PreH13 : (flow_2 <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH15 : (1 <= n_pre)) (PreH16 : (n_pre <= 1000)) (PreH17 : (0 <= s_pre)) (PreH18 : (s_pre < n_pre)) (PreH19 : (0 <= t_pre)) (PreH20 : (t_pre < n_pre)) (PreH21 : (s_pre <> t_pre)) (PreH22 : (0 <= m_pre)) (PreH23 : (m_pre <= INT_MAX)) (PreH24 : (m_pre = (Zlength (us)))) (PreH25 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH26 : (0 <= flow)) (PreH27 : (flow <= (100000 * n_pre ))) (PreH28 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow )) ,
  (IntArray.undef_full retval_2 n_pre )
  **  (IntArray.undef_full retval n_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full retval 0 (Unseen (0)) )
  **  (IntArray.undef_seg retval 0 n_pre )
  **  (IntArray.undef_full retval_2 n_pre )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow: Z) (flow_2: Z) (ek_base_4: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow_2)) (PreH13 : (flow_2 <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH15 : (1 <= n_pre)) (PreH16 : (n_pre <= 1000)) (PreH17 : (0 <= s_pre)) (PreH18 : (s_pre < n_pre)) (PreH19 : (0 <= t_pre)) (PreH20 : (t_pre < n_pre)) (PreH21 : (s_pre <> t_pre)) (PreH22 : (0 <= m_pre)) (PreH23 : (m_pre <= INT_MAX)) (PreH24 : (m_pre = (Zlength (us)))) (PreH25 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH26 : (0 <= flow)) (PreH27 : (flow <= (100000 * n_pre ))) (PreH28 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow )) ,
  TT && emp 
|--
  “ ((Unseen (0)) = (@nil Z)) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_6_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow: Z) (flow_2: Z) (ek_base_4: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow_2)) (PreH13 : (flow_2 <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH15 : (1 <= n_pre)) (PreH16 : (n_pre <= 1000)) (PreH17 : (0 <= s_pre)) (PreH18 : (s_pre < n_pre)) (PreH19 : (0 <= t_pre)) (PreH20 : (t_pre < n_pre)) (PreH21 : (s_pre <> t_pre)) (PreH22 : (0 <= m_pre)) (PreH23 : (m_pre <= INT_MAX)) (PreH24 : (m_pre = (Zlength (us)))) (PreH25 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH26 : (0 <= flow)) (PreH27 : (flow <= (100000 * n_pre ))) (PreH28 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow )) ,
  ((Unseen (0)) = (@nil Z))
.

Definition algoveri_edmond_karp_entail_wit_7 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow: Z) (flow_2: Z) (ek_base_4: (@list Z)) (q: Z) (par: Z) (cap: Z) (i: Z) (flow_3: Z) (PreH1 : (i < n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow_3)) (PreH14 : (flow_3 <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_3 )) (PreH16 : (0 <= i)) (PreH17 : (i <= n_pre)) (PreH18 : (1 <= n_pre)) (PreH19 : (n_pre <= 1000)) (PreH20 : (0 <= s_pre)) (PreH21 : (s_pre < n_pre)) (PreH22 : (0 <= t_pre)) (PreH23 : (t_pre < n_pre)) (PreH24 : (s_pre <> t_pre)) (PreH25 : (0 <= m_pre)) (PreH26 : (m_pre <= INT_MAX)) (PreH27 : (m_pre = (Zlength (us)))) (PreH28 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH29 : (0 <= flow_2)) (PreH30 : (flow_2 <= (100000 * n_pre ))) (PreH31 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH32 : (1 <= n_pre)) (PreH33 : (n_pre <= 1000)) (PreH34 : (0 <= s_pre)) (PreH35 : (s_pre < n_pre)) (PreH36 : (0 <= t_pre)) (PreH37 : (t_pre < n_pre)) (PreH38 : (s_pre <> t_pre)) (PreH39 : (0 <= m_pre)) (PreH40 : (m_pre <= INT_MAX)) (PreH41 : (m_pre = (Zlength (us)))) (PreH42 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH43 : (0 <= flow)) (PreH44 : (flow <= (100000 * n_pre ))) (PreH45 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow )) ,
  (IntArray.full par (i + 1 ) (app ((Unseen (i))) ((cons ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg par (i + 1 ) n_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.undef_full q n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_3) ” 
  &&  “ (flow_3 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_3 ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par (i + 1 ) (Unseen ((i + 1 ))) )
  **  (IntArray.undef_seg par (i + 1 ) n_pre )
  **  (IntArray.undef_full q n_pre )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow: Z) (flow_2: Z) (ek_base_4: (@list Z)) (i: Z) (flow_3: Z) (PreH1 : (i < n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow_3)) (PreH14 : (flow_3 <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_3 )) (PreH16 : (0 <= i)) (PreH17 : (i <= n_pre)) (PreH18 : (1 <= n_pre)) (PreH19 : (n_pre <= 1000)) (PreH20 : (0 <= s_pre)) (PreH21 : (s_pre < n_pre)) (PreH22 : (0 <= t_pre)) (PreH23 : (t_pre < n_pre)) (PreH24 : (s_pre <> t_pre)) (PreH25 : (0 <= m_pre)) (PreH26 : (m_pre <= INT_MAX)) (PreH27 : (m_pre = (Zlength (us)))) (PreH28 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH29 : (0 <= flow_2)) (PreH30 : (flow_2 <= (100000 * n_pre ))) (PreH31 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH32 : (1 <= n_pre)) (PreH33 : (n_pre <= 1000)) (PreH34 : (0 <= s_pre)) (PreH35 : (s_pre < n_pre)) (PreH36 : (0 <= t_pre)) (PreH37 : (t_pre < n_pre)) (PreH38 : (s_pre <> t_pre)) (PreH39 : (0 <= m_pre)) (PreH40 : (m_pre <= INT_MAX)) (PreH41 : (m_pre = (Zlength (us)))) (PreH42 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH43 : (0 <= flow)) (PreH44 : (flow <= (100000 * n_pre ))) (PreH45 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow )) ,
  TT && emp 
|--
  “ ((app ((Unseen (i))) ((cons ((-1)) ((@nil Z))))) = (Unseen ((i + 1 )))) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_7_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow: Z) (flow_2: Z) (ek_base_4: (@list Z)) (i: Z) (flow_3: Z) (PreH1 : (i < n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow_3)) (PreH14 : (flow_3 <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_3 )) (PreH16 : (0 <= i)) (PreH17 : (i <= n_pre)) (PreH18 : (1 <= n_pre)) (PreH19 : (n_pre <= 1000)) (PreH20 : (0 <= s_pre)) (PreH21 : (s_pre < n_pre)) (PreH22 : (0 <= t_pre)) (PreH23 : (t_pre < n_pre)) (PreH24 : (s_pre <> t_pre)) (PreH25 : (0 <= m_pre)) (PreH26 : (m_pre <= INT_MAX)) (PreH27 : (m_pre = (Zlength (us)))) (PreH28 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH29 : (0 <= flow_2)) (PreH30 : (flow_2 <= (100000 * n_pre ))) (PreH31 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH32 : (1 <= n_pre)) (PreH33 : (n_pre <= 1000)) (PreH34 : (0 <= s_pre)) (PreH35 : (s_pre < n_pre)) (PreH36 : (0 <= t_pre)) (PreH37 : (t_pre < n_pre)) (PreH38 : (s_pre <> t_pre)) (PreH39 : (0 <= m_pre)) (PreH40 : (m_pre <= INT_MAX)) (PreH41 : (m_pre = (Zlength (us)))) (PreH42 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH43 : (0 <= flow)) (PreH44 : (flow <= (100000 * n_pre ))) (PreH45 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow )) ,
  ((app ((Unseen (i))) ((cons ((-1)) ((@nil Z))))) = (Unseen ((i + 1 ))))
.

Definition algoveri_edmond_karp_entail_wit_8 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow_2: Z) (flow_3: Z) (ek_base_4: (@list Z)) (q: Z) (par: Z) (cap: Z) (i: Z) (flow: Z) (PreH1 : (i >= n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= i)) (PreH17 : (i <= n_pre)) (PreH18 : (1 <= n_pre)) (PreH19 : (n_pre <= 1000)) (PreH20 : (0 <= s_pre)) (PreH21 : (s_pre < n_pre)) (PreH22 : (0 <= t_pre)) (PreH23 : (t_pre < n_pre)) (PreH24 : (s_pre <> t_pre)) (PreH25 : (0 <= m_pre)) (PreH26 : (m_pre <= INT_MAX)) (PreH27 : (m_pre = (Zlength (us)))) (PreH28 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH29 : (0 <= flow_3)) (PreH30 : (flow_3 <= (100000 * n_pre ))) (PreH31 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_3 )) (PreH32 : (1 <= n_pre)) (PreH33 : (n_pre <= 1000)) (PreH34 : (0 <= s_pre)) (PreH35 : (s_pre < n_pre)) (PreH36 : (0 <= t_pre)) (PreH37 : (t_pre < n_pre)) (PreH38 : (s_pre <> t_pre)) (PreH39 : (0 <= m_pre)) (PreH40 : (m_pre <= INT_MAX)) (PreH41 : (m_pre = (Zlength (us)))) (PreH42 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH43 : (0 <= flow_2)) (PreH44 : (flow_2 <= (100000 * n_pre ))) (PreH45 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow_2 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par i (Unseen (i)) )
  **  (IntArray.undef_seg par i n_pre )
  **  (IntArray.undef_full q n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre (Unseen (n_pre)) )
  **  (IntArray.full q 0 (@nil Z) )
  **  (IntArray.undef_seg q 0 n_pre )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow_2: Z) (flow_3: Z) (ek_base_4: (@list Z)) (par: Z) (i: Z) (flow: Z) (PreH1 : (i >= n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= i)) (PreH17 : (i <= n_pre)) (PreH18 : (1 <= n_pre)) (PreH19 : (n_pre <= 1000)) (PreH20 : (0 <= s_pre)) (PreH21 : (s_pre < n_pre)) (PreH22 : (0 <= t_pre)) (PreH23 : (t_pre < n_pre)) (PreH24 : (s_pre <> t_pre)) (PreH25 : (0 <= m_pre)) (PreH26 : (m_pre <= INT_MAX)) (PreH27 : (m_pre = (Zlength (us)))) (PreH28 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH29 : (0 <= flow_3)) (PreH30 : (flow_3 <= (100000 * n_pre ))) (PreH31 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_3 )) (PreH32 : (1 <= n_pre)) (PreH33 : (n_pre <= 1000)) (PreH34 : (0 <= s_pre)) (PreH35 : (s_pre < n_pre)) (PreH36 : (0 <= t_pre)) (PreH37 : (t_pre < n_pre)) (PreH38 : (s_pre <> t_pre)) (PreH39 : (0 <= m_pre)) (PreH40 : (m_pre <= INT_MAX)) (PreH41 : (m_pre = (Zlength (us)))) (PreH42 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH43 : (0 <= flow_2)) (PreH44 : (flow_2 <= (100000 * n_pre ))) (PreH45 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow_2 )) ,
  (IntArray.full par i (Unseen (i)) )
|--
  (IntArray.full par n_pre (Unseen (n_pre)) )
).

Definition algoveri_edmond_karp_entail_wit_8_split_goal_spatial := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow_2: Z) (flow_3: Z) (ek_base_4: (@list Z)) (par: Z) (i: Z) (flow: Z) (PreH1 : (i >= n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= i)) (PreH17 : (i <= n_pre)) (PreH18 : (1 <= n_pre)) (PreH19 : (n_pre <= 1000)) (PreH20 : (0 <= s_pre)) (PreH21 : (s_pre < n_pre)) (PreH22 : (0 <= t_pre)) (PreH23 : (t_pre < n_pre)) (PreH24 : (s_pre <> t_pre)) (PreH25 : (0 <= m_pre)) (PreH26 : (m_pre <= INT_MAX)) (PreH27 : (m_pre = (Zlength (us)))) (PreH28 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH29 : (0 <= flow_3)) (PreH30 : (flow_3 <= (100000 * n_pre ))) (PreH31 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_3 )) (PreH32 : (1 <= n_pre)) (PreH33 : (n_pre <= 1000)) (PreH34 : (0 <= s_pre)) (PreH35 : (s_pre < n_pre)) (PreH36 : (0 <= t_pre)) (PreH37 : (t_pre < n_pre)) (PreH38 : (s_pre <> t_pre)) (PreH39 : (0 <= m_pre)) (PreH40 : (m_pre <= INT_MAX)) (PreH41 : (m_pre = (Zlength (us)))) (PreH42 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH43 : (0 <= flow_2)) (PreH44 : (flow_2 <= (100000 * n_pre ))) (PreH45 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow_2 )) ,
  (IntArray.full par i (Unseen (i)) )
|--
  (IntArray.full par n_pre (Unseen (n_pre)) )
.

Definition algoveri_edmond_karp_entail_wit_9 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow: Z) (h: Z) (qt: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (h = 0)) (PreH16 : (qt = 0)) ,
  (IntArray.full par n_pre (replace_Znth (s_pre) (s_pre) ((Unseen (n_pre)))) )
  **  (IntArray.full q (0 + 1 ) (app ((@nil Z)) ((cons (s_pre) ((@nil Z))))) )
  **  (IntArray.undef_seg q (0 + 1 ) n_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
|--
  EX (ek_parents_5: (@list Z))  (ek_queue_6: (@list Z)) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= (qt + 1 )) ” 
  &&  “ ((qt + 1 ) <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= (qt + 1 )) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (h = 0) ” 
  &&  “ (qt = 0) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_5 )
  **  (IntArray.full q (qt + 1 ) ek_queue_6 )
  **  (IntArray.undef_seg q (qt + 1 ) n_pre )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow: Z) (h: Z) (qt: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (h = 0)) (PreH16 : (qt = 0)) ,
  TT && emp 
|--
  “ (SearchState n_pre s_pre ek_base_4 (replace_Znth (s_pre) (s_pre) ((Unseen (n_pre)))) (app ((@nil Z)) ((cons (s_pre) ((@nil Z))))) 0 ) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_9_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow: Z) (h: Z) (qt: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (h = 0)) (PreH16 : (qt = 0)) ,
  (SearchState n_pre s_pre ek_base_4 (replace_Znth (s_pre) (s_pre) ((Unseen (n_pre)))) (app ((@nil Z)) ((cons (s_pre) ((@nil Z))))) 0 )
.

Definition algoveri_edmond_karp_entail_wit_10 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (h_2: Z) (qt_2: Z) (q: Z) (par: Z) (cap: Z) (h: Z) (qt: Z) (flow: Z) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (PreH1 : ((Znth t_pre ek_parents_5 0) < 0)) (PreH2 : (h < qt)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 1000)) (PreH5 : (0 <= s_pre)) (PreH6 : (s_pre < n_pre)) (PreH7 : (0 <= t_pre)) (PreH8 : (t_pre < n_pre)) (PreH9 : (s_pre <> t_pre)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH14 : (0 <= flow)) (PreH15 : (flow <= (100000 * n_pre ))) (PreH16 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH17 : (0 <= qt)) (PreH18 : (qt <= n_pre)) (PreH19 : (0 <= h)) (PreH20 : (h <= qt)) (PreH21 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH22 : (1 <= n_pre)) (PreH23 : (n_pre <= 1000)) (PreH24 : (0 <= s_pre)) (PreH25 : (s_pre < n_pre)) (PreH26 : (0 <= t_pre)) (PreH27 : (t_pre < n_pre)) (PreH28 : (s_pre <> t_pre)) (PreH29 : (0 <= m_pre)) (PreH30 : (m_pre <= INT_MAX)) (PreH31 : (m_pre = (Zlength (us)))) (PreH32 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH33 : (0 <= flow_2)) (PreH34 : (flow_2 <= (100000 * n_pre ))) (PreH35 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH36 : (h_2 = 0)) (PreH37 : (qt_2 = 0)) ,
  (IntArray.full par n_pre ek_parents_5 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full q qt ek_queue_6 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (h < qt) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h ) ” 
  &&  “ (0 <= (Znth (h) (ek_queue_6) (0))) ” 
  &&  “ ((Znth (h) (ek_queue_6) (0)) < n_pre) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_5 )
  **  (IntArray.full q qt ek_queue_6 )
  **  (IntArray.undef_seg q qt n_pre )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (h_2: Z) (qt_2: Z) (h: Z) (qt: Z) (flow: Z) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (PreH1 : ((Znth t_pre ek_parents_5 0) < 0)) (PreH2 : (h < qt)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 1000)) (PreH5 : (0 <= s_pre)) (PreH6 : (s_pre < n_pre)) (PreH7 : (0 <= t_pre)) (PreH8 : (t_pre < n_pre)) (PreH9 : (s_pre <> t_pre)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH14 : (0 <= flow)) (PreH15 : (flow <= (100000 * n_pre ))) (PreH16 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH17 : (0 <= qt)) (PreH18 : (qt <= n_pre)) (PreH19 : (0 <= h)) (PreH20 : (h <= qt)) (PreH21 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH22 : (1 <= n_pre)) (PreH23 : (n_pre <= 1000)) (PreH24 : (0 <= s_pre)) (PreH25 : (s_pre < n_pre)) (PreH26 : (0 <= t_pre)) (PreH27 : (t_pre < n_pre)) (PreH28 : (s_pre <> t_pre)) (PreH29 : (0 <= m_pre)) (PreH30 : (m_pre <= INT_MAX)) (PreH31 : (m_pre = (Zlength (us)))) (PreH32 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH33 : (0 <= flow_2)) (PreH34 : (flow_2 <= (100000 * n_pre ))) (PreH35 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH36 : (h_2 = 0)) (PreH37 : (qt_2 = 0)) ,
  TT && emp 
|--
  “ ((Znth (h) (ek_queue_6) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (h) (ek_queue_6) (0))) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_10_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (h_2: Z) (qt_2: Z) (h: Z) (qt: Z) (flow: Z) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (PreH1 : ((Znth t_pre ek_parents_5 0) < 0)) (PreH2 : (h < qt)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 1000)) (PreH5 : (0 <= s_pre)) (PreH6 : (s_pre < n_pre)) (PreH7 : (0 <= t_pre)) (PreH8 : (t_pre < n_pre)) (PreH9 : (s_pre <> t_pre)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH14 : (0 <= flow)) (PreH15 : (flow <= (100000 * n_pre ))) (PreH16 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH17 : (0 <= qt)) (PreH18 : (qt <= n_pre)) (PreH19 : (0 <= h)) (PreH20 : (h <= qt)) (PreH21 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH22 : (1 <= n_pre)) (PreH23 : (n_pre <= 1000)) (PreH24 : (0 <= s_pre)) (PreH25 : (s_pre < n_pre)) (PreH26 : (0 <= t_pre)) (PreH27 : (t_pre < n_pre)) (PreH28 : (s_pre <> t_pre)) (PreH29 : (0 <= m_pre)) (PreH30 : (m_pre <= INT_MAX)) (PreH31 : (m_pre = (Zlength (us)))) (PreH32 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH33 : (0 <= flow_2)) (PreH34 : (flow_2 <= (100000 * n_pre ))) (PreH35 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH36 : (h_2 = 0)) (PreH37 : (qt_2 = 0)) ,
  ((Znth (h) (ek_queue_6) (0)) < n_pre)
.

Definition algoveri_edmond_karp_entail_wit_10_split_goal_2 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (h_2: Z) (qt_2: Z) (h: Z) (qt: Z) (flow: Z) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (PreH1 : ((Znth t_pre ek_parents_5 0) < 0)) (PreH2 : (h < qt)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 1000)) (PreH5 : (0 <= s_pre)) (PreH6 : (s_pre < n_pre)) (PreH7 : (0 <= t_pre)) (PreH8 : (t_pre < n_pre)) (PreH9 : (s_pre <> t_pre)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH14 : (0 <= flow)) (PreH15 : (flow <= (100000 * n_pre ))) (PreH16 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH17 : (0 <= qt)) (PreH18 : (qt <= n_pre)) (PreH19 : (0 <= h)) (PreH20 : (h <= qt)) (PreH21 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH22 : (1 <= n_pre)) (PreH23 : (n_pre <= 1000)) (PreH24 : (0 <= s_pre)) (PreH25 : (s_pre < n_pre)) (PreH26 : (0 <= t_pre)) (PreH27 : (t_pre < n_pre)) (PreH28 : (s_pre <> t_pre)) (PreH29 : (0 <= m_pre)) (PreH30 : (m_pre <= INT_MAX)) (PreH31 : (m_pre = (Zlength (us)))) (PreH32 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH33 : (0 <= flow_2)) (PreH34 : (flow_2 <= (100000 * n_pre ))) (PreH35 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH36 : (h_2 = 0)) (PreH37 : (qt_2 = 0)) ,
  (0 <= (Znth (h) (ek_queue_6) (0)))
.

Definition algoveri_edmond_karp_entail_wit_11 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (h < qt)) (PreH20 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH21 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH22 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  (IntArray.full q qt ek_queue_6 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_5 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  EX (ek_parents_7: (@list Z))  (ek_queue_8: (@list Z)) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= (h + 1 )) ” 
  &&  “ ((h + 1 ) <= qt) ” 
  &&  “ (1 <= (h + 1 )) ” 
  &&  “ (0 <= (Znth h ek_queue_6 0)) ” 
  &&  “ ((Znth h ek_queue_6 0) < n_pre) ” 
  &&  “ (0 <= ((Znth h ek_queue_6 0) * n_pre )) ” 
  &&  “ ((((Znth h ek_queue_6 0) * n_pre ) + n_pre ) <= (n_pre * n_pre )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 (h + 1 ) (Znth h ek_queue_6 0) 0 ) ” 
  &&  “ (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (h < qt) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h ) ” 
  &&  “ (0 <= (Znth (h) (ek_queue_6) (0))) ” 
  &&  “ ((Znth (h) (ek_queue_6) (0)) < n_pre) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_7 )
  **  (IntArray.full q qt ek_queue_8 )
  **  (IntArray.undef_seg q qt n_pre )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (h < qt)) (PreH20 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH21 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH22 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  TT && emp 
|--
  “ (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 ) ” 
  &&  “ (RowState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 (h + 1 ) (Znth h ek_queue_6 0) 0 ) ” 
  &&  “ ((((Znth h ek_queue_6 0) * n_pre ) + n_pre ) <= (n_pre * n_pre )) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_11_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (h < qt)) (PreH20 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH21 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH22 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )
.

Definition algoveri_edmond_karp_entail_wit_11_split_goal_2 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (h < qt)) (PreH20 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH21 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH22 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  (RowState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 (h + 1 ) (Znth h ek_queue_6 0) 0 )
.

Definition algoveri_edmond_karp_entail_wit_11_split_goal_3 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (h < qt)) (PreH20 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH21 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH22 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  ((((Znth h ek_queue_6 0) * n_pre ) + n_pre ) <= (n_pre * n_pre ))
.

Definition algoveri_edmond_karp_entail_wit_12 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (q: Z) (par: Z) (cap: Z) (y: Z) (x: Z) (h: Z) (qt: Z) (flow: Z) (ek_parents_7: (@list Z)) (ek_queue_8: (@list Z)) (PreH1 : ((Znth ((x * n_pre ) + y ) ek_base_4 0) > 0)) (PreH2 : ((Znth y ek_parents_7 0) < 0)) (PreH3 : (y < n_pre)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 1000)) (PreH6 : (0 <= s_pre)) (PreH7 : (s_pre < n_pre)) (PreH8 : (0 <= t_pre)) (PreH9 : (t_pre < n_pre)) (PreH10 : (s_pre <> t_pre)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH15 : (0 <= flow)) (PreH16 : (flow <= (100000 * n_pre ))) (PreH17 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH18 : (0 <= qt)) (PreH19 : (qt <= n_pre)) (PreH20 : (0 <= h)) (PreH21 : (h <= qt)) (PreH22 : (1 <= h)) (PreH23 : (0 <= x)) (PreH24 : (x < n_pre)) (PreH25 : (0 <= (x * n_pre ))) (PreH26 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH27 : (0 <= y)) (PreH28 : (y <= n_pre)) (PreH29 : (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h x y )) (PreH30 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) (PreH31 : (1 <= n_pre)) (PreH32 : (n_pre <= 1000)) (PreH33 : (0 <= s_pre)) (PreH34 : (s_pre < n_pre)) (PreH35 : (0 <= t_pre)) (PreH36 : (t_pre < n_pre)) (PreH37 : (s_pre <> t_pre)) (PreH38 : (0 <= m_pre)) (PreH39 : (m_pre <= INT_MAX)) (PreH40 : (m_pre = (Zlength (us)))) (PreH41 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH42 : (0 <= flow_2)) (PreH43 : (flow_2 <= (100000 * n_pre ))) (PreH44 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH45 : (0 <= qt_2)) (PreH46 : (qt_2 <= n_pre)) (PreH47 : (0 <= h_2)) (PreH48 : (h_2 <= qt_2)) (PreH49 : (h_2 < qt_2)) (PreH50 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h_2 )) (PreH51 : (0 <= (Znth (h_2) (ek_queue_6) (0)))) (PreH52 : ((Znth (h_2) (ek_queue_6) (0)) < n_pre)) ,
  (IntArray.full par n_pre (replace_Znth (y) (x) (ek_parents_7)) )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt ek_queue_8 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  EX (ek_parents_9: (@list Z))  (ek_queue_10: (@list Z)) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (qt < n_pre) ” 
  &&  “ (1 <= h) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (x * n_pre )) ” 
  &&  “ (((x * n_pre ) + n_pre ) <= (n_pre * n_pre )) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (PushReady n_pre s_pre ek_base_4 ek_parents_9 ek_queue_10 h x y ) ” 
  &&  “ (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_9 )
  **  (IntArray.full q qt ek_queue_10 )
  **  (IntArray.undef_seg q qt n_pre )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (y: Z) (x: Z) (h: Z) (qt: Z) (flow: Z) (ek_parents_7: (@list Z)) (ek_queue_8: (@list Z)) (PreH1 : ((Znth ((x * n_pre ) + y ) ek_base_4 0) > 0)) (PreH2 : ((Znth y ek_parents_7 0) < 0)) (PreH3 : (y < n_pre)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 1000)) (PreH6 : (0 <= s_pre)) (PreH7 : (s_pre < n_pre)) (PreH8 : (0 <= t_pre)) (PreH9 : (t_pre < n_pre)) (PreH10 : (s_pre <> t_pre)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH15 : (0 <= flow)) (PreH16 : (flow <= (100000 * n_pre ))) (PreH17 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH18 : (0 <= qt)) (PreH19 : (qt <= n_pre)) (PreH20 : (0 <= h)) (PreH21 : (h <= qt)) (PreH22 : (1 <= h)) (PreH23 : (0 <= x)) (PreH24 : (x < n_pre)) (PreH25 : (0 <= (x * n_pre ))) (PreH26 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH27 : (0 <= y)) (PreH28 : (y <= n_pre)) (PreH29 : (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h x y )) (PreH30 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) (PreH31 : (1 <= n_pre)) (PreH32 : (n_pre <= 1000)) (PreH33 : (0 <= s_pre)) (PreH34 : (s_pre < n_pre)) (PreH35 : (0 <= t_pre)) (PreH36 : (t_pre < n_pre)) (PreH37 : (s_pre <> t_pre)) (PreH38 : (0 <= m_pre)) (PreH39 : (m_pre <= INT_MAX)) (PreH40 : (m_pre = (Zlength (us)))) (PreH41 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH42 : (0 <= flow_2)) (PreH43 : (flow_2 <= (100000 * n_pre ))) (PreH44 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH45 : (0 <= qt_2)) (PreH46 : (qt_2 <= n_pre)) (PreH47 : (0 <= h_2)) (PreH48 : (h_2 <= qt_2)) (PreH49 : (h_2 < qt_2)) (PreH50 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h_2 )) (PreH51 : (0 <= (Znth (h_2) (ek_queue_6) (0)))) (PreH52 : ((Znth (h_2) (ek_queue_6) (0)) < n_pre)) ,
  TT && emp 
|--
  “ (PushReady n_pre s_pre ek_base_4 (replace_Znth (y) (x) (ek_parents_7)) ek_queue_8 h x y ) ” 
  &&  “ (qt < n_pre) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_12_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (y: Z) (x: Z) (h: Z) (qt: Z) (flow: Z) (ek_parents_7: (@list Z)) (ek_queue_8: (@list Z)) (PreH1 : ((Znth ((x * n_pre ) + y ) ek_base_4 0) > 0)) (PreH2 : ((Znth y ek_parents_7 0) < 0)) (PreH3 : (y < n_pre)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 1000)) (PreH6 : (0 <= s_pre)) (PreH7 : (s_pre < n_pre)) (PreH8 : (0 <= t_pre)) (PreH9 : (t_pre < n_pre)) (PreH10 : (s_pre <> t_pre)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH15 : (0 <= flow)) (PreH16 : (flow <= (100000 * n_pre ))) (PreH17 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH18 : (0 <= qt)) (PreH19 : (qt <= n_pre)) (PreH20 : (0 <= h)) (PreH21 : (h <= qt)) (PreH22 : (1 <= h)) (PreH23 : (0 <= x)) (PreH24 : (x < n_pre)) (PreH25 : (0 <= (x * n_pre ))) (PreH26 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH27 : (0 <= y)) (PreH28 : (y <= n_pre)) (PreH29 : (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h x y )) (PreH30 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) (PreH31 : (1 <= n_pre)) (PreH32 : (n_pre <= 1000)) (PreH33 : (0 <= s_pre)) (PreH34 : (s_pre < n_pre)) (PreH35 : (0 <= t_pre)) (PreH36 : (t_pre < n_pre)) (PreH37 : (s_pre <> t_pre)) (PreH38 : (0 <= m_pre)) (PreH39 : (m_pre <= INT_MAX)) (PreH40 : (m_pre = (Zlength (us)))) (PreH41 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH42 : (0 <= flow_2)) (PreH43 : (flow_2 <= (100000 * n_pre ))) (PreH44 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH45 : (0 <= qt_2)) (PreH46 : (qt_2 <= n_pre)) (PreH47 : (0 <= h_2)) (PreH48 : (h_2 <= qt_2)) (PreH49 : (h_2 < qt_2)) (PreH50 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h_2 )) (PreH51 : (0 <= (Znth (h_2) (ek_queue_6) (0)))) (PreH52 : ((Znth (h_2) (ek_queue_6) (0)) < n_pre)) ,
  (PushReady n_pre s_pre ek_base_4 (replace_Znth (y) (x) (ek_parents_7)) ek_queue_8 h x y )
.

Definition algoveri_edmond_karp_entail_wit_12_split_goal_2 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (y: Z) (x: Z) (h: Z) (qt: Z) (flow: Z) (ek_parents_7: (@list Z)) (ek_queue_8: (@list Z)) (PreH1 : ((Znth ((x * n_pre ) + y ) ek_base_4 0) > 0)) (PreH2 : ((Znth y ek_parents_7 0) < 0)) (PreH3 : (y < n_pre)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 1000)) (PreH6 : (0 <= s_pre)) (PreH7 : (s_pre < n_pre)) (PreH8 : (0 <= t_pre)) (PreH9 : (t_pre < n_pre)) (PreH10 : (s_pre <> t_pre)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH15 : (0 <= flow)) (PreH16 : (flow <= (100000 * n_pre ))) (PreH17 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH18 : (0 <= qt)) (PreH19 : (qt <= n_pre)) (PreH20 : (0 <= h)) (PreH21 : (h <= qt)) (PreH22 : (1 <= h)) (PreH23 : (0 <= x)) (PreH24 : (x < n_pre)) (PreH25 : (0 <= (x * n_pre ))) (PreH26 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH27 : (0 <= y)) (PreH28 : (y <= n_pre)) (PreH29 : (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h x y )) (PreH30 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) (PreH31 : (1 <= n_pre)) (PreH32 : (n_pre <= 1000)) (PreH33 : (0 <= s_pre)) (PreH34 : (s_pre < n_pre)) (PreH35 : (0 <= t_pre)) (PreH36 : (t_pre < n_pre)) (PreH37 : (s_pre <> t_pre)) (PreH38 : (0 <= m_pre)) (PreH39 : (m_pre <= INT_MAX)) (PreH40 : (m_pre = (Zlength (us)))) (PreH41 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH42 : (0 <= flow_2)) (PreH43 : (flow_2 <= (100000 * n_pre ))) (PreH44 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH45 : (0 <= qt_2)) (PreH46 : (qt_2 <= n_pre)) (PreH47 : (0 <= h_2)) (PreH48 : (h_2 <= qt_2)) (PreH49 : (h_2 < qt_2)) (PreH50 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h_2 )) (PreH51 : (0 <= (Znth (h_2) (ek_queue_6) (0)))) (PreH52 : ((Znth (h_2) (ek_queue_6) (0)) < n_pre)) ,
  (qt < n_pre)
.

Definition algoveri_edmond_karp_entail_wit_13 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5_2: (@list Z)) (ek_queue_6_2: (@list Z)) (flow_3: Z) (qt_3: Z) (h_3: Z) (q: Z) (par: Z) (cap: Z) (ek_parents_7: (@list Z)) (ek_queue_8: (@list Z)) (y: Z) (x: Z) (h_2: Z) (qt_2: Z) (flow_2: Z) (PreH1 : (y >= n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow_2)) (PreH14 : (flow_2 <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH16 : (0 <= qt_2)) (PreH17 : (qt_2 <= n_pre)) (PreH18 : (0 <= h_2)) (PreH19 : (h_2 <= qt_2)) (PreH20 : (1 <= h_2)) (PreH21 : (0 <= x)) (PreH22 : (x < n_pre)) (PreH23 : (0 <= (x * n_pre ))) (PreH24 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH25 : (0 <= y)) (PreH26 : (y <= n_pre)) (PreH27 : (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h_2 x y )) (PreH28 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5_2 ek_queue_6_2 )) (PreH29 : (1 <= n_pre)) (PreH30 : (n_pre <= 1000)) (PreH31 : (0 <= s_pre)) (PreH32 : (s_pre < n_pre)) (PreH33 : (0 <= t_pre)) (PreH34 : (t_pre < n_pre)) (PreH35 : (s_pre <> t_pre)) (PreH36 : (0 <= m_pre)) (PreH37 : (m_pre <= INT_MAX)) (PreH38 : (m_pre = (Zlength (us)))) (PreH39 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH40 : (0 <= flow_3)) (PreH41 : (flow_3 <= (100000 * n_pre ))) (PreH42 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_3 )) (PreH43 : (0 <= qt_3)) (PreH44 : (qt_3 <= n_pre)) (PreH45 : (0 <= h_3)) (PreH46 : (h_3 <= qt_3)) (PreH47 : (h_3 < qt_3)) (PreH48 : (SearchState n_pre s_pre ek_base_4 ek_parents_5_2 ek_queue_6_2 h_3 )) (PreH49 : (0 <= (Znth (h_3) (ek_queue_6_2) (0)))) (PreH50 : ((Znth (h_3) (ek_queue_6_2) (0)) < n_pre)) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_7 )
  **  (IntArray.full q qt_2 ek_queue_8 )
  **  (IntArray.undef_seg q qt_2 n_pre )
|--
  EX (ek_parents_5: (@list Z))  (ek_queue_6: (@list Z))  (flow: Z)  (h: Z)  (qt: Z) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (0 <= qt_2) ” 
  &&  “ (qt_2 <= n_pre) ” 
  &&  “ (0 <= h_2) ” 
  &&  “ (h_2 <= qt_2) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h_2 ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (h = 0) ” 
  &&  “ (qt = 0) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_5 )
  **  (IntArray.full q qt_2 ek_queue_6 )
  **  (IntArray.undef_seg q qt_2 n_pre )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5_2: (@list Z)) (ek_queue_6_2: (@list Z)) (flow_3: Z) (qt_3: Z) (h_3: Z) (ek_parents_7: (@list Z)) (ek_queue_8: (@list Z)) (y: Z) (x: Z) (h_2: Z) (qt_2: Z) (flow_2: Z) (PreH1 : (y >= n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow_2)) (PreH14 : (flow_2 <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH16 : (0 <= qt_2)) (PreH17 : (qt_2 <= n_pre)) (PreH18 : (0 <= h_2)) (PreH19 : (h_2 <= qt_2)) (PreH20 : (1 <= h_2)) (PreH21 : (0 <= x)) (PreH22 : (x < n_pre)) (PreH23 : (0 <= (x * n_pre ))) (PreH24 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH25 : (0 <= y)) (PreH26 : (y <= n_pre)) (PreH27 : (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h_2 x y )) (PreH28 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5_2 ek_queue_6_2 )) (PreH29 : (1 <= n_pre)) (PreH30 : (n_pre <= 1000)) (PreH31 : (0 <= s_pre)) (PreH32 : (s_pre < n_pre)) (PreH33 : (0 <= t_pre)) (PreH34 : (t_pre < n_pre)) (PreH35 : (s_pre <> t_pre)) (PreH36 : (0 <= m_pre)) (PreH37 : (m_pre <= INT_MAX)) (PreH38 : (m_pre = (Zlength (us)))) (PreH39 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH40 : (0 <= flow_3)) (PreH41 : (flow_3 <= (100000 * n_pre ))) (PreH42 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_3 )) (PreH43 : (0 <= qt_3)) (PreH44 : (qt_3 <= n_pre)) (PreH45 : (0 <= h_3)) (PreH46 : (h_3 <= qt_3)) (PreH47 : (h_3 < qt_3)) (PreH48 : (SearchState n_pre s_pre ek_base_4 ek_parents_5_2 ek_queue_6_2 h_3 )) (PreH49 : (0 <= (Znth (h_3) (ek_queue_6_2) (0)))) (PreH50 : ((Znth (h_3) (ek_queue_6_2) (0)) < n_pre)) ,
  TT && emp 
|--
  EX (flow: Z) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= (Zlength (us))) ” 
  &&  “ ((Zlength (us)) <= INT_MAX) ” 
  &&  “ ((Zlength (us)) = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h_2 ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= (Zlength (us))) ” 
  &&  “ ((Zlength (us)) <= INT_MAX) ” 
  &&  “ ((Zlength (us)) = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_14_1 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (x: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (ek_parents_9: (@list Z)) (ek_queue_10: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow_2)) (PreH13 : (flow_2 <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH15 : (0 <= qt_2)) (PreH16 : (qt_2 <= n_pre)) (PreH17 : (0 <= h_2)) (PreH18 : (h_2 <= qt_2)) (PreH19 : (qt_2 < n_pre)) (PreH20 : (1 <= h_2)) (PreH21 : (0 <= x)) (PreH22 : (x < n_pre)) (PreH23 : (0 <= (x * n_pre ))) (PreH24 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (PushReady n_pre s_pre ek_base_4 ek_parents_9 ek_queue_10 h_2 x y )) (PreH28 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) ,
  (IntArray.full q (qt_2 + 1 ) (app (ek_queue_10) ((cons (y) ((@nil Z))))) )
  **  (IntArray.undef_seg q (qt_2 + 1 ) n_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_9 )
|--
  EX (ek_parents_7: (@list Z))  (ek_queue_8: (@list Z))  (flow: Z)  (qt: Z)  (h: Z) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (0 <= (qt_2 + 1 )) ” 
  &&  “ ((qt_2 + 1 ) <= n_pre) ” 
  &&  “ (0 <= h_2) ” 
  &&  “ (h_2 <= (qt_2 + 1 )) ” 
  &&  “ (1 <= h_2) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (x * n_pre )) ” 
  &&  “ (((x * n_pre ) + n_pre ) <= (n_pre * n_pre )) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) <= n_pre) ” 
  &&  “ (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h_2 x (y + 1 ) ) ” 
  &&  “ (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (h < qt) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h ) ” 
  &&  “ (0 <= (Znth (h) (ek_queue_6) (0))) ” 
  &&  “ ((Znth (h) (ek_queue_6) (0)) < n_pre) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_7 )
  **  (IntArray.full q (qt_2 + 1 ) ek_queue_8 )
  **  (IntArray.undef_seg q (qt_2 + 1 ) n_pre )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (x: Z) (y: Z) (ek_parents_9: (@list Z)) (ek_queue_10: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow_2)) (PreH13 : (flow_2 <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH15 : (0 <= qt_2)) (PreH16 : (qt_2 <= n_pre)) (PreH17 : (0 <= h_2)) (PreH18 : (h_2 <= qt_2)) (PreH19 : (qt_2 < n_pre)) (PreH20 : (1 <= h_2)) (PreH21 : (0 <= x)) (PreH22 : (x < n_pre)) (PreH23 : (0 <= (x * n_pre ))) (PreH24 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (PushReady n_pre s_pre ek_base_4 ek_parents_9 ek_queue_10 h_2 x y )) (PreH28 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) ,
  TT && emp 
|--
  EX (flow: Z)  (qt: Z)  (h: Z) ,
  “ (0 <= (qt_2 + 1 )) ” 
  &&  “ ((qt_2 + 1 ) <= n_pre) ” 
  &&  “ (h_2 <= (qt_2 + 1 )) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) <= n_pre) ” 
  &&  “ (RowState n_pre s_pre ek_base_4 ek_parents_9 (app (ek_queue_10) ((cons (y) ((@nil Z))))) h_2 x (y + 1 ) ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (h < qt) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h ) ” 
  &&  “ (0 <= (Znth (h) (ek_queue_6) (0))) ” 
  &&  “ ((Znth (h) (ek_queue_6) (0)) < n_pre) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_14_2 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (q: Z) (par: Z) (cap: Z) (ek_parents_7_2: (@list Z)) (ek_queue_8_2: (@list Z)) (y: Z) (x: Z) (h_2: Z) (qt_2: Z) (flow_2: Z) (PreH1 : ((Znth y ek_parents_7_2 0) >= 0)) (PreH2 : (y < n_pre)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 1000)) (PreH5 : (0 <= s_pre)) (PreH6 : (s_pre < n_pre)) (PreH7 : (0 <= t_pre)) (PreH8 : (t_pre < n_pre)) (PreH9 : (s_pre <> t_pre)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH14 : (0 <= flow_2)) (PreH15 : (flow_2 <= (100000 * n_pre ))) (PreH16 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH17 : (0 <= qt_2)) (PreH18 : (qt_2 <= n_pre)) (PreH19 : (0 <= h_2)) (PreH20 : (h_2 <= qt_2)) (PreH21 : (1 <= h_2)) (PreH22 : (0 <= x)) (PreH23 : (x < n_pre)) (PreH24 : (0 <= (x * n_pre ))) (PreH25 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH26 : (0 <= y)) (PreH27 : (y <= n_pre)) (PreH28 : (RowState n_pre s_pre ek_base_4 ek_parents_7_2 ek_queue_8_2 h_2 x y )) (PreH29 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) (PreH30 : (1 <= n_pre)) (PreH31 : (n_pre <= 1000)) (PreH32 : (0 <= s_pre)) (PreH33 : (s_pre < n_pre)) (PreH34 : (0 <= t_pre)) (PreH35 : (t_pre < n_pre)) (PreH36 : (s_pre <> t_pre)) (PreH37 : (0 <= m_pre)) (PreH38 : (m_pre <= INT_MAX)) (PreH39 : (m_pre = (Zlength (us)))) (PreH40 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH41 : (0 <= flow)) (PreH42 : (flow <= (100000 * n_pre ))) (PreH43 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH44 : (0 <= qt)) (PreH45 : (qt <= n_pre)) (PreH46 : (0 <= h)) (PreH47 : (h <= qt)) (PreH48 : (h < qt)) (PreH49 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH50 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH51 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  (IntArray.full par n_pre ek_parents_7_2 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full q qt_2 ek_queue_8_2 )
  **  (IntArray.undef_seg q qt_2 n_pre )
|--
  EX (ek_parents_7: (@list Z))  (ek_queue_8: (@list Z)) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (0 <= qt_2) ” 
  &&  “ (qt_2 <= n_pre) ” 
  &&  “ (0 <= h_2) ” 
  &&  “ (h_2 <= qt_2) ” 
  &&  “ (1 <= h_2) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (x * n_pre )) ” 
  &&  “ (((x * n_pre ) + n_pre ) <= (n_pre * n_pre )) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) <= n_pre) ” 
  &&  “ (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h_2 x (y + 1 ) ) ” 
  &&  “ (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (h < qt) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h ) ” 
  &&  “ (0 <= (Znth (h) (ek_queue_6) (0))) ” 
  &&  “ ((Znth (h) (ek_queue_6) (0)) < n_pre) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_7 )
  **  (IntArray.full q qt_2 ek_queue_8 )
  **  (IntArray.undef_seg q qt_2 n_pre )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (ek_parents_7_2: (@list Z)) (ek_queue_8_2: (@list Z)) (y: Z) (x: Z) (h_2: Z) (qt_2: Z) (flow_2: Z) (PreH1 : ((Znth y ek_parents_7_2 0) >= 0)) (PreH2 : (y < n_pre)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 1000)) (PreH5 : (0 <= s_pre)) (PreH6 : (s_pre < n_pre)) (PreH7 : (0 <= t_pre)) (PreH8 : (t_pre < n_pre)) (PreH9 : (s_pre <> t_pre)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH14 : (0 <= flow_2)) (PreH15 : (flow_2 <= (100000 * n_pre ))) (PreH16 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH17 : (0 <= qt_2)) (PreH18 : (qt_2 <= n_pre)) (PreH19 : (0 <= h_2)) (PreH20 : (h_2 <= qt_2)) (PreH21 : (1 <= h_2)) (PreH22 : (0 <= x)) (PreH23 : (x < n_pre)) (PreH24 : (0 <= (x * n_pre ))) (PreH25 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH26 : (0 <= y)) (PreH27 : (y <= n_pre)) (PreH28 : (RowState n_pre s_pre ek_base_4 ek_parents_7_2 ek_queue_8_2 h_2 x y )) (PreH29 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) (PreH30 : (1 <= n_pre)) (PreH31 : (n_pre <= 1000)) (PreH32 : (0 <= s_pre)) (PreH33 : (s_pre < n_pre)) (PreH34 : (0 <= t_pre)) (PreH35 : (t_pre < n_pre)) (PreH36 : (s_pre <> t_pre)) (PreH37 : (0 <= m_pre)) (PreH38 : (m_pre <= INT_MAX)) (PreH39 : (m_pre = (Zlength (us)))) (PreH40 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH41 : (0 <= flow)) (PreH42 : (flow <= (100000 * n_pre ))) (PreH43 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH44 : (0 <= qt)) (PreH45 : (qt <= n_pre)) (PreH46 : (0 <= h)) (PreH47 : (h <= qt)) (PreH48 : (h < qt)) (PreH49 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH50 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH51 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  TT && emp 
|--
  “ (RowState n_pre s_pre ek_base_4 ek_parents_7_2 ek_queue_8_2 h_2 x (y + 1 ) ) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_14_2_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (ek_parents_7_2: (@list Z)) (ek_queue_8_2: (@list Z)) (y: Z) (x: Z) (h_2: Z) (qt_2: Z) (flow_2: Z) (PreH1 : ((Znth y ek_parents_7_2 0) >= 0)) (PreH2 : (y < n_pre)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 1000)) (PreH5 : (0 <= s_pre)) (PreH6 : (s_pre < n_pre)) (PreH7 : (0 <= t_pre)) (PreH8 : (t_pre < n_pre)) (PreH9 : (s_pre <> t_pre)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH14 : (0 <= flow_2)) (PreH15 : (flow_2 <= (100000 * n_pre ))) (PreH16 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH17 : (0 <= qt_2)) (PreH18 : (qt_2 <= n_pre)) (PreH19 : (0 <= h_2)) (PreH20 : (h_2 <= qt_2)) (PreH21 : (1 <= h_2)) (PreH22 : (0 <= x)) (PreH23 : (x < n_pre)) (PreH24 : (0 <= (x * n_pre ))) (PreH25 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH26 : (0 <= y)) (PreH27 : (y <= n_pre)) (PreH28 : (RowState n_pre s_pre ek_base_4 ek_parents_7_2 ek_queue_8_2 h_2 x y )) (PreH29 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) (PreH30 : (1 <= n_pre)) (PreH31 : (n_pre <= 1000)) (PreH32 : (0 <= s_pre)) (PreH33 : (s_pre < n_pre)) (PreH34 : (0 <= t_pre)) (PreH35 : (t_pre < n_pre)) (PreH36 : (s_pre <> t_pre)) (PreH37 : (0 <= m_pre)) (PreH38 : (m_pre <= INT_MAX)) (PreH39 : (m_pre = (Zlength (us)))) (PreH40 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH41 : (0 <= flow)) (PreH42 : (flow <= (100000 * n_pre ))) (PreH43 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH44 : (0 <= qt)) (PreH45 : (qt <= n_pre)) (PreH46 : (0 <= h)) (PreH47 : (h <= qt)) (PreH48 : (h < qt)) (PreH49 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH50 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH51 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  (RowState n_pre s_pre ek_base_4 ek_parents_7_2 ek_queue_8_2 h_2 x (y + 1 ) )
.

Definition algoveri_edmond_karp_entail_wit_14_3 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (q: Z) (par: Z) (cap: Z) (ek_parents_7_2: (@list Z)) (ek_queue_8_2: (@list Z)) (y: Z) (x: Z) (h_2: Z) (qt_2: Z) (flow_2: Z) (PreH1 : ((Znth ((x * n_pre ) + y ) ek_base_4 0) <= 0)) (PreH2 : ((Znth y ek_parents_7_2 0) < 0)) (PreH3 : (y < n_pre)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 1000)) (PreH6 : (0 <= s_pre)) (PreH7 : (s_pre < n_pre)) (PreH8 : (0 <= t_pre)) (PreH9 : (t_pre < n_pre)) (PreH10 : (s_pre <> t_pre)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH15 : (0 <= flow_2)) (PreH16 : (flow_2 <= (100000 * n_pre ))) (PreH17 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH18 : (0 <= qt_2)) (PreH19 : (qt_2 <= n_pre)) (PreH20 : (0 <= h_2)) (PreH21 : (h_2 <= qt_2)) (PreH22 : (1 <= h_2)) (PreH23 : (0 <= x)) (PreH24 : (x < n_pre)) (PreH25 : (0 <= (x * n_pre ))) (PreH26 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH27 : (0 <= y)) (PreH28 : (y <= n_pre)) (PreH29 : (RowState n_pre s_pre ek_base_4 ek_parents_7_2 ek_queue_8_2 h_2 x y )) (PreH30 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) (PreH31 : (1 <= n_pre)) (PreH32 : (n_pre <= 1000)) (PreH33 : (0 <= s_pre)) (PreH34 : (s_pre < n_pre)) (PreH35 : (0 <= t_pre)) (PreH36 : (t_pre < n_pre)) (PreH37 : (s_pre <> t_pre)) (PreH38 : (0 <= m_pre)) (PreH39 : (m_pre <= INT_MAX)) (PreH40 : (m_pre = (Zlength (us)))) (PreH41 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH42 : (0 <= flow)) (PreH43 : (flow <= (100000 * n_pre ))) (PreH44 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH45 : (0 <= qt)) (PreH46 : (qt <= n_pre)) (PreH47 : (0 <= h)) (PreH48 : (h <= qt)) (PreH49 : (h < qt)) (PreH50 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH51 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH52 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_7_2 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt_2 ek_queue_8_2 )
  **  (IntArray.undef_seg q qt_2 n_pre )
|--
  EX (ek_parents_7: (@list Z))  (ek_queue_8: (@list Z)) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (0 <= qt_2) ” 
  &&  “ (qt_2 <= n_pre) ” 
  &&  “ (0 <= h_2) ” 
  &&  “ (h_2 <= qt_2) ” 
  &&  “ (1 <= h_2) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (x * n_pre )) ” 
  &&  “ (((x * n_pre ) + n_pre ) <= (n_pre * n_pre )) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) <= n_pre) ” 
  &&  “ (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h_2 x (y + 1 ) ) ” 
  &&  “ (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (h < qt) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h ) ” 
  &&  “ (0 <= (Znth (h) (ek_queue_6) (0))) ” 
  &&  “ ((Znth (h) (ek_queue_6) (0)) < n_pre) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_7 )
  **  (IntArray.full q qt_2 ek_queue_8 )
  **  (IntArray.undef_seg q qt_2 n_pre )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (ek_parents_7_2: (@list Z)) (ek_queue_8_2: (@list Z)) (y: Z) (x: Z) (h_2: Z) (qt_2: Z) (flow_2: Z) (PreH1 : ((Znth ((x * n_pre ) + y ) ek_base_4 0) <= 0)) (PreH2 : ((Znth y ek_parents_7_2 0) < 0)) (PreH3 : (y < n_pre)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 1000)) (PreH6 : (0 <= s_pre)) (PreH7 : (s_pre < n_pre)) (PreH8 : (0 <= t_pre)) (PreH9 : (t_pre < n_pre)) (PreH10 : (s_pre <> t_pre)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH15 : (0 <= flow_2)) (PreH16 : (flow_2 <= (100000 * n_pre ))) (PreH17 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH18 : (0 <= qt_2)) (PreH19 : (qt_2 <= n_pre)) (PreH20 : (0 <= h_2)) (PreH21 : (h_2 <= qt_2)) (PreH22 : (1 <= h_2)) (PreH23 : (0 <= x)) (PreH24 : (x < n_pre)) (PreH25 : (0 <= (x * n_pre ))) (PreH26 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH27 : (0 <= y)) (PreH28 : (y <= n_pre)) (PreH29 : (RowState n_pre s_pre ek_base_4 ek_parents_7_2 ek_queue_8_2 h_2 x y )) (PreH30 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) (PreH31 : (1 <= n_pre)) (PreH32 : (n_pre <= 1000)) (PreH33 : (0 <= s_pre)) (PreH34 : (s_pre < n_pre)) (PreH35 : (0 <= t_pre)) (PreH36 : (t_pre < n_pre)) (PreH37 : (s_pre <> t_pre)) (PreH38 : (0 <= m_pre)) (PreH39 : (m_pre <= INT_MAX)) (PreH40 : (m_pre = (Zlength (us)))) (PreH41 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH42 : (0 <= flow)) (PreH43 : (flow <= (100000 * n_pre ))) (PreH44 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH45 : (0 <= qt)) (PreH46 : (qt <= n_pre)) (PreH47 : (0 <= h)) (PreH48 : (h <= qt)) (PreH49 : (h < qt)) (PreH50 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH51 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH52 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  TT && emp 
|--
  “ (RowState n_pre s_pre ek_base_4 ek_parents_7_2 ek_queue_8_2 h_2 x (y + 1 ) ) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_14_3_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (ek_parents_7_2: (@list Z)) (ek_queue_8_2: (@list Z)) (y: Z) (x: Z) (h_2: Z) (qt_2: Z) (flow_2: Z) (PreH1 : ((Znth ((x * n_pre ) + y ) ek_base_4 0) <= 0)) (PreH2 : ((Znth y ek_parents_7_2 0) < 0)) (PreH3 : (y < n_pre)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 1000)) (PreH6 : (0 <= s_pre)) (PreH7 : (s_pre < n_pre)) (PreH8 : (0 <= t_pre)) (PreH9 : (t_pre < n_pre)) (PreH10 : (s_pre <> t_pre)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH15 : (0 <= flow_2)) (PreH16 : (flow_2 <= (100000 * n_pre ))) (PreH17 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH18 : (0 <= qt_2)) (PreH19 : (qt_2 <= n_pre)) (PreH20 : (0 <= h_2)) (PreH21 : (h_2 <= qt_2)) (PreH22 : (1 <= h_2)) (PreH23 : (0 <= x)) (PreH24 : (x < n_pre)) (PreH25 : (0 <= (x * n_pre ))) (PreH26 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH27 : (0 <= y)) (PreH28 : (y <= n_pre)) (PreH29 : (RowState n_pre s_pre ek_base_4 ek_parents_7_2 ek_queue_8_2 h_2 x y )) (PreH30 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) (PreH31 : (1 <= n_pre)) (PreH32 : (n_pre <= 1000)) (PreH33 : (0 <= s_pre)) (PreH34 : (s_pre < n_pre)) (PreH35 : (0 <= t_pre)) (PreH36 : (t_pre < n_pre)) (PreH37 : (s_pre <> t_pre)) (PreH38 : (0 <= m_pre)) (PreH39 : (m_pre <= INT_MAX)) (PreH40 : (m_pre = (Zlength (us)))) (PreH41 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH42 : (0 <= flow)) (PreH43 : (flow <= (100000 * n_pre ))) (PreH44 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH45 : (0 <= qt)) (PreH46 : (qt <= n_pre)) (PreH47 : (0 <= h)) (PreH48 : (h <= qt)) (PreH49 : (h < qt)) (PreH50 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH51 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH52 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  (RowState n_pre s_pre ek_base_4 ek_parents_7_2 ek_queue_8_2 h_2 x (y + 1 ) )
.

Definition algoveri_edmond_karp_entail_wit_15_1 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (h_2: Z) (qt_2: Z) (q: Z) (par: Z) (cap: Z) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (h: Z) (qt: Z) (flow: Z) (PreH1 : (h >= qt)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH21 : (1 <= n_pre)) (PreH22 : (n_pre <= 1000)) (PreH23 : (0 <= s_pre)) (PreH24 : (s_pre < n_pre)) (PreH25 : (0 <= t_pre)) (PreH26 : (t_pre < n_pre)) (PreH27 : (s_pre <> t_pre)) (PreH28 : (0 <= m_pre)) (PreH29 : (m_pre <= INT_MAX)) (PreH30 : (m_pre = (Zlength (us)))) (PreH31 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH32 : (0 <= flow_2)) (PreH33 : (flow_2 <= (100000 * n_pre ))) (PreH34 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH35 : (h_2 = 0)) (PreH36 : (qt_2 = 0)) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_5 )
  **  (IntArray.full q qt ek_queue_6 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  (EX (ek_parents_11: (@list Z))  (ek_queue_12: (@list Z)) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h ) ” 
  &&  “ (h = qt) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre ))
  ||
  (EX (ek_parents_11: (@list Z))  (ek_queue_12: (@list Z)) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h ) ” 
  &&  “ (0 <= (Znth (t_pre) (ek_parents_11) ((-1)))) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre ))
.

Definition algoveri_edmond_karp_entail_wit_15_2 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (h_2: Z) (qt_2: Z) (q: Z) (par: Z) (cap: Z) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (h: Z) (qt: Z) (flow: Z) (PreH1 : ((Znth t_pre ek_parents_5 0) >= 0)) (PreH2 : (h < qt)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 1000)) (PreH5 : (0 <= s_pre)) (PreH6 : (s_pre < n_pre)) (PreH7 : (0 <= t_pre)) (PreH8 : (t_pre < n_pre)) (PreH9 : (s_pre <> t_pre)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH14 : (0 <= flow)) (PreH15 : (flow <= (100000 * n_pre ))) (PreH16 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH17 : (0 <= qt)) (PreH18 : (qt <= n_pre)) (PreH19 : (0 <= h)) (PreH20 : (h <= qt)) (PreH21 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH22 : (1 <= n_pre)) (PreH23 : (n_pre <= 1000)) (PreH24 : (0 <= s_pre)) (PreH25 : (s_pre < n_pre)) (PreH26 : (0 <= t_pre)) (PreH27 : (t_pre < n_pre)) (PreH28 : (s_pre <> t_pre)) (PreH29 : (0 <= m_pre)) (PreH30 : (m_pre <= INT_MAX)) (PreH31 : (m_pre = (Zlength (us)))) (PreH32 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH33 : (0 <= flow_2)) (PreH34 : (flow_2 <= (100000 * n_pre ))) (PreH35 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH36 : (h_2 = 0)) (PreH37 : (qt_2 = 0)) ,
  (IntArray.full par n_pre ek_parents_5 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full q qt ek_queue_6 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  EX (ek_parents_11: (@list Z))  (ek_queue_12: (@list Z)) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h ) ” 
  &&  “ (0 <= (Znth (t_pre) (ek_parents_11) ((-1)))) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
.

Definition algoveri_edmond_karp_entail_wit_16 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow: Z) (qt: Z) (h: Z) (cap: Z) (par: Z) (q: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (PreH1 : ((Znth t_pre ek_parents_11 0) < 0)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h )) (PreH21 : (h = qt)) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (Answer n_pre s_pre t_pre us vs cs flow ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Freeable cap (n_pre * n_pre ) 8 )
  **  (Freeable par n_pre 4 )
  **  (Freeable q n_pre 4 )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow: Z) (qt: Z) (h: Z) (cap: Z) (par: Z) (q: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (PreH1 : ((Znth t_pre ek_parents_11 0) < 0)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h )) (PreH21 : (h = qt)) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (Answer n_pre s_pre t_pre us vs cs flow ) ”
  &&  (Freeable cap (n_pre * n_pre ) 8 )
  **  (Freeable par n_pre 4 )
  **  (Freeable q n_pre 4 )
).

Definition algoveri_edmond_karp_entail_wit_16_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow: Z) (qt: Z) (h: Z) (cap: Z) (par: Z) (q: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (PreH1 : ((Znth t_pre ek_parents_11 0) < 0)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h )) (PreH21 : (h = qt)) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (Answer n_pre s_pre t_pre us vs cs flow ) ”
.

Definition algoveri_edmond_karp_entail_wit_16_split_goal_spatial := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow: Z) (qt: Z) (h: Z) (cap: Z) (par: Z) (q: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (PreH1 : ((Znth t_pre ek_parents_11 0) < 0)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h )) (PreH21 : (h = qt)) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  (Freeable cap (n_pre * n_pre ) 8 )
  **  (Freeable par n_pre 4 )
  **  (Freeable q n_pre 4 )
.

Definition algoveri_edmond_karp_entail_wit_17_1 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow: Z) (qt: Z) (h: Z) (cap: Z) (par: Z) (q: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (PreH1 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h )) (PreH21 : (h = qt)) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  (“ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ ((-1) <= INT64_MAX) ” 
  &&  “ (INT64_MAX <= INT64_MAX) ” 
  &&  “ (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 t_pre INT64_MAX ) ” 
  &&  “ ((Znth t_pre ek_parents_11 0) >= 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h ) ” 
  &&  “ (h = qt) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre ))
  ||
  (EX (flow_2: Z)  (qt_2: Z)  (h_2: Z) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ ((-1) <= INT64_MAX) ” 
  &&  “ (INT64_MAX <= INT64_MAX) ” 
  &&  “ (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 t_pre INT64_MAX ) ” 
  &&  “ ((Znth t_pre ek_parents_11 0) >= 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (0 <= qt_2) ” 
  &&  “ (qt_2 <= n_pre) ” 
  &&  “ (0 <= h_2) ” 
  &&  “ (h_2 <= qt_2) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 ) ” 
  &&  “ (0 <= (Znth (t_pre) (ek_parents_11) ((-1)))) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre ))
.

Definition algoveri_edmond_karp_entail_wit_17_2 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (cap: Z) (par: Z) (q: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (PreH1 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow_2)) (PreH14 : (flow_2 <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH16 : (0 <= qt_2)) (PreH17 : (qt_2 <= n_pre)) (PreH18 : (0 <= h_2)) (PreH19 : (h_2 <= qt_2)) (PreH20 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH21 : (0 <= (Znth (t_pre) (ek_parents_11) ((-1))))) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full q qt_2 ek_queue_12 )
  **  (IntArray.undef_seg q qt_2 n_pre )
|--
  (EX (flow: Z)  (qt: Z)  (h: Z) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (0 <= qt_2) ” 
  &&  “ (qt_2 <= n_pre) ” 
  &&  “ (0 <= h_2) ” 
  &&  “ (h_2 <= qt_2) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ ((-1) <= INT64_MAX) ” 
  &&  “ (INT64_MAX <= INT64_MAX) ” 
  &&  “ (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 t_pre INT64_MAX ) ” 
  &&  “ ((Znth t_pre ek_parents_11 0) >= 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h ) ” 
  &&  “ (h = qt) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt_2 ek_queue_12 )
  **  (IntArray.undef_seg q qt_2 n_pre ))
  ||
  (“ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (0 <= qt_2) ” 
  &&  “ (qt_2 <= n_pre) ” 
  &&  “ (0 <= h_2) ” 
  &&  “ (h_2 <= qt_2) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ ((-1) <= INT64_MAX) ” 
  &&  “ (INT64_MAX <= INT64_MAX) ” 
  &&  “ (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 t_pre INT64_MAX ) ” 
  &&  “ ((Znth t_pre ek_parents_11 0) >= 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (0 <= qt_2) ” 
  &&  “ (qt_2 <= n_pre) ” 
  &&  “ (0 <= h_2) ” 
  &&  “ (h_2 <= qt_2) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 ) ” 
  &&  “ (0 <= (Znth (t_pre) (ek_parents_11) ((-1)))) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt_2 ek_queue_12 )
  **  (IntArray.undef_seg q qt_2 n_pre ))
.

Definition algoveri_edmond_karp_entail_wit_18_1 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (q: Z) (par: Z) (cap: Z) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (h_2 = qt_2)) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ ((-1) <= aug) ” 
  &&  “ (aug <= INT64_MAX) ” 
  &&  “ (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (0 <= (Znth (y) (ek_parents_11) ((-1)))) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) < n_pre) ” 
  &&  “ (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y )) ” 
  &&  “ ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ (y <> s_pre) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (h_2 = qt_2)) ,
  TT && emp 
|--
  “ ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y )) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) < n_pre) ” 
  &&  “ (0 <= (Znth (y) (ek_parents_11) ((-1)))) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_18_1_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (h_2 = qt_2)) ,
  ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))
.

Definition algoveri_edmond_karp_entail_wit_18_1_split_goal_2 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (h_2 = qt_2)) ,
  (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))
.

Definition algoveri_edmond_karp_entail_wit_18_1_split_goal_3 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (h_2 = qt_2)) ,
  ((Znth (y) (ek_parents_11) ((-1))) < n_pre)
.

Definition algoveri_edmond_karp_entail_wit_18_1_split_goal_4 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (h_2 = qt_2)) ,
  (0 <= (Znth (y) (ek_parents_11) ((-1))))
.

Definition algoveri_edmond_karp_entail_wit_18_2 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (q: Z) (par: Z) (cap: Z) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (0 <= (Znth (t_pre) (ek_parents_11) ((-1))))) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ ((-1) <= aug) ” 
  &&  “ (aug <= INT64_MAX) ” 
  &&  “ (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (0 <= (Znth (y) (ek_parents_11) ((-1)))) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) < n_pre) ” 
  &&  “ (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y )) ” 
  &&  “ ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ (y <> s_pre) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (0 <= (Znth (t_pre) (ek_parents_11) ((-1))))) ,
  TT && emp 
|--
  “ ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y )) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) < n_pre) ” 
  &&  “ (0 <= (Znth (y) (ek_parents_11) ((-1)))) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_18_2_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (0 <= (Znth (t_pre) (ek_parents_11) ((-1))))) ,
  ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))
.

Definition algoveri_edmond_karp_entail_wit_18_2_split_goal_2 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (0 <= (Znth (t_pre) (ek_parents_11) ((-1))))) ,
  (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))
.

Definition algoveri_edmond_karp_entail_wit_18_2_split_goal_3 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (0 <= (Znth (t_pre) (ek_parents_11) ((-1))))) ,
  ((Znth (y) (ek_parents_11) ((-1))) < n_pre)
.

Definition algoveri_edmond_karp_entail_wit_18_2_split_goal_4 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (0 <= (Znth (t_pre) (ek_parents_11) ((-1))))) ,
  (0 <= (Znth (y) (ek_parents_11) ((-1))))
.

Definition algoveri_edmond_karp_entail_wit_19_1 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (q: Z) (par: Z) (cap: Z) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y = s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (h_2 = qt_2)) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (1 <= aug) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y = s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (h_2 = qt_2)) ,
  TT && emp 
|--
  “ (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug ) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (1 <= aug) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_19_1_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y = s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (h_2 = qt_2)) ,
  (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )
.

Definition algoveri_edmond_karp_entail_wit_19_1_split_goal_2 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y = s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (h_2 = qt_2)) ,
  (aug <= 200000)
.

Definition algoveri_edmond_karp_entail_wit_19_1_split_goal_3 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y = s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (h_2 = qt_2)) ,
  (1 <= aug)
.

Definition algoveri_edmond_karp_entail_wit_19_2 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (q: Z) (par: Z) (cap: Z) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y = s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (0 <= (Znth (t_pre) (ek_parents_11) ((-1))))) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (1 <= aug) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y = s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (0 <= (Znth (t_pre) (ek_parents_11) ((-1))))) ,
  TT && emp 
|--
  “ (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug ) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (1 <= aug) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_19_2_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y = s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (0 <= (Znth (t_pre) (ek_parents_11) ((-1))))) ,
  (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )
.

Definition algoveri_edmond_karp_entail_wit_19_2_split_goal_2 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y = s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (0 <= (Znth (t_pre) (ek_parents_11) ((-1))))) ,
  (aug <= 200000)
.

Definition algoveri_edmond_karp_entail_wit_19_2_split_goal_3 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y = s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : ((-1) <= aug)) (PreH23 : (aug <= INT64_MAX)) (PreH24 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH25 : ((Znth t_pre ek_parents_11 0) >= 0)) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 )) (PreH45 : (0 <= (Znth (t_pre) (ek_parents_11) ((-1))))) ,
  (1 <= aug)
.

Definition algoveri_edmond_karp_entail_wit_20_1 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : ((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_base_4 0) < aug)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow_2)) (PreH14 : (flow_2 <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH16 : (0 <= qt_2)) (PreH17 : (qt_2 <= n_pre)) (PreH18 : (0 <= h_2)) (PreH19 : (h_2 <= qt_2)) (PreH20 : ((-1) <= aug)) (PreH21 : (aug <= INT64_MAX)) (PreH22 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH23 : (0 <= y)) (PreH24 : (y < n_pre)) (PreH25 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH26 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH27 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH28 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : (y <> s_pre)) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt_2 ek_queue_12 )
  **  (IntArray.undef_seg q qt_2 n_pre )
|--
  (EX (flow: Z)  (qt: Z)  (h: Z) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (0 <= qt_2) ” 
  &&  “ (qt_2 <= n_pre) ” 
  &&  “ (0 <= h_2) ” 
  &&  “ (h_2 <= qt_2) ” 
  &&  “ (0 <= (Znth y ek_parents_11 0)) ” 
  &&  “ ((Znth y ek_parents_11 0) < n_pre) ” 
  &&  “ ((-1) <= (Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_base_4 0)) ” 
  &&  “ ((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_base_4 0) <= INT64_MAX) ” 
  &&  “ (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 (Znth y ek_parents_11 0) (Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_base_4 0) ) ” 
  &&  “ ((Znth t_pre ek_parents_11 0) >= 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h ) ” 
  &&  “ (h = qt) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt_2 ek_queue_12 )
  **  (IntArray.undef_seg q qt_2 n_pre ))
  ||
  (EX (flow_3: Z)  (qt_3: Z)  (h_3: Z) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (0 <= qt_2) ” 
  &&  “ (qt_2 <= n_pre) ” 
  &&  “ (0 <= h_2) ” 
  &&  “ (h_2 <= qt_2) ” 
  &&  “ (0 <= (Znth y ek_parents_11 0)) ” 
  &&  “ ((Znth y ek_parents_11 0) < n_pre) ” 
  &&  “ ((-1) <= (Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_base_4 0)) ” 
  &&  “ ((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_base_4 0) <= INT64_MAX) ” 
  &&  “ (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 (Znth y ek_parents_11 0) (Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_base_4 0) ) ” 
  &&  “ ((Znth t_pre ek_parents_11 0) >= 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_3) ” 
  &&  “ (flow_3 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_3 ) ” 
  &&  “ (0 <= qt_3) ” 
  &&  “ (qt_3 <= n_pre) ” 
  &&  “ (0 <= h_3) ” 
  &&  “ (h_3 <= qt_3) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_3 ) ” 
  &&  “ (0 <= (Znth (t_pre) (ek_parents_11) ((-1)))) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt_2 ek_queue_12 )
  **  (IntArray.undef_seg q qt_2 n_pre ))
.

Definition algoveri_edmond_karp_entail_wit_20_2 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : ((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_base_4 0) >= aug)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow_2)) (PreH14 : (flow_2 <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH16 : (0 <= qt_2)) (PreH17 : (qt_2 <= n_pre)) (PreH18 : (0 <= h_2)) (PreH19 : (h_2 <= qt_2)) (PreH20 : ((-1) <= aug)) (PreH21 : (aug <= INT64_MAX)) (PreH22 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH23 : (0 <= y)) (PreH24 : (y < n_pre)) (PreH25 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH26 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH27 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH28 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : (y <> s_pre)) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt_2 ek_queue_12 )
  **  (IntArray.undef_seg q qt_2 n_pre )
|--
  (EX (flow: Z)  (qt: Z)  (h: Z) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (0 <= qt_2) ” 
  &&  “ (qt_2 <= n_pre) ” 
  &&  “ (0 <= h_2) ” 
  &&  “ (h_2 <= qt_2) ” 
  &&  “ (0 <= (Znth y ek_parents_11 0)) ” 
  &&  “ ((Znth y ek_parents_11 0) < n_pre) ” 
  &&  “ ((-1) <= aug) ” 
  &&  “ (aug <= INT64_MAX) ” 
  &&  “ (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 (Znth y ek_parents_11 0) aug ) ” 
  &&  “ ((Znth t_pre ek_parents_11 0) >= 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h ) ” 
  &&  “ (h = qt) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt_2 ek_queue_12 )
  **  (IntArray.undef_seg q qt_2 n_pre ))
  ||
  (EX (flow_3: Z)  (qt_3: Z)  (h_3: Z) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (0 <= qt_2) ” 
  &&  “ (qt_2 <= n_pre) ” 
  &&  “ (0 <= h_2) ” 
  &&  “ (h_2 <= qt_2) ” 
  &&  “ (0 <= (Znth y ek_parents_11 0)) ” 
  &&  “ ((Znth y ek_parents_11 0) < n_pre) ” 
  &&  “ ((-1) <= aug) ” 
  &&  “ (aug <= INT64_MAX) ” 
  &&  “ (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 (Znth y ek_parents_11 0) aug ) ” 
  &&  “ ((Znth t_pre ek_parents_11 0) >= 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_3) ” 
  &&  “ (flow_3 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_3 ) ” 
  &&  “ (0 <= qt_3) ” 
  &&  “ (qt_3 <= n_pre) ” 
  &&  “ (0 <= h_3) ” 
  &&  “ (h_3 <= qt_3) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h_3 ) ” 
  &&  “ (0 <= (Znth (t_pre) (ek_parents_11) ((-1)))) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt_2 ek_queue_12 )
  **  (IntArray.undef_seg q qt_2 n_pre ))
.

Definition algoveri_edmond_karp_entail_wit_21 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  EX (ek_current_13: (@list Z)) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (1 <= aug) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 t_pre ) ” 
  &&  “ (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (1 <= aug) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_13 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) ,
  TT && emp 
|--
  “ (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_base_4 t_pre ) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_21_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) ,
  (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_base_4 t_pre )
.

Definition algoveri_edmond_karp_entail_wit_22 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (aug_2: Z) (q: Z) (par: Z) (cap: Z) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (ek_current_13: (@list Z)) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (1 <= aug)) (PreH23 : (aug <= 200000)) (PreH24 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH25 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (1 <= aug_2)) (PreH45 : (aug_2 <= 200000)) (PreH46 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug_2 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_13 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (1 <= aug) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (0 <= (Znth (y) (ek_parents_11) ((-1)))) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) < n_pre) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) <> y) ” 
  &&  “ (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y )) ” 
  &&  “ ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) )) ” 
  &&  “ (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre )) ” 
  &&  “ (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y ) ” 
  &&  “ (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug ) ” 
  &&  “ (y <> s_pre) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_13 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (aug_2: Z) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (ek_current_13: (@list Z)) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (1 <= aug)) (PreH23 : (aug <= 200000)) (PreH24 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH25 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (1 <= aug_2)) (PreH45 : (aug_2 <= 200000)) (PreH46 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug_2 )) ,
  TT && emp 
|--
  “ (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre )) ” 
  &&  “ (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) )) ” 
  &&  “ ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y )) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) <> y) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) < n_pre) ” 
  &&  “ (0 <= (Znth (y) (ek_parents_11) ((-1)))) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_22_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (aug_2: Z) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (ek_current_13: (@list Z)) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (1 <= aug)) (PreH23 : (aug <= 200000)) (PreH24 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH25 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (1 <= aug_2)) (PreH45 : (aug_2 <= 200000)) (PreH46 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug_2 )) ,
  (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))
.

Definition algoveri_edmond_karp_entail_wit_22_split_goal_2 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (aug_2: Z) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (ek_current_13: (@list Z)) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (1 <= aug)) (PreH23 : (aug <= 200000)) (PreH24 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH25 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (1 <= aug_2)) (PreH45 : (aug_2 <= 200000)) (PreH46 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug_2 )) ,
  (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))
.

Definition algoveri_edmond_karp_entail_wit_22_split_goal_3 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (aug_2: Z) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (ek_current_13: (@list Z)) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (1 <= aug)) (PreH23 : (aug <= 200000)) (PreH24 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH25 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (1 <= aug_2)) (PreH45 : (aug_2 <= 200000)) (PreH46 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug_2 )) ,
  ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))
.

Definition algoveri_edmond_karp_entail_wit_22_split_goal_4 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (aug_2: Z) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (ek_current_13: (@list Z)) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (1 <= aug)) (PreH23 : (aug <= 200000)) (PreH24 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH25 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (1 <= aug_2)) (PreH45 : (aug_2 <= 200000)) (PreH46 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug_2 )) ,
  (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))
.

Definition algoveri_edmond_karp_entail_wit_22_split_goal_5 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (aug_2: Z) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (ek_current_13: (@list Z)) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (1 <= aug)) (PreH23 : (aug <= 200000)) (PreH24 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH25 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (1 <= aug_2)) (PreH45 : (aug_2 <= 200000)) (PreH46 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug_2 )) ,
  ((Znth (y) (ek_parents_11) ((-1))) <> y)
.

Definition algoveri_edmond_karp_entail_wit_22_split_goal_6 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (aug_2: Z) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (ek_current_13: (@list Z)) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (1 <= aug)) (PreH23 : (aug <= 200000)) (PreH24 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH25 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (1 <= aug_2)) (PreH45 : (aug_2 <= 200000)) (PreH46 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug_2 )) ,
  ((Znth (y) (ek_parents_11) ((-1))) < n_pre)
.

Definition algoveri_edmond_karp_entail_wit_22_split_goal_7 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (aug_2: Z) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (ek_current_13: (@list Z)) (PreH1 : (y <> s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (1 <= aug)) (PreH23 : (aug <= 200000)) (PreH24 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH25 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (1 <= aug_2)) (PreH45 : (aug_2 <= 200000)) (PreH46 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug_2 )) ,
  (0 <= (Znth (y) (ek_parents_11) ((-1))))
.

Definition algoveri_edmond_karp_entail_wit_23 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (ek_current_13: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH24 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) <> y)) (PreH26 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH27 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH28 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH29 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH30 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH31 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH32 : (y <> s_pre)) ,
  (Int64Array.full cap (n_pre * n_pre ) (replace_Znth ((((Znth y ek_parents_11 0) * n_pre ) + y )) (((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_current_13 0) - aug )) (ek_current_13)) )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  EX (ek_current_14: (@list Z)) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (1 <= aug) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (HalfState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_14 y ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (0 <= (Znth (y) (ek_parents_11) ((-1)))) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) < n_pre) ” 
  &&  “ (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) )) ” 
  &&  “ (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre )) ” 
  &&  “ (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug ) ” 
  &&  “ (y <> s_pre) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_14 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (ek_current_13: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH24 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) <> y)) (PreH26 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH27 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH28 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH29 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH30 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH31 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH32 : (y <> s_pre)) ,
  TT && emp 
|--
  “ (HalfState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug (replace_Znth ((((Znth y ek_parents_11 0) * n_pre ) + y )) (((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_current_13 0) - aug )) (ek_current_13)) y ) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_23_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (ek_current_13: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH24 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) <> y)) (PreH26 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH27 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH28 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH29 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH30 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH31 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH32 : (y <> s_pre)) ,
  (HalfState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug (replace_Znth ((((Znth y ek_parents_11 0) * n_pre ) + y )) (((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_current_13 0) - aug )) (ek_current_13)) y )
.

Definition algoveri_edmond_karp_entail_wit_24 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (aug_2: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (ek_current_14: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow_2)) (PreH13 : (flow_2 <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH15 : (0 <= qt_2)) (PreH16 : (qt_2 <= n_pre)) (PreH17 : (0 <= h_2)) (PreH18 : (h_2 <= qt_2)) (PreH19 : (1 <= aug_2)) (PreH20 : (aug_2 <= 200000)) (PreH21 : (HalfState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow_2 aug_2 ek_current_14 y )) (PreH22 : (0 <= y)) (PreH23 : (y < n_pre)) (PreH24 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH26 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH27 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH28 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug_2 )) (PreH29 : (y <> s_pre)) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  (Int64Array.full cap (n_pre * n_pre ) (replace_Znth (((y * n_pre ) + (Znth y ek_parents_11 0) )) (((Znth ((y * n_pre ) + (Znth y ek_parents_11 0) ) ek_current_14 0) + aug_2 )) (ek_current_14)) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt_2 ek_queue_12 )
  **  (IntArray.undef_seg q qt_2 n_pre )
|--
  EX (ek_current_13: (@list Z))  (aug: Z)  (h: Z)  (qt: Z)  (flow: Z) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (0 <= qt_2) ” 
  &&  “ (qt_2 <= n_pre) ” 
  &&  “ (0 <= h_2) ” 
  &&  “ (h_2 <= qt_2) ” 
  &&  “ (0 <= (Znth y ek_parents_11 0)) ” 
  &&  “ ((Znth y ek_parents_11 0) < n_pre) ” 
  &&  “ (1 <= aug_2) ” 
  &&  “ (aug_2 <= 200000) ” 
  &&  “ (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow_2 aug_2 ek_current_13 (Znth y ek_parents_11 0) ) ” 
  &&  “ (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug_2 ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (1 <= aug) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_13 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt_2 ek_queue_12 )
  **  (IntArray.undef_seg q qt_2 n_pre )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (aug_2: Z) (y: Z) (ek_current_14: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow_2)) (PreH13 : (flow_2 <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH15 : (0 <= qt_2)) (PreH16 : (qt_2 <= n_pre)) (PreH17 : (0 <= h_2)) (PreH18 : (h_2 <= qt_2)) (PreH19 : (1 <= aug_2)) (PreH20 : (aug_2 <= 200000)) (PreH21 : (HalfState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow_2 aug_2 ek_current_14 y )) (PreH22 : (0 <= y)) (PreH23 : (y < n_pre)) (PreH24 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH26 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH27 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH28 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug_2 )) (PreH29 : (y <> s_pre)) ,
  TT && emp 
|--
  EX (aug: Z)  (h: Z)  (qt: Z)  (flow: Z) ,
  “ (0 <= (Znth y ek_parents_11 0)) ” 
  &&  “ ((Znth y ek_parents_11 0) < n_pre) ” 
  &&  “ (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow_2 aug_2 (replace_Znth (((y * n_pre ) + (Znth y ek_parents_11 0) )) (((Znth ((y * n_pre ) + (Znth y ek_parents_11 0) ) ek_current_14 0) + aug_2 )) (ek_current_14)) (Znth y ek_parents_11 0) ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (1 <= aug) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug ) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_25 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (aug_2: Z) (q: Z) (par: Z) (cap: Z) (ek_current_13: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y = s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (1 <= aug)) (PreH23 : (aug <= 200000)) (PreH24 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH25 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (1 <= aug_2)) (PreH45 : (aug_2 <= 200000)) (PreH46 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug_2 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_13 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  EX (ek_current_15: (@list Z)) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (1 <= aug) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (0 <= (flow + aug )) ” 
  &&  “ ((flow + aug ) <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_current_15 (flow + aug ) ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_15 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (aug_2: Z) (ek_current_13: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y = s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (1 <= aug)) (PreH23 : (aug <= 200000)) (PreH24 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH25 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (1 <= aug_2)) (PreH45 : (aug_2 <= 200000)) (PreH46 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug_2 )) ,
  TT && emp 
|--
  “ (OuterState n_pre s_pre t_pre us vs cs ek_current_13 (flow + aug ) ) ” 
  &&  “ ((flow + aug ) <= (100000 * n_pre )) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_25_split_goal_1 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (aug_2: Z) (ek_current_13: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y = s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (1 <= aug)) (PreH23 : (aug <= 200000)) (PreH24 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH25 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (1 <= aug_2)) (PreH45 : (aug_2 <= 200000)) (PreH46 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug_2 )) ,
  (OuterState n_pre s_pre t_pre us vs cs ek_current_13 (flow + aug ) )
.

Definition algoveri_edmond_karp_entail_wit_25_split_goal_2 := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow_2: Z) (qt_2: Z) (h_2: Z) (aug_2: Z) (ek_current_13: (@list Z)) (aug: Z) (y: Z) (h: Z) (qt: Z) (flow: Z) (PreH1 : (y = s_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (1 <= aug)) (PreH23 : (aug <= 200000)) (PreH24 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH25 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH26 : (1 <= n_pre)) (PreH27 : (n_pre <= 1000)) (PreH28 : (0 <= s_pre)) (PreH29 : (s_pre < n_pre)) (PreH30 : (0 <= t_pre)) (PreH31 : (t_pre < n_pre)) (PreH32 : (s_pre <> t_pre)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH37 : (0 <= flow_2)) (PreH38 : (flow_2 <= (100000 * n_pre ))) (PreH39 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH40 : (0 <= qt_2)) (PreH41 : (qt_2 <= n_pre)) (PreH42 : (0 <= h_2)) (PreH43 : (h_2 <= qt_2)) (PreH44 : (1 <= aug_2)) (PreH45 : (aug_2 <= 200000)) (PreH46 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug_2 )) ,
  ((flow + aug ) <= (100000 * n_pre ))
.

Definition algoveri_edmond_karp_entail_wit_26 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (qt: Z) (h: Z) (aug: Z) (flow: Z) (cap: Z) (par: Z) (q: Z) (ek_current_15: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= qt)) (PreH13 : (qt <= n_pre)) (PreH14 : (0 <= h)) (PreH15 : (h <= qt)) (PreH16 : (1 <= aug)) (PreH17 : (aug <= 200000)) (PreH18 : (0 <= flow)) (PreH19 : (flow <= (100000 * n_pre ))) (PreH20 : (0 <= (flow + aug ))) (PreH21 : ((flow + aug ) <= (100000 * n_pre ))) (PreH22 : (OuterState n_pre s_pre t_pre us vs cs ek_current_15 (flow + aug ) )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_15 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (1 <= aug) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (0 <= (flow + aug )) ” 
  &&  “ ((flow + aug ) <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_current_15 (flow + aug ) ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_15 )
  **  (Freeable par n_pre 4 )
  **  (Freeable q n_pre 4 )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (qt: Z) (h: Z) (aug: Z) (flow: Z) (par: Z) (q: Z) (ek_current_15: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= qt)) (PreH13 : (qt <= n_pre)) (PreH14 : (0 <= h)) (PreH15 : (h <= qt)) (PreH16 : (1 <= aug)) (PreH17 : (aug <= 200000)) (PreH18 : (0 <= flow)) (PreH19 : (flow <= (100000 * n_pre ))) (PreH20 : (0 <= (flow + aug ))) (PreH21 : ((flow + aug ) <= (100000 * n_pre ))) (PreH22 : (OuterState n_pre s_pre t_pre us vs cs ek_current_15 (flow + aug ) )) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  (Freeable par n_pre 4 )
  **  (Freeable q n_pre 4 )
).

Definition algoveri_edmond_karp_entail_wit_26_split_goal_spatial := 
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (qt: Z) (h: Z) (aug: Z) (flow: Z) (par: Z) (q: Z) (ek_current_15: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= qt)) (PreH13 : (qt <= n_pre)) (PreH14 : (0 <= h)) (PreH15 : (h <= qt)) (PreH16 : (1 <= aug)) (PreH17 : (aug <= 200000)) (PreH18 : (0 <= flow)) (PreH19 : (flow <= (100000 * n_pre ))) (PreH20 : (0 <= (flow + aug ))) (PreH21 : ((flow + aug ) <= (100000 * n_pre ))) (PreH22 : (OuterState n_pre s_pre t_pre us vs cs ek_current_15 (flow + aug ) )) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  (Freeable par n_pre 4 )
  **  (Freeable q n_pre 4 )
.

Definition algoveri_edmond_karp_entail_wit_27 := 
(
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_current_15: (@list Z)) (qt: Z) (h: Z) (aug: Z) (flow_2: Z) (cap: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= qt)) (PreH13 : (qt <= n_pre)) (PreH14 : (0 <= h)) (PreH15 : (h <= qt)) (PreH16 : (1 <= aug)) (PreH17 : (aug <= 200000)) (PreH18 : (0 <= flow_2)) (PreH19 : (flow_2 <= (100000 * n_pre ))) (PreH20 : (OuterState n_pre s_pre t_pre us vs cs ek_current_15 flow_2 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_15 )
|--
  EX (ek_base_4: (@list Z))  (ek_base_3: (@list Z))  (flow: Z) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
) \/
(
forall (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_current_15: (@list Z)) (qt: Z) (h: Z) (aug: Z) (flow_2: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= qt)) (PreH13 : (qt <= n_pre)) (PreH14 : (0 <= h)) (PreH15 : (h <= qt)) (PreH16 : (1 <= aug)) (PreH17 : (aug <= 200000)) (PreH18 : (0 <= flow_2)) (PreH19 : (flow_2 <= (100000 * n_pre ))) (PreH20 : (OuterState n_pre s_pre t_pre us vs cs ek_current_15 flow_2 )) ,
  TT && emp 
|--
  EX (ek_base_3: (@list Z))  (flow: Z) ,
  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow ) ”
  &&  emp
).

Definition algoveri_edmond_karp_entail_wit_28 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (qt: Z) (h: Z) (flow: Z) (cap: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= qt)) (PreH13 : (qt <= n_pre)) (PreH14 : (0 <= h)) (PreH15 : (h <= qt)) (PreH16 : (Answer n_pre s_pre t_pre us vs cs flow )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Freeable cap (n_pre * n_pre ) 8 )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (Answer n_pre s_pre t_pre us vs cs flow ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Freeable cap (n_pre * n_pre ) 8 )
.

Definition algoveri_edmond_karp_return_wit_1 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (flow: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (Answer n_pre s_pre t_pre us vs cs flow )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
|--
  “ (Answer n_pre s_pre t_pre us vs cs flow ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
.

Definition algoveri_edmond_karp_partial_solve_wit_1_pure := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) ,
  ((( &( "cap" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
|--
  “ (1 <= (n_pre * n_pre )) ” 
  &&  “ ((n_pre * n_pre ) <= 1000000) ” 
  &&  “ (sizeof(INT64) = sizeof(INT64)) ”
.

Definition algoveri_edmond_karp_partial_solve_wit_1_aux := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
|--
  “ (1 <= (n_pre * n_pre )) ” 
  &&  “ ((n_pre * n_pre ) <= 1000000) ” 
  &&  “ (sizeof(INT64) = sizeof(INT64)) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
.

Definition algoveri_edmond_karp_partial_solve_wit_1 := algoveri_edmond_karp_partial_solve_wit_1_pure -> algoveri_edmond_karp_partial_solve_wit_1_aux.

Definition algoveri_edmond_karp_partial_solve_wit_2 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_2: (@list Z)) (flow: Z) (i: Z) (cap: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (flow = 0)) (PreH13 : (0 <= i)) (PreH14 : (i < m_pre)) (PreH15 : (0 <= (Znth (i) (us) (0)))) (PreH16 : ((Znth (i) (us) (0)) < n_pre)) (PreH17 : (0 <= (Znth (i) (vs) (0)))) (PreH18 : ((Znth (i) (vs) (0)) < n_pre)) (PreH19 : (0 <= (Znth (i) (cs) (0)))) (PreH20 : ((Znth (i) (cs) (0)) <= 100000)) (PreH21 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH22 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH23 : (BuildState n_pre us vs cs i ek_matrix_2 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_matrix_2 )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (flow = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < m_pre) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (vs) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (cs) (0))) ” 
  &&  “ ((Znth (i) (cs) (0)) <= 100000) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre )) ” 
  &&  “ (BuildState n_pre us vs cs i ek_matrix_2 ) ”
  &&  (((u_pre + (i * sizeof(INT)))) # Int  |-> (Znth i us 0))
  **  (IntArray.missing_i u_pre i 0 m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_matrix_2 )
.

Definition algoveri_edmond_karp_partial_solve_wit_3 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_2: (@list Z)) (flow: Z) (i: Z) (cap: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (flow = 0)) (PreH13 : (0 <= i)) (PreH14 : (i < m_pre)) (PreH15 : (0 <= (Znth (i) (us) (0)))) (PreH16 : ((Znth (i) (us) (0)) < n_pre)) (PreH17 : (0 <= (Znth (i) (vs) (0)))) (PreH18 : ((Znth (i) (vs) (0)) < n_pre)) (PreH19 : (0 <= (Znth (i) (cs) (0)))) (PreH20 : ((Znth (i) (cs) (0)) <= 100000)) (PreH21 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH22 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH23 : (BuildState n_pre us vs cs i ek_matrix_2 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_matrix_2 )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (flow = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < m_pre) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (vs) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (cs) (0))) ” 
  &&  “ ((Znth (i) (cs) (0)) <= 100000) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre )) ” 
  &&  “ (BuildState n_pre us vs cs i ek_matrix_2 ) ”
  &&  (((v_pre + (i * sizeof(INT)))) # Int  |-> (Znth i vs 0))
  **  (IntArray.missing_i v_pre i 0 m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_matrix_2 )
.

Definition algoveri_edmond_karp_partial_solve_wit_4 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_2: (@list Z)) (flow: Z) (i: Z) (cap: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (flow = 0)) (PreH13 : (0 <= i)) (PreH14 : (i < m_pre)) (PreH15 : (0 <= (Znth (i) (us) (0)))) (PreH16 : ((Znth (i) (us) (0)) < n_pre)) (PreH17 : (0 <= (Znth (i) (vs) (0)))) (PreH18 : ((Znth (i) (vs) (0)) < n_pre)) (PreH19 : (0 <= (Znth (i) (cs) (0)))) (PreH20 : ((Znth (i) (cs) (0)) <= 100000)) (PreH21 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH22 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH23 : (BuildState n_pre us vs cs i ek_matrix_2 )) ,
  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_matrix_2 )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (flow = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < m_pre) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (vs) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (cs) (0))) ” 
  &&  “ ((Znth (i) (cs) (0)) <= 100000) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre )) ” 
  &&  “ (BuildState n_pre us vs cs i ek_matrix_2 ) ”
  &&  (((cap + ((((Znth i us 0) * n_pre ) + (Znth i vs 0) ) * sizeof(INT64)))) # Int64  |-> (Znth (((Znth i us 0) * n_pre ) + (Znth i vs 0) ) ek_matrix_2 0))
  **  (Int64Array.missing_i cap (((Znth i us 0) * n_pre ) + (Znth i vs 0) ) 0 (n_pre * n_pre ) ek_matrix_2 )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full c_pre m_pre cs )
.

Definition algoveri_edmond_karp_partial_solve_wit_5 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_2: (@list Z)) (flow: Z) (i: Z) (cap: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (flow = 0)) (PreH13 : (0 <= i)) (PreH14 : (i < m_pre)) (PreH15 : (0 <= (Znth (i) (us) (0)))) (PreH16 : ((Znth (i) (us) (0)) < n_pre)) (PreH17 : (0 <= (Znth (i) (vs) (0)))) (PreH18 : ((Znth (i) (vs) (0)) < n_pre)) (PreH19 : (0 <= (Znth (i) (cs) (0)))) (PreH20 : ((Znth (i) (cs) (0)) <= 100000)) (PreH21 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH22 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH23 : (BuildState n_pre us vs cs i ek_matrix_2 )) ,
  (Int64Array.full cap (n_pre * n_pre ) ek_matrix_2 )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full c_pre m_pre cs )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (flow = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < m_pre) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (vs) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (cs) (0))) ” 
  &&  “ ((Znth (i) (cs) (0)) <= 100000) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre )) ” 
  &&  “ (BuildState n_pre us vs cs i ek_matrix_2 ) ”
  &&  (((c_pre + (i * sizeof(INT)))) # Int  |-> (Znth i cs 0))
  **  (IntArray.missing_i c_pre i 0 m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_matrix_2 )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
.

Definition algoveri_edmond_karp_partial_solve_wit_6 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_matrix_2: (@list Z)) (flow: Z) (i: Z) (cap: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (flow = 0)) (PreH13 : (0 <= i)) (PreH14 : (i < m_pre)) (PreH15 : (0 <= (Znth (i) (us) (0)))) (PreH16 : ((Znth (i) (us) (0)) < n_pre)) (PreH17 : (0 <= (Znth (i) (vs) (0)))) (PreH18 : ((Znth (i) (vs) (0)) < n_pre)) (PreH19 : (0 <= (Znth (i) (cs) (0)))) (PreH20 : ((Znth (i) (cs) (0)) <= 100000)) (PreH21 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH22 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH23 : (BuildState n_pre us vs cs i ek_matrix_2 )) ,
  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_matrix_2 )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (flow = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < m_pre) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (vs) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (cs) (0))) ” 
  &&  “ ((Znth (i) (cs) (0)) <= 100000) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre )) ” 
  &&  “ (BuildState n_pre us vs cs i ek_matrix_2 ) ”
  &&  (((cap + ((((Znth i us 0) * n_pre ) + (Znth i vs 0) ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i cap (((Znth i us 0) * n_pre ) + (Znth i vs 0) ) 0 (n_pre * n_pre ) ek_matrix_2 )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
.

Definition algoveri_edmond_karp_partial_solve_wit_7_pure := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow: Z) (cap: Z) (flow_2: Z) (ek_base_4: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow_2)) (PreH13 : (flow_2 <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH15 : (1 <= n_pre)) (PreH16 : (n_pre <= 1000)) (PreH17 : (0 <= s_pre)) (PreH18 : (s_pre < n_pre)) (PreH19 : (0 <= t_pre)) (PreH20 : (t_pre < n_pre)) (PreH21 : (s_pre <> t_pre)) (PreH22 : (0 <= m_pre)) (PreH23 : (m_pre <= INT_MAX)) (PreH24 : (m_pre = (Zlength (us)))) (PreH25 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH26 : (0 <= flow)) (PreH27 : (flow <= (100000 * n_pre ))) (PreH28 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow )) ,
  ((( &( "par" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow_2)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ ((n_pre * sizeof(INT) ) = (n_pre * sizeof(INT) )) ”
.

Definition algoveri_edmond_karp_partial_solve_wit_7_aux := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow: Z) (cap: Z) (flow_2: Z) (ek_base_4: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow_2)) (PreH13 : (flow_2 <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH15 : (1 <= n_pre)) (PreH16 : (n_pre <= 1000)) (PreH17 : (0 <= s_pre)) (PreH18 : (s_pre < n_pre)) (PreH19 : (0 <= t_pre)) (PreH20 : (t_pre < n_pre)) (PreH21 : (s_pre <> t_pre)) (PreH22 : (0 <= m_pre)) (PreH23 : (m_pre <= INT_MAX)) (PreH24 : (m_pre = (Zlength (us)))) (PreH25 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH26 : (0 <= flow)) (PreH27 : (flow <= (100000 * n_pre ))) (PreH28 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ ((n_pre * sizeof(INT) ) = (n_pre * sizeof(INT) )) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
.

Definition algoveri_edmond_karp_partial_solve_wit_7 := algoveri_edmond_karp_partial_solve_wit_7_pure -> algoveri_edmond_karp_partial_solve_wit_7_aux.

Definition algoveri_edmond_karp_partial_solve_wit_8_pure := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow: Z) (cap: Z) (flow_2: Z) (ek_base_4: (@list Z)) (retval: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow_2)) (PreH13 : (flow_2 <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH15 : (1 <= n_pre)) (PreH16 : (n_pre <= 1000)) (PreH17 : (0 <= s_pre)) (PreH18 : (s_pre < n_pre)) (PreH19 : (0 <= t_pre)) (PreH20 : (t_pre < n_pre)) (PreH21 : (s_pre <> t_pre)) (PreH22 : (0 <= m_pre)) (PreH23 : (m_pre <= INT_MAX)) (PreH24 : (m_pre = (Zlength (us)))) (PreH25 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH26 : (0 <= flow)) (PreH27 : (flow <= (100000 * n_pre ))) (PreH28 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow )) ,
  ((( &( "q" ) )) # Ptr  |->_)
  **  (IntArray.undef_full retval n_pre )
  **  ((( &( "par" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow_2)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ ((n_pre * sizeof(INT) ) = (n_pre * sizeof(INT) )) ”
.

Definition algoveri_edmond_karp_partial_solve_wit_8_aux := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow: Z) (cap: Z) (flow_2: Z) (ek_base_4: (@list Z)) (retval: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow_2)) (PreH13 : (flow_2 <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH15 : (1 <= n_pre)) (PreH16 : (n_pre <= 1000)) (PreH17 : (0 <= s_pre)) (PreH18 : (s_pre < n_pre)) (PreH19 : (0 <= t_pre)) (PreH20 : (t_pre < n_pre)) (PreH21 : (s_pre <> t_pre)) (PreH22 : (0 <= m_pre)) (PreH23 : (m_pre <= INT_MAX)) (PreH24 : (m_pre = (Zlength (us)))) (PreH25 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH26 : (0 <= flow)) (PreH27 : (flow <= (100000 * n_pre ))) (PreH28 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow )) ,
  (IntArray.undef_full retval n_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ ((n_pre * sizeof(INT) ) = (n_pre * sizeof(INT) )) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow ) ”
  &&  (IntArray.undef_full retval n_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
.

Definition algoveri_edmond_karp_partial_solve_wit_8 := algoveri_edmond_karp_partial_solve_wit_8_pure -> algoveri_edmond_karp_partial_solve_wit_8_aux.

Definition algoveri_edmond_karp_partial_solve_wit_9 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_3: (@list Z)) (flow: Z) (flow_2: Z) (ek_base_4: (@list Z)) (q: Z) (par: Z) (cap: Z) (i: Z) (flow_3: Z) (PreH1 : (i < n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow_3)) (PreH14 : (flow_3 <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_3 )) (PreH16 : (0 <= i)) (PreH17 : (i <= n_pre)) (PreH18 : (1 <= n_pre)) (PreH19 : (n_pre <= 1000)) (PreH20 : (0 <= s_pre)) (PreH21 : (s_pre < n_pre)) (PreH22 : (0 <= t_pre)) (PreH23 : (t_pre < n_pre)) (PreH24 : (s_pre <> t_pre)) (PreH25 : (0 <= m_pre)) (PreH26 : (m_pre <= INT_MAX)) (PreH27 : (m_pre = (Zlength (us)))) (PreH28 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH29 : (0 <= flow_2)) (PreH30 : (flow_2 <= (100000 * n_pre ))) (PreH31 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH32 : (1 <= n_pre)) (PreH33 : (n_pre <= 1000)) (PreH34 : (0 <= s_pre)) (PreH35 : (s_pre < n_pre)) (PreH36 : (0 <= t_pre)) (PreH37 : (t_pre < n_pre)) (PreH38 : (s_pre <> t_pre)) (PreH39 : (0 <= m_pre)) (PreH40 : (m_pre <= INT_MAX)) (PreH41 : (m_pre = (Zlength (us)))) (PreH42 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH43 : (0 <= flow)) (PreH44 : (flow <= (100000 * n_pre ))) (PreH45 : (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par i (Unseen (i)) )
  **  (IntArray.undef_seg par i n_pre )
  **  (IntArray.undef_full q n_pre )
|--
  “ (i < n_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_3) ” 
  &&  “ (flow_3 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_3 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_3 flow ) ”
  &&  (((par + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg par (i + 1 ) n_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par i (Unseen (i)) )
  **  (IntArray.undef_full q n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_10 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow: Z) (h: Z) (qt: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (h = 0)) (PreH16 : (qt = 0)) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre (Unseen (n_pre)) )
  **  (IntArray.full q 0 (@nil Z) )
  **  (IntArray.undef_seg q 0 n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (h = 0) ” 
  &&  “ (qt = 0) ”
  &&  (((q + (qt * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i q qt 0 n_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre (Unseen (n_pre)) )
  **  (IntArray.full q 0 (@nil Z) )
.

Definition algoveri_edmond_karp_partial_solve_wit_11 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow: Z) (h: Z) (qt: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (h = 0)) (PreH16 : (qt = 0)) ,
  (IntArray.full q (0 + 1 ) (app ((@nil Z)) ((cons (s_pre) ((@nil Z))))) )
  **  (IntArray.undef_seg q (0 + 1 ) n_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre (Unseen (n_pre)) )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (h = 0) ” 
  &&  “ (qt = 0) ”
  &&  (((par + (s_pre * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i par s_pre 0 n_pre (Unseen (n_pre)) )
  **  (IntArray.full q (0 + 1 ) (app ((@nil Z)) ((cons (s_pre) ((@nil Z))))) )
  **  (IntArray.undef_seg q (0 + 1 ) n_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
.

Definition algoveri_edmond_karp_partial_solve_wit_12 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow: Z) (h: Z) (qt: Z) (q: Z) (par: Z) (cap: Z) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (h_2: Z) (qt_2: Z) (flow_2: Z) (PreH1 : (h_2 < qt_2)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow_2)) (PreH14 : (flow_2 <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH16 : (0 <= qt_2)) (PreH17 : (qt_2 <= n_pre)) (PreH18 : (0 <= h_2)) (PreH19 : (h_2 <= qt_2)) (PreH20 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h_2 )) (PreH21 : (1 <= n_pre)) (PreH22 : (n_pre <= 1000)) (PreH23 : (0 <= s_pre)) (PreH24 : (s_pre < n_pre)) (PreH25 : (0 <= t_pre)) (PreH26 : (t_pre < n_pre)) (PreH27 : (s_pre <> t_pre)) (PreH28 : (0 <= m_pre)) (PreH29 : (m_pre <= INT_MAX)) (PreH30 : (m_pre = (Zlength (us)))) (PreH31 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH32 : (0 <= flow)) (PreH33 : (flow <= (100000 * n_pre ))) (PreH34 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH35 : (h = 0)) (PreH36 : (qt = 0)) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_5 )
  **  (IntArray.full q qt_2 ek_queue_6 )
  **  (IntArray.undef_seg q qt_2 n_pre )
|--
  “ (h_2 < qt_2) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (0 <= qt_2) ” 
  &&  “ (qt_2 <= n_pre) ” 
  &&  “ (0 <= h_2) ” 
  &&  “ (h_2 <= qt_2) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h_2 ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (h = 0) ” 
  &&  “ (qt = 0) ”
  &&  (((par + (t_pre * sizeof(INT)))) # Int  |-> (Znth t_pre ek_parents_5 0))
  **  (IntArray.missing_i par t_pre 0 n_pre ek_parents_5 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full q qt_2 ek_queue_6 )
  **  (IntArray.undef_seg q qt_2 n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_13 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (h < qt)) (PreH20 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH21 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH22 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_5 )
  **  (IntArray.full q qt ek_queue_6 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (h < qt) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h ) ” 
  &&  “ (0 <= (Znth (h) (ek_queue_6) (0))) ” 
  &&  “ ((Znth (h) (ek_queue_6) (0)) < n_pre) ”
  &&  (((q + (h * sizeof(INT)))) # Int  |-> (Znth h ek_queue_6 0))
  **  (IntArray.missing_i q h 0 qt ek_queue_6 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_5 )
  **  (IntArray.undef_seg q qt n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_14 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (q: Z) (par: Z) (cap: Z) (ek_parents_7: (@list Z)) (ek_queue_8: (@list Z)) (y: Z) (x: Z) (h_2: Z) (qt_2: Z) (flow_2: Z) (PreH1 : (y < n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow_2)) (PreH14 : (flow_2 <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH16 : (0 <= qt_2)) (PreH17 : (qt_2 <= n_pre)) (PreH18 : (0 <= h_2)) (PreH19 : (h_2 <= qt_2)) (PreH20 : (1 <= h_2)) (PreH21 : (0 <= x)) (PreH22 : (x < n_pre)) (PreH23 : (0 <= (x * n_pre ))) (PreH24 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH25 : (0 <= y)) (PreH26 : (y <= n_pre)) (PreH27 : (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h_2 x y )) (PreH28 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) (PreH29 : (1 <= n_pre)) (PreH30 : (n_pre <= 1000)) (PreH31 : (0 <= s_pre)) (PreH32 : (s_pre < n_pre)) (PreH33 : (0 <= t_pre)) (PreH34 : (t_pre < n_pre)) (PreH35 : (s_pre <> t_pre)) (PreH36 : (0 <= m_pre)) (PreH37 : (m_pre <= INT_MAX)) (PreH38 : (m_pre = (Zlength (us)))) (PreH39 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH40 : (0 <= flow)) (PreH41 : (flow <= (100000 * n_pre ))) (PreH42 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH43 : (0 <= qt)) (PreH44 : (qt <= n_pre)) (PreH45 : (0 <= h)) (PreH46 : (h <= qt)) (PreH47 : (h < qt)) (PreH48 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH49 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH50 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_7 )
  **  (IntArray.full q qt_2 ek_queue_8 )
  **  (IntArray.undef_seg q qt_2 n_pre )
|--
  “ (y < n_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (0 <= qt_2) ” 
  &&  “ (qt_2 <= n_pre) ” 
  &&  “ (0 <= h_2) ” 
  &&  “ (h_2 <= qt_2) ” 
  &&  “ (1 <= h_2) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (x * n_pre )) ” 
  &&  “ (((x * n_pre ) + n_pre ) <= (n_pre * n_pre )) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y <= n_pre) ” 
  &&  “ (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h_2 x y ) ” 
  &&  “ (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (h < qt) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h ) ” 
  &&  “ (0 <= (Znth (h) (ek_queue_6) (0))) ” 
  &&  “ ((Znth (h) (ek_queue_6) (0)) < n_pre) ”
  &&  (((par + (y * sizeof(INT)))) # Int  |-> (Znth y ek_parents_7 0))
  **  (IntArray.missing_i par y 0 n_pre ek_parents_7 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full q qt_2 ek_queue_8 )
  **  (IntArray.undef_seg q qt_2 n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_15 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (q: Z) (par: Z) (cap: Z) (ek_parents_7: (@list Z)) (ek_queue_8: (@list Z)) (y: Z) (x: Z) (h_2: Z) (qt_2: Z) (flow_2: Z) (PreH1 : ((Znth y ek_parents_7 0) < 0)) (PreH2 : (y < n_pre)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 1000)) (PreH5 : (0 <= s_pre)) (PreH6 : (s_pre < n_pre)) (PreH7 : (0 <= t_pre)) (PreH8 : (t_pre < n_pre)) (PreH9 : (s_pre <> t_pre)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH14 : (0 <= flow_2)) (PreH15 : (flow_2 <= (100000 * n_pre ))) (PreH16 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH17 : (0 <= qt_2)) (PreH18 : (qt_2 <= n_pre)) (PreH19 : (0 <= h_2)) (PreH20 : (h_2 <= qt_2)) (PreH21 : (1 <= h_2)) (PreH22 : (0 <= x)) (PreH23 : (x < n_pre)) (PreH24 : (0 <= (x * n_pre ))) (PreH25 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH26 : (0 <= y)) (PreH27 : (y <= n_pre)) (PreH28 : (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h_2 x y )) (PreH29 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) (PreH30 : (1 <= n_pre)) (PreH31 : (n_pre <= 1000)) (PreH32 : (0 <= s_pre)) (PreH33 : (s_pre < n_pre)) (PreH34 : (0 <= t_pre)) (PreH35 : (t_pre < n_pre)) (PreH36 : (s_pre <> t_pre)) (PreH37 : (0 <= m_pre)) (PreH38 : (m_pre <= INT_MAX)) (PreH39 : (m_pre = (Zlength (us)))) (PreH40 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH41 : (0 <= flow)) (PreH42 : (flow <= (100000 * n_pre ))) (PreH43 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH44 : (0 <= qt)) (PreH45 : (qt <= n_pre)) (PreH46 : (0 <= h)) (PreH47 : (h <= qt)) (PreH48 : (h < qt)) (PreH49 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH50 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH51 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  (IntArray.full par n_pre ek_parents_7 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full q qt_2 ek_queue_8 )
  **  (IntArray.undef_seg q qt_2 n_pre )
|--
  “ ((Znth y ek_parents_7 0) < 0) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (0 <= qt_2) ” 
  &&  “ (qt_2 <= n_pre) ” 
  &&  “ (0 <= h_2) ” 
  &&  “ (h_2 <= qt_2) ” 
  &&  “ (1 <= h_2) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (x * n_pre )) ” 
  &&  “ (((x * n_pre ) + n_pre ) <= (n_pre * n_pre )) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y <= n_pre) ” 
  &&  “ (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h_2 x y ) ” 
  &&  “ (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (h < qt) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h ) ” 
  &&  “ (0 <= (Znth (h) (ek_queue_6) (0))) ” 
  &&  “ ((Znth (h) (ek_queue_6) (0)) < n_pre) ”
  &&  (((cap + (((x * n_pre ) + y ) * sizeof(INT64)))) # Int64  |-> (Znth ((x * n_pre ) + y ) ek_base_4 0))
  **  (Int64Array.missing_i cap ((x * n_pre ) + y ) 0 (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_7 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt_2 ek_queue_8 )
  **  (IntArray.undef_seg q qt_2 n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_16 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (q: Z) (par: Z) (cap: Z) (y: Z) (x: Z) (h_2: Z) (qt_2: Z) (flow_2: Z) (ek_parents_7: (@list Z)) (ek_queue_8: (@list Z)) (PreH1 : ((Znth ((x * n_pre ) + y ) ek_base_4 0) > 0)) (PreH2 : ((Znth y ek_parents_7 0) < 0)) (PreH3 : (y < n_pre)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 1000)) (PreH6 : (0 <= s_pre)) (PreH7 : (s_pre < n_pre)) (PreH8 : (0 <= t_pre)) (PreH9 : (t_pre < n_pre)) (PreH10 : (s_pre <> t_pre)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH15 : (0 <= flow_2)) (PreH16 : (flow_2 <= (100000 * n_pre ))) (PreH17 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 )) (PreH18 : (0 <= qt_2)) (PreH19 : (qt_2 <= n_pre)) (PreH20 : (0 <= h_2)) (PreH21 : (h_2 <= qt_2)) (PreH22 : (1 <= h_2)) (PreH23 : (0 <= x)) (PreH24 : (x < n_pre)) (PreH25 : (0 <= (x * n_pre ))) (PreH26 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH27 : (0 <= y)) (PreH28 : (y <= n_pre)) (PreH29 : (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h_2 x y )) (PreH30 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) (PreH31 : (1 <= n_pre)) (PreH32 : (n_pre <= 1000)) (PreH33 : (0 <= s_pre)) (PreH34 : (s_pre < n_pre)) (PreH35 : (0 <= t_pre)) (PreH36 : (t_pre < n_pre)) (PreH37 : (s_pre <> t_pre)) (PreH38 : (0 <= m_pre)) (PreH39 : (m_pre <= INT_MAX)) (PreH40 : (m_pre = (Zlength (us)))) (PreH41 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH42 : (0 <= flow)) (PreH43 : (flow <= (100000 * n_pre ))) (PreH44 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH45 : (0 <= qt)) (PreH46 : (qt <= n_pre)) (PreH47 : (0 <= h)) (PreH48 : (h <= qt)) (PreH49 : (h < qt)) (PreH50 : (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h )) (PreH51 : (0 <= (Znth (h) (ek_queue_6) (0)))) (PreH52 : ((Znth (h) (ek_queue_6) (0)) < n_pre)) ,
  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_7 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt_2 ek_queue_8 )
  **  (IntArray.undef_seg q qt_2 n_pre )
|--
  “ ((Znth ((x * n_pre ) + y ) ek_base_4 0) > 0) ” 
  &&  “ ((Znth y ek_parents_7 0) < 0) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow_2) ” 
  &&  “ (flow_2 <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow_2 ) ” 
  &&  “ (0 <= qt_2) ” 
  &&  “ (qt_2 <= n_pre) ” 
  &&  “ (0 <= h_2) ” 
  &&  “ (h_2 <= qt_2) ” 
  &&  “ (1 <= h_2) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (x * n_pre )) ” 
  &&  “ (((x * n_pre ) + n_pre ) <= (n_pre * n_pre )) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y <= n_pre) ” 
  &&  “ (RowState n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h_2 x y ) ” 
  &&  “ (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (h < qt) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h ) ” 
  &&  “ (0 <= (Znth (h) (ek_queue_6) (0))) ” 
  &&  “ ((Znth (h) (ek_queue_6) (0)) < n_pre) ”
  &&  (((par + (y * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i par y 0 n_pre ek_parents_7 )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt_2 ek_queue_8 )
  **  (IntArray.undef_seg q qt_2 n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_17 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_5: (@list Z)) (ek_queue_6: (@list Z)) (flow: Z) (qt: Z) (h: Z) (x: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (ek_parents_9: (@list Z)) (ek_queue_10: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (qt < n_pre)) (PreH20 : (1 <= h)) (PreH21 : (0 <= x)) (PreH22 : (x < n_pre)) (PreH23 : (0 <= (x * n_pre ))) (PreH24 : (((x * n_pre ) + n_pre ) <= (n_pre * n_pre ))) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (PushReady n_pre s_pre ek_base_4 ek_parents_9 ek_queue_10 h x y )) (PreH28 : (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_9 )
  **  (IntArray.full q qt ek_queue_10 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (qt < n_pre) ” 
  &&  “ (1 <= h) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (x * n_pre )) ” 
  &&  “ (((x * n_pre ) + n_pre ) <= (n_pre * n_pre )) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (PushReady n_pre s_pre ek_base_4 ek_parents_9 ek_queue_10 h x y ) ” 
  &&  “ (SearchSnapshot n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 ) ”
  &&  (((q + (qt * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg q (qt + 1 ) n_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_9 )
  **  (IntArray.full q qt ek_queue_10 )
.

Definition algoveri_edmond_karp_partial_solve_wit_18 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow: Z) (qt: Z) (h: Z) (cap: Z) (par: Z) (q: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h )) (PreH20 : (h = qt)) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h ) ” 
  &&  “ (h = qt) ”
  &&  (((par + (t_pre * sizeof(INT)))) # Int  |-> (Znth t_pre ek_parents_11 0))
  **  (IntArray.missing_i par t_pre 0 n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_19 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (flow: Z) (qt: Z) (h: Z) (cap: Z) (par: Z) (q: Z) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h )) (PreH20 : (0 <= (Znth (t_pre) (ek_parents_11) ((-1))))) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (SearchState n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 h ) ” 
  &&  “ (0 <= (Znth (t_pre) (ek_parents_11) ((-1)))) ”
  &&  (((par + (t_pre * sizeof(INT)))) # Int  |-> (Znth t_pre ek_parents_11 0))
  **  (IntArray.missing_i par t_pre 0 n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_20_pure := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (qt: Z) (h: Z) (flow: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= qt)) (PreH13 : (qt <= n_pre)) (PreH14 : (0 <= h)) (PreH15 : (h <= qt)) (PreH16 : (Answer n_pre s_pre t_pre us vs cs flow )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Freeable cap (n_pre * n_pre ) 8 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  (Freeable par n_pre 4 )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (Freeable q n_pre 4 )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000000) ” 
  &&  “ (((4 - 4 ) * (4 - 8 ) ) = 0) ”
.

Definition algoveri_edmond_karp_partial_solve_wit_20_aux := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (qt: Z) (h: Z) (flow: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= qt)) (PreH13 : (qt <= n_pre)) (PreH14 : (0 <= h)) (PreH15 : (h <= qt)) (PreH16 : (Answer n_pre s_pre t_pre us vs cs flow )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Freeable cap (n_pre * n_pre ) 8 )
  **  (Freeable par n_pre 4 )
  **  (Freeable q n_pre 4 )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000000) ” 
  &&  “ (((4 - 4 ) * (4 - 8 ) ) = 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (Answer n_pre s_pre t_pre us vs cs flow ) ”
  &&  (Freeable par n_pre 4 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Freeable cap (n_pre * n_pre ) 8 )
  **  (Freeable q n_pre 4 )
.

Definition algoveri_edmond_karp_partial_solve_wit_20 := algoveri_edmond_karp_partial_solve_wit_20_pure -> algoveri_edmond_karp_partial_solve_wit_20_aux.

Definition algoveri_edmond_karp_partial_solve_wit_21_pure := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (qt: Z) (h: Z) (flow: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= qt)) (PreH13 : (qt <= n_pre)) (PreH14 : (0 <= h)) (PreH15 : (h <= qt)) (PreH16 : (Answer n_pre s_pre t_pre us vs cs flow )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Freeable cap (n_pre * n_pre ) 8 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (Freeable q n_pre 4 )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000000) ” 
  &&  “ (((4 - 4 ) * (4 - 8 ) ) = 0) ”
.

Definition algoveri_edmond_karp_partial_solve_wit_21_aux := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (qt: Z) (h: Z) (flow: Z) (cap: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= qt)) (PreH13 : (qt <= n_pre)) (PreH14 : (0 <= h)) (PreH15 : (h <= qt)) (PreH16 : (Answer n_pre s_pre t_pre us vs cs flow )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Freeable cap (n_pre * n_pre ) 8 )
  **  (Freeable q n_pre 4 )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000000) ” 
  &&  “ (((4 - 4 ) * (4 - 8 ) ) = 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (Answer n_pre s_pre t_pre us vs cs flow ) ”
  &&  (Freeable q n_pre 4 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Freeable cap (n_pre * n_pre ) 8 )
.

Definition algoveri_edmond_karp_partial_solve_wit_21 := algoveri_edmond_karp_partial_solve_wit_21_pure -> algoveri_edmond_karp_partial_solve_wit_21_aux.

Definition algoveri_edmond_karp_partial_solve_wit_22 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : ((-1) <= aug)) (PreH20 : (aug <= INT64_MAX)) (PreH21 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH22 : (0 <= y)) (PreH23 : (y < n_pre)) (PreH24 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH26 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH27 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH28 : (y <> s_pre)) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ ((-1) <= aug) ” 
  &&  “ (aug <= INT64_MAX) ” 
  &&  “ (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (0 <= (Znth (y) (ek_parents_11) ((-1)))) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) < n_pre) ” 
  &&  “ (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y )) ” 
  &&  “ ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ (y <> s_pre) ”
  &&  (((par + (y * sizeof(INT)))) # Int  |-> (Znth y ek_parents_11 0))
  **  (IntArray.missing_i par y 0 n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_23 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : ((-1) <= aug)) (PreH20 : (aug <= INT64_MAX)) (PreH21 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH22 : (0 <= y)) (PreH23 : (y < n_pre)) (PreH24 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH26 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH27 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH28 : (y <> s_pre)) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ ((-1) <= aug) ” 
  &&  “ (aug <= INT64_MAX) ” 
  &&  “ (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (0 <= (Znth (y) (ek_parents_11) ((-1)))) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) < n_pre) ” 
  &&  “ (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y )) ” 
  &&  “ ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ (y <> s_pre) ”
  &&  (((cap + ((((Znth y ek_parents_11 0) * n_pre ) + y ) * sizeof(INT64)))) # Int64  |-> (Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_base_4 0))
  **  (Int64Array.missing_i cap (((Znth y ek_parents_11 0) * n_pre ) + y ) 0 (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_24 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : ((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_base_4 0) < aug)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : ((-1) <= aug)) (PreH21 : (aug <= INT64_MAX)) (PreH22 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH23 : (0 <= y)) (PreH24 : (y < n_pre)) (PreH25 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH26 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH27 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH28 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : (y <> s_pre)) ,
  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ ((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_base_4 0) < aug) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ ((-1) <= aug) ” 
  &&  “ (aug <= INT64_MAX) ” 
  &&  “ (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (0 <= (Znth (y) (ek_parents_11) ((-1)))) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) < n_pre) ” 
  &&  “ (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y )) ” 
  &&  “ ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ (y <> s_pre) ”
  &&  (((par + (y * sizeof(INT)))) # Int  |-> (Znth y ek_parents_11 0))
  **  (IntArray.missing_i par y 0 n_pre ek_parents_11 )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_25 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : ((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_base_4 0) < aug)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : ((-1) <= aug)) (PreH21 : (aug <= INT64_MAX)) (PreH22 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH23 : (0 <= y)) (PreH24 : (y < n_pre)) (PreH25 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH26 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH27 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH28 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : (y <> s_pre)) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ ((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_base_4 0) < aug) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ ((-1) <= aug) ” 
  &&  “ (aug <= INT64_MAX) ” 
  &&  “ (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (0 <= (Znth (y) (ek_parents_11) ((-1)))) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) < n_pre) ” 
  &&  “ (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y )) ” 
  &&  “ ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ (y <> s_pre) ”
  &&  (((cap + ((((Znth y ek_parents_11 0) * n_pre ) + y ) * sizeof(INT64)))) # Int64  |-> (Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_base_4 0))
  **  (Int64Array.missing_i cap (((Znth y ek_parents_11 0) * n_pre ) + y ) 0 (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_26 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : ((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_base_4 0) < aug)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : ((-1) <= aug)) (PreH21 : (aug <= INT64_MAX)) (PreH22 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH23 : (0 <= y)) (PreH24 : (y < n_pre)) (PreH25 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH26 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH27 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH28 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : (y <> s_pre)) ,
  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ ((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_base_4 0) < aug) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ ((-1) <= aug) ” 
  &&  “ (aug <= INT64_MAX) ” 
  &&  “ (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (0 <= (Znth (y) (ek_parents_11) ((-1)))) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) < n_pre) ” 
  &&  “ (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y )) ” 
  &&  “ ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ (y <> s_pre) ”
  &&  (((par + (y * sizeof(INT)))) # Int  |-> (Znth y ek_parents_11 0))
  **  (IntArray.missing_i par y 0 n_pre ek_parents_11 )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_27 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : ((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_base_4 0) >= aug)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 1000)) (PreH4 : (0 <= s_pre)) (PreH5 : (s_pre < n_pre)) (PreH6 : (0 <= t_pre)) (PreH7 : (t_pre < n_pre)) (PreH8 : (s_pre <> t_pre)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH13 : (0 <= flow)) (PreH14 : (flow <= (100000 * n_pre ))) (PreH15 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH16 : (0 <= qt)) (PreH17 : (qt <= n_pre)) (PreH18 : (0 <= h)) (PreH19 : (h <= qt)) (PreH20 : ((-1) <= aug)) (PreH21 : (aug <= INT64_MAX)) (PreH22 : (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug )) (PreH23 : (0 <= y)) (PreH24 : (y < n_pre)) (PreH25 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH26 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH27 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH28 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : (y <> s_pre)) ,
  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ ((Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_base_4 0) >= aug) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ ((-1) <= aug) ” 
  &&  “ (aug <= INT64_MAX) ” 
  &&  “ (MinimumState n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (0 <= (Znth (y) (ek_parents_11) ((-1)))) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) < n_pre) ” 
  &&  “ (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y )) ” 
  &&  “ ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ (y <> s_pre) ”
  &&  (((par + (y * sizeof(INT)))) # Int  |-> (Znth y ek_parents_11 0))
  **  (IntArray.missing_i par y 0 n_pre ek_parents_11 )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_base_4 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_28 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (ek_current_13: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH24 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) <> y)) (PreH26 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH27 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH28 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH29 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH30 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH31 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH32 : (y <> s_pre)) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_13 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (1 <= aug) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (0 <= (Znth (y) (ek_parents_11) ((-1)))) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) < n_pre) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) <> y) ” 
  &&  “ (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y )) ” 
  &&  “ ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) )) ” 
  &&  “ (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre )) ” 
  &&  “ (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y ) ” 
  &&  “ (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug ) ” 
  &&  “ (y <> s_pre) ”
  &&  (((par + (y * sizeof(INT)))) # Int  |-> (Znth y ek_parents_11 0))
  **  (IntArray.missing_i par y 0 n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_13 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_29 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (ek_current_13: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH24 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) <> y)) (PreH26 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH27 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH28 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH29 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH30 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH31 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH32 : (y <> s_pre)) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_13 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (1 <= aug) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (0 <= (Znth (y) (ek_parents_11) ((-1)))) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) < n_pre) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) <> y) ” 
  &&  “ (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y )) ” 
  &&  “ ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) )) ” 
  &&  “ (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre )) ” 
  &&  “ (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y ) ” 
  &&  “ (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug ) ” 
  &&  “ (y <> s_pre) ”
  &&  (((cap + ((((Znth y ek_parents_11 0) * n_pre ) + y ) * sizeof(INT64)))) # Int64  |-> (Znth (((Znth y ek_parents_11 0) * n_pre ) + y ) ek_current_13 0))
  **  (Int64Array.missing_i cap (((Znth y ek_parents_11 0) * n_pre ) + y ) 0 (n_pre * n_pre ) ek_current_13 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_30 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (ek_current_13: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH24 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) <> y)) (PreH26 : (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ))) (PreH27 : ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre ))) (PreH28 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH29 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH30 : (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y )) (PreH31 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH32 : (y <> s_pre)) ,
  (Int64Array.full cap (n_pre * n_pre ) ek_current_13 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (1 <= aug) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (0 <= (Znth (y) (ek_parents_11) ((-1)))) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) < n_pre) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) <> y) ” 
  &&  “ (0 <= (((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y )) ” 
  &&  “ ((((Znth (y) (ek_parents_11) ((-1))) * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) )) ” 
  &&  “ (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre )) ” 
  &&  “ (AugmentState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y ) ” 
  &&  “ (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug ) ” 
  &&  “ (y <> s_pre) ”
  &&  (((cap + ((((Znth y ek_parents_11 0) * n_pre ) + y ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i cap (((Znth y ek_parents_11 0) * n_pre ) + y ) 0 (n_pre * n_pre ) ek_current_13 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_31 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (ek_current_14: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (HalfState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_14 y )) (PreH22 : (0 <= y)) (PreH23 : (y < n_pre)) (PreH24 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH26 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH27 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH28 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH29 : (y <> s_pre)) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_14 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (1 <= aug) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (HalfState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_14 y ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (0 <= (Znth (y) (ek_parents_11) ((-1)))) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) < n_pre) ” 
  &&  “ (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) )) ” 
  &&  “ (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre )) ” 
  &&  “ (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug ) ” 
  &&  “ (y <> s_pre) ”
  &&  (((par + (y * sizeof(INT)))) # Int  |-> (Znth y ek_parents_11 0))
  **  (IntArray.missing_i par y 0 n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_14 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_32 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (ek_current_14: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (HalfState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_14 y )) (PreH22 : (0 <= y)) (PreH23 : (y < n_pre)) (PreH24 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH26 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH27 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH28 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH29 : (y <> s_pre)) ,
  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_14 )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (1 <= aug) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (HalfState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_14 y ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (0 <= (Znth (y) (ek_parents_11) ((-1)))) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) < n_pre) ” 
  &&  “ (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) )) ” 
  &&  “ (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre )) ” 
  &&  “ (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug ) ” 
  &&  “ (y <> s_pre) ”
  &&  (((cap + (((y * n_pre ) + (Znth y ek_parents_11 0) ) * sizeof(INT64)))) # Int64  |-> (Znth ((y * n_pre ) + (Znth y ek_parents_11 0) ) ek_current_14 0))
  **  (Int64Array.missing_i cap ((y * n_pre ) + (Znth y ek_parents_11 0) ) 0 (n_pre * n_pre ) ek_current_14 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_33 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (ek_current_14: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (HalfState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_14 y )) (PreH22 : (0 <= y)) (PreH23 : (y < n_pre)) (PreH24 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH26 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH27 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH28 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH29 : (y <> s_pre)) ,
  (Int64Array.full cap (n_pre * n_pre ) ek_current_14 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (1 <= aug) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (HalfState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_14 y ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (0 <= (Znth (y) (ek_parents_11) ((-1)))) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) < n_pre) ” 
  &&  “ (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) )) ” 
  &&  “ (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre )) ” 
  &&  “ (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug ) ” 
  &&  “ (y <> s_pre) ”
  &&  (((cap + (((y * n_pre ) + (Znth y ek_parents_11 0) ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i cap ((y * n_pre ) + (Znth y ek_parents_11 0) ) 0 (n_pre * n_pre ) ek_current_14 )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_34 := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_base_4: (@list Z)) (ek_parents_11: (@list Z)) (ek_queue_12: (@list Z)) (flow: Z) (qt: Z) (h: Z) (aug: Z) (y: Z) (cap: Z) (par: Z) (q: Z) (ek_current_14: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= flow)) (PreH13 : (flow <= (100000 * n_pre ))) (PreH14 : (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow )) (PreH15 : (0 <= qt)) (PreH16 : (qt <= n_pre)) (PreH17 : (0 <= h)) (PreH18 : (h <= qt)) (PreH19 : (1 <= aug)) (PreH20 : (aug <= 200000)) (PreH21 : (HalfState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_14 y )) (PreH22 : (0 <= y)) (PreH23 : (y < n_pre)) (PreH24 : (0 <= (Znth (y) (ek_parents_11) ((-1))))) (PreH25 : ((Znth (y) (ek_parents_11) ((-1))) < n_pre)) (PreH26 : (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ))) (PreH27 : (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre ))) (PreH28 : (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug )) (PreH29 : (y <> s_pre)) ,
  (Int64Array.full cap (n_pre * n_pre ) (replace_Znth (((y * n_pre ) + (Znth y ek_parents_11 0) )) (((Znth ((y * n_pre ) + (Znth y ek_parents_11 0) ) ek_current_14 0) + aug )) (ek_current_14)) )
  **  (IntArray.full par n_pre ek_parents_11 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_base_4 flow ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (1 <= aug) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (HalfState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_14 y ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (0 <= (Znth (y) (ek_parents_11) ((-1)))) ” 
  &&  “ ((Znth (y) (ek_parents_11) ((-1))) < n_pre) ” 
  &&  “ (0 <= ((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) )) ” 
  &&  “ (((y * n_pre ) + (Znth (y) (ek_parents_11) ((-1))) ) < (n_pre * n_pre )) ” 
  &&  “ (Ready n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug ) ” 
  &&  “ (y <> s_pre) ”
  &&  (((par + (y * sizeof(INT)))) # Int  |-> (Znth y ek_parents_11 0))
  **  (IntArray.missing_i par y 0 n_pre ek_parents_11 )
  **  (Int64Array.full cap (n_pre * n_pre ) (replace_Znth (((y * n_pre ) + (Znth y ek_parents_11 0) )) (((Znth ((y * n_pre ) + (Znth y ek_parents_11 0) ) ek_current_14 0) + aug )) (ek_current_14)) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (IntArray.full q qt ek_queue_12 )
  **  (IntArray.undef_seg q qt n_pre )
.

Definition algoveri_edmond_karp_partial_solve_wit_35_pure := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_current_15: (@list Z)) (qt: Z) (h: Z) (aug: Z) (flow: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= qt)) (PreH13 : (qt <= n_pre)) (PreH14 : (0 <= h)) (PreH15 : (h <= qt)) (PreH16 : (1 <= aug)) (PreH17 : (aug <= 200000)) (PreH18 : (0 <= flow)) (PreH19 : (flow <= (100000 * n_pre ))) (PreH20 : (OuterState n_pre s_pre t_pre us vs cs ek_current_15 flow )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "aug" ) )) # Int64  |-> aug)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_15 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  (Freeable par n_pre 4 )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (Freeable q n_pre 4 )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000000) ” 
  &&  “ (((4 - 4 ) * (4 - 8 ) ) = 0) ”
.

Definition algoveri_edmond_karp_partial_solve_wit_35_aux := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_current_15: (@list Z)) (qt: Z) (h: Z) (aug: Z) (flow: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= qt)) (PreH13 : (qt <= n_pre)) (PreH14 : (0 <= h)) (PreH15 : (h <= qt)) (PreH16 : (1 <= aug)) (PreH17 : (aug <= 200000)) (PreH18 : (0 <= flow)) (PreH19 : (flow <= (100000 * n_pre ))) (PreH20 : (OuterState n_pre s_pre t_pre us vs cs ek_current_15 flow )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_15 )
  **  (Freeable par n_pre 4 )
  **  (Freeable q n_pre 4 )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000000) ” 
  &&  “ (((4 - 4 ) * (4 - 8 ) ) = 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (1 <= aug) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_current_15 flow ) ”
  &&  (Freeable par n_pre 4 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_15 )
  **  (Freeable q n_pre 4 )
.

Definition algoveri_edmond_karp_partial_solve_wit_35 := algoveri_edmond_karp_partial_solve_wit_35_pure -> algoveri_edmond_karp_partial_solve_wit_35_aux.

Definition algoveri_edmond_karp_partial_solve_wit_36_pure := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_current_15: (@list Z)) (qt: Z) (h: Z) (aug: Z) (flow: Z) (cap: Z) (par: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= qt)) (PreH13 : (qt <= n_pre)) (PreH14 : (0 <= h)) (PreH15 : (h <= qt)) (PreH16 : (1 <= aug)) (PreH17 : (aug <= 200000)) (PreH18 : (0 <= flow)) (PreH19 : (flow <= (100000 * n_pre ))) (PreH20 : (OuterState n_pre s_pre t_pre us vs cs ek_current_15 flow )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "aug" ) )) # Int64  |-> aug)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_15 )
  **  ((( &( "par" ) )) # Ptr  |-> par)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (Freeable q n_pre 4 )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000000) ” 
  &&  “ (((4 - 4 ) * (4 - 8 ) ) = 0) ”
.

Definition algoveri_edmond_karp_partial_solve_wit_36_aux := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (ek_current_15: (@list Z)) (qt: Z) (h: Z) (aug: Z) (flow: Z) (cap: Z) (q: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (0 <= qt)) (PreH13 : (qt <= n_pre)) (PreH14 : (0 <= h)) (PreH15 : (h <= qt)) (PreH16 : (1 <= aug)) (PreH17 : (aug <= 200000)) (PreH18 : (0 <= flow)) (PreH19 : (flow <= (100000 * n_pre ))) (PreH20 : (OuterState n_pre s_pre t_pre us vs cs ek_current_15 flow )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_15 )
  **  (Freeable q n_pre 4 )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000000) ” 
  &&  “ (((4 - 4 ) * (4 - 8 ) ) = 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (0 <= qt) ” 
  &&  “ (qt <= n_pre) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= qt) ” 
  &&  “ (1 <= aug) ” 
  &&  “ (aug <= 200000) ” 
  &&  “ (0 <= flow) ” 
  &&  “ (flow <= (100000 * n_pre )) ” 
  &&  “ (OuterState n_pre s_pre t_pre us vs cs ek_current_15 flow ) ”
  &&  (Freeable q n_pre 4 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Int64Array.full cap (n_pre * n_pre ) ek_current_15 )
.

Definition algoveri_edmond_karp_partial_solve_wit_36 := algoveri_edmond_karp_partial_solve_wit_36_pure -> algoveri_edmond_karp_partial_solve_wit_36_aux.

Definition algoveri_edmond_karp_partial_solve_wit_37_pure := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (flow: Z) (cap: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (Answer n_pre s_pre t_pre us vs cs flow )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Int  |-> s_pre)
  **  ((( &( "t" ) )) # Int  |-> t_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "flow" ) )) # Int64  |-> flow)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  ((( &( "cap" ) )) # Ptr  |-> cap)
  **  (Freeable cap (n_pre * n_pre ) 8 )
|--
  “ (1 <= (n_pre * n_pre )) ” 
  &&  “ ((n_pre * n_pre ) <= 1000000) ” 
  &&  “ (((8 - 4 ) * (8 - 8 ) ) = 0) ”
.

Definition algoveri_edmond_karp_partial_solve_wit_37_aux := 
forall (c_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (t_pre: Z) (s_pre: Z) (n_pre: Z) (cs: (@list Z)) (vs: (@list Z)) (us: (@list Z)) (flow: Z) (cap: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 1000)) (PreH3 : (0 <= s_pre)) (PreH4 : (s_pre < n_pre)) (PreH5 : (0 <= t_pre)) (PreH6 : (t_pre < n_pre)) (PreH7 : (s_pre <> t_pre)) (PreH8 : (0 <= m_pre)) (PreH9 : (m_pre <= INT_MAX)) (PreH10 : (m_pre = (Zlength (us)))) (PreH11 : (Inputs n_pre s_pre t_pre us vs cs )) (PreH12 : (Answer n_pre s_pre t_pre us vs cs flow )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
  **  (Freeable cap (n_pre * n_pre ) 8 )
|--
  “ (1 <= (n_pre * n_pre )) ” 
  &&  “ ((n_pre * n_pre ) <= 1000000) ” 
  &&  “ (((8 - 4 ) * (8 - 8 ) ) = 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 1000) ” 
  &&  “ (0 <= s_pre) ” 
  &&  “ (s_pre < n_pre) ” 
  &&  “ (0 <= t_pre) ” 
  &&  “ (t_pre < n_pre) ” 
  &&  “ (s_pre <> t_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre s_pre t_pre us vs cs ) ” 
  &&  “ (Answer n_pre s_pre t_pre us vs cs flow ) ”
  &&  (Freeable cap (n_pre * n_pre ) 8 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full c_pre m_pre cs )
.

Definition algoveri_edmond_karp_partial_solve_wit_37 := algoveri_edmond_karp_partial_solve_wit_37_pure -> algoveri_edmond_karp_partial_solve_wit_37_aux.

Module Type VC_Correct.


Axiom proof_of_algoveri_edmond_karp_safety_wit_1 : algoveri_edmond_karp_safety_wit_1.
Axiom proof_of_algoveri_edmond_karp_safety_wit_2 : algoveri_edmond_karp_safety_wit_2.
Axiom proof_of_algoveri_edmond_karp_safety_wit_3 : algoveri_edmond_karp_safety_wit_3.
Axiom proof_of_algoveri_edmond_karp_safety_wit_4 : algoveri_edmond_karp_safety_wit_4.
Axiom proof_of_algoveri_edmond_karp_safety_wit_5 : algoveri_edmond_karp_safety_wit_5.
Axiom proof_of_algoveri_edmond_karp_safety_wit_6 : algoveri_edmond_karp_safety_wit_6.
Axiom proof_of_algoveri_edmond_karp_safety_wit_7 : algoveri_edmond_karp_safety_wit_7.
Axiom proof_of_algoveri_edmond_karp_safety_wit_8 : algoveri_edmond_karp_safety_wit_8.
Axiom proof_of_algoveri_edmond_karp_safety_wit_9 : algoveri_edmond_karp_safety_wit_9.
Axiom proof_of_algoveri_edmond_karp_safety_wit_10 : algoveri_edmond_karp_safety_wit_10.
Axiom proof_of_algoveri_edmond_karp_safety_wit_11 : algoveri_edmond_karp_safety_wit_11.
Axiom proof_of_algoveri_edmond_karp_safety_wit_12 : algoveri_edmond_karp_safety_wit_12.
Axiom proof_of_algoveri_edmond_karp_safety_wit_13 : algoveri_edmond_karp_safety_wit_13.
Axiom proof_of_algoveri_edmond_karp_safety_wit_14 : algoveri_edmond_karp_safety_wit_14.
Axiom proof_of_algoveri_edmond_karp_safety_wit_15 : algoveri_edmond_karp_safety_wit_15.
Axiom proof_of_algoveri_edmond_karp_safety_wit_16 : algoveri_edmond_karp_safety_wit_16.
Axiom proof_of_algoveri_edmond_karp_safety_wit_17 : algoveri_edmond_karp_safety_wit_17.
Axiom proof_of_algoveri_edmond_karp_safety_wit_18 : algoveri_edmond_karp_safety_wit_18.
Axiom proof_of_algoveri_edmond_karp_safety_wit_19 : algoveri_edmond_karp_safety_wit_19.
Axiom proof_of_algoveri_edmond_karp_safety_wit_20 : algoveri_edmond_karp_safety_wit_20.
Axiom proof_of_algoveri_edmond_karp_safety_wit_21 : algoveri_edmond_karp_safety_wit_21.
Axiom proof_of_algoveri_edmond_karp_safety_wit_22 : algoveri_edmond_karp_safety_wit_22.
Axiom proof_of_algoveri_edmond_karp_safety_wit_23 : algoveri_edmond_karp_safety_wit_23.
Axiom proof_of_algoveri_edmond_karp_safety_wit_24 : algoveri_edmond_karp_safety_wit_24.
Axiom proof_of_algoveri_edmond_karp_safety_wit_25 : algoveri_edmond_karp_safety_wit_25.
Axiom proof_of_algoveri_edmond_karp_safety_wit_26 : algoveri_edmond_karp_safety_wit_26.
Axiom proof_of_algoveri_edmond_karp_safety_wit_27 : algoveri_edmond_karp_safety_wit_27.
Axiom proof_of_algoveri_edmond_karp_safety_wit_28 : algoveri_edmond_karp_safety_wit_28.
Axiom proof_of_algoveri_edmond_karp_safety_wit_29 : algoveri_edmond_karp_safety_wit_29.
Axiom proof_of_algoveri_edmond_karp_safety_wit_30 : algoveri_edmond_karp_safety_wit_30.
Axiom proof_of_algoveri_edmond_karp_safety_wit_31 : algoveri_edmond_karp_safety_wit_31.
Axiom proof_of_algoveri_edmond_karp_safety_wit_32 : algoveri_edmond_karp_safety_wit_32.
Axiom proof_of_algoveri_edmond_karp_safety_wit_33 : algoveri_edmond_karp_safety_wit_33.
Axiom proof_of_algoveri_edmond_karp_safety_wit_34 : algoveri_edmond_karp_safety_wit_34.
Axiom proof_of_algoveri_edmond_karp_safety_wit_35 : algoveri_edmond_karp_safety_wit_35.
Axiom proof_of_algoveri_edmond_karp_safety_wit_36 : algoveri_edmond_karp_safety_wit_36.
Axiom proof_of_algoveri_edmond_karp_safety_wit_37 : algoveri_edmond_karp_safety_wit_37.
Axiom proof_of_algoveri_edmond_karp_safety_wit_38 : algoveri_edmond_karp_safety_wit_38.
Axiom proof_of_algoveri_edmond_karp_safety_wit_39 : algoveri_edmond_karp_safety_wit_39.
Axiom proof_of_algoveri_edmond_karp_safety_wit_40 : algoveri_edmond_karp_safety_wit_40.
Axiom proof_of_algoveri_edmond_karp_safety_wit_41 : algoveri_edmond_karp_safety_wit_41.
Axiom proof_of_algoveri_edmond_karp_entail_wit_1 : algoveri_edmond_karp_entail_wit_1.
Axiom proof_of_algoveri_edmond_karp_entail_wit_2 : algoveri_edmond_karp_entail_wit_2.
Axiom proof_of_algoveri_edmond_karp_entail_wit_3 : algoveri_edmond_karp_entail_wit_3.
Axiom proof_of_algoveri_edmond_karp_entail_wit_4 : algoveri_edmond_karp_entail_wit_4.
Axiom proof_of_algoveri_edmond_karp_entail_wit_5 : algoveri_edmond_karp_entail_wit_5.
Axiom proof_of_algoveri_edmond_karp_entail_wit_6 : algoveri_edmond_karp_entail_wit_6.
Axiom proof_of_algoveri_edmond_karp_entail_wit_7 : algoveri_edmond_karp_entail_wit_7.
Axiom proof_of_algoveri_edmond_karp_entail_wit_8 : algoveri_edmond_karp_entail_wit_8.
Axiom proof_of_algoveri_edmond_karp_entail_wit_9 : algoveri_edmond_karp_entail_wit_9.
Axiom proof_of_algoveri_edmond_karp_entail_wit_10 : algoveri_edmond_karp_entail_wit_10.
Axiom proof_of_algoveri_edmond_karp_entail_wit_11 : algoveri_edmond_karp_entail_wit_11.
Axiom proof_of_algoveri_edmond_karp_entail_wit_12 : algoveri_edmond_karp_entail_wit_12.
Axiom proof_of_algoveri_edmond_karp_entail_wit_13 : algoveri_edmond_karp_entail_wit_13.
Axiom proof_of_algoveri_edmond_karp_entail_wit_14_1 : algoveri_edmond_karp_entail_wit_14_1.
Axiom proof_of_algoveri_edmond_karp_entail_wit_14_2 : algoveri_edmond_karp_entail_wit_14_2.
Axiom proof_of_algoveri_edmond_karp_entail_wit_14_3 : algoveri_edmond_karp_entail_wit_14_3.
Axiom proof_of_algoveri_edmond_karp_entail_wit_15_1 : algoveri_edmond_karp_entail_wit_15_1.
Axiom proof_of_algoveri_edmond_karp_entail_wit_15_2 : algoveri_edmond_karp_entail_wit_15_2.
Axiom proof_of_algoveri_edmond_karp_entail_wit_16 : algoveri_edmond_karp_entail_wit_16.
Axiom proof_of_algoveri_edmond_karp_entail_wit_17_1 : algoveri_edmond_karp_entail_wit_17_1.
Axiom proof_of_algoveri_edmond_karp_entail_wit_17_2 : algoveri_edmond_karp_entail_wit_17_2.
Axiom proof_of_algoveri_edmond_karp_entail_wit_18_1 : algoveri_edmond_karp_entail_wit_18_1.
Axiom proof_of_algoveri_edmond_karp_entail_wit_18_2 : algoveri_edmond_karp_entail_wit_18_2.
Axiom proof_of_algoveri_edmond_karp_entail_wit_19_1 : algoveri_edmond_karp_entail_wit_19_1.
Axiom proof_of_algoveri_edmond_karp_entail_wit_19_2 : algoveri_edmond_karp_entail_wit_19_2.
Axiom proof_of_algoveri_edmond_karp_entail_wit_20_1 : algoveri_edmond_karp_entail_wit_20_1.
Axiom proof_of_algoveri_edmond_karp_entail_wit_20_2 : algoveri_edmond_karp_entail_wit_20_2.
Axiom proof_of_algoveri_edmond_karp_entail_wit_21 : algoveri_edmond_karp_entail_wit_21.
Axiom proof_of_algoveri_edmond_karp_entail_wit_22 : algoveri_edmond_karp_entail_wit_22.
Axiom proof_of_algoveri_edmond_karp_entail_wit_23 : algoveri_edmond_karp_entail_wit_23.
Axiom proof_of_algoveri_edmond_karp_entail_wit_24 : algoveri_edmond_karp_entail_wit_24.
Axiom proof_of_algoveri_edmond_karp_entail_wit_25 : algoveri_edmond_karp_entail_wit_25.
Axiom proof_of_algoveri_edmond_karp_entail_wit_26 : algoveri_edmond_karp_entail_wit_26.
Axiom proof_of_algoveri_edmond_karp_entail_wit_27 : algoveri_edmond_karp_entail_wit_27.
Axiom proof_of_algoveri_edmond_karp_entail_wit_28 : algoveri_edmond_karp_entail_wit_28.
Axiom proof_of_algoveri_edmond_karp_return_wit_1 : algoveri_edmond_karp_return_wit_1.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_1_pure : algoveri_edmond_karp_partial_solve_wit_1_pure.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_1 : algoveri_edmond_karp_partial_solve_wit_1.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_2 : algoveri_edmond_karp_partial_solve_wit_2.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_3 : algoveri_edmond_karp_partial_solve_wit_3.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_4 : algoveri_edmond_karp_partial_solve_wit_4.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_5 : algoveri_edmond_karp_partial_solve_wit_5.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_6 : algoveri_edmond_karp_partial_solve_wit_6.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_7_pure : algoveri_edmond_karp_partial_solve_wit_7_pure.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_7 : algoveri_edmond_karp_partial_solve_wit_7.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_8_pure : algoveri_edmond_karp_partial_solve_wit_8_pure.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_8 : algoveri_edmond_karp_partial_solve_wit_8.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_9 : algoveri_edmond_karp_partial_solve_wit_9.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_10 : algoveri_edmond_karp_partial_solve_wit_10.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_11 : algoveri_edmond_karp_partial_solve_wit_11.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_12 : algoveri_edmond_karp_partial_solve_wit_12.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_13 : algoveri_edmond_karp_partial_solve_wit_13.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_14 : algoveri_edmond_karp_partial_solve_wit_14.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_15 : algoveri_edmond_karp_partial_solve_wit_15.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_16 : algoveri_edmond_karp_partial_solve_wit_16.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_17 : algoveri_edmond_karp_partial_solve_wit_17.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_18 : algoveri_edmond_karp_partial_solve_wit_18.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_19 : algoveri_edmond_karp_partial_solve_wit_19.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_20_pure : algoveri_edmond_karp_partial_solve_wit_20_pure.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_20 : algoveri_edmond_karp_partial_solve_wit_20.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_21_pure : algoveri_edmond_karp_partial_solve_wit_21_pure.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_21 : algoveri_edmond_karp_partial_solve_wit_21.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_22 : algoveri_edmond_karp_partial_solve_wit_22.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_23 : algoveri_edmond_karp_partial_solve_wit_23.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_24 : algoveri_edmond_karp_partial_solve_wit_24.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_25 : algoveri_edmond_karp_partial_solve_wit_25.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_26 : algoveri_edmond_karp_partial_solve_wit_26.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_27 : algoveri_edmond_karp_partial_solve_wit_27.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_28 : algoveri_edmond_karp_partial_solve_wit_28.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_29 : algoveri_edmond_karp_partial_solve_wit_29.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_30 : algoveri_edmond_karp_partial_solve_wit_30.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_31 : algoveri_edmond_karp_partial_solve_wit_31.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_32 : algoveri_edmond_karp_partial_solve_wit_32.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_33 : algoveri_edmond_karp_partial_solve_wit_33.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_34 : algoveri_edmond_karp_partial_solve_wit_34.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_35_pure : algoveri_edmond_karp_partial_solve_wit_35_pure.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_35 : algoveri_edmond_karp_partial_solve_wit_35.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_36_pure : algoveri_edmond_karp_partial_solve_wit_36_pure.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_36 : algoveri_edmond_karp_partial_solve_wit_36.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_37_pure : algoveri_edmond_karp_partial_solve_wit_37_pure.
Axiom proof_of_algoveri_edmond_karp_partial_solve_wit_37 : algoveri_edmond_karp_partial_solve_wit_37.

End VC_Correct.
