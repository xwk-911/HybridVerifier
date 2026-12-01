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
Require Import PVbenchAlgoVeri.AlgoVeri.max_matching.rocq.operational.
Require Import PVbenchAlgoVeri.AlgoVeri.max_matching.rocq.operational.
Local Open Scope sac.

(*----- Function algoveri_max_matching -----*)

Definition algoveri_max_matching_safety_wit_1 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_2 right_size_pre )
  **  ((( &( "match_r" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval (left_size_pre * right_size_pre ) (Zeros ((left_size_pre * right_size_pre ))) )
  **  ((( &( "adj" ) )) # Ptr  |-> retval)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_max_matching_safety_wit_2 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_1: (@list Z)) (i: Z) (adj: Z) (match_r: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i < m_pre)) (PreH11 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 )) (PreH12 : (0 <= (Znth (i) (us) (0)))) (PreH13 : ((Znth (i) (us) (0)) < left_size_pre)) (PreH14 : (0 <= (Znth (i) (vs) (0)))) (PreH15 : ((Znth (i) (vs) (0)) < right_size_pre)) (PreH16 : (0 <= (((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ))) (PreH17 : ((((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ) < (left_size_pre * right_size_pre ))) ,
  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_1 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.undef_full match_r right_size_pre )
|--
  “ ((((Znth i us 0) * right_size_pre ) + (Znth i vs 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i us 0) * right_size_pre ) + (Znth i vs 0) )) ”
.

Definition algoveri_max_matching_safety_wit_3 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_1: (@list Z)) (i: Z) (adj: Z) (match_r: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i < m_pre)) (PreH11 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 )) (PreH12 : (0 <= (Znth (i) (us) (0)))) (PreH13 : ((Znth (i) (us) (0)) < left_size_pre)) (PreH14 : (0 <= (Znth (i) (vs) (0)))) (PreH15 : ((Znth (i) (vs) (0)) < right_size_pre)) (PreH16 : (0 <= (((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ))) (PreH17 : ((((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ) < (left_size_pre * right_size_pre ))) ,
  (IntArray.full u_pre m_pre us )
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_1 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.undef_full match_r right_size_pre )
|--
  “ (((Znth i us 0) * right_size_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i us 0) * right_size_pre )) ”
.

Definition algoveri_max_matching_safety_wit_4 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_1: (@list Z)) (i: Z) (adj: Z) (match_r: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i < m_pre)) (PreH11 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 )) (PreH12 : (0 <= (Znth (i) (us) (0)))) (PreH13 : ((Znth (i) (us) (0)) < left_size_pre)) (PreH14 : (0 <= (Znth (i) (vs) (0)))) (PreH15 : ((Znth (i) (vs) (0)) < right_size_pre)) (PreH16 : (0 <= (((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ))) (PreH17 : ((((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ) < (left_size_pre * right_size_pre ))) ,
  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_1 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.undef_full match_r right_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_max_matching_safety_wit_5 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_1: (@list Z)) (i: Z) (adj: Z) (match_r: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i < m_pre)) (PreH11 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 )) (PreH12 : (0 <= (Znth (i) (us) (0)))) (PreH13 : ((Znth (i) (us) (0)) < left_size_pre)) (PreH14 : (0 <= (Znth (i) (vs) (0)))) (PreH15 : ((Znth (i) (vs) (0)) < right_size_pre)) (PreH16 : (0 <= (((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ))) (PreH17 : ((((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ) < (left_size_pre * right_size_pre ))) ,
  (IntArray.full adj (left_size_pre * right_size_pre ) (replace_Znth ((((Znth i us 0) * right_size_pre ) + (Znth i vs 0) )) (1) (mm_matrix_1)) )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.undef_full match_r right_size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition algoveri_max_matching_safety_wit_6 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_2: (@list Z)) (adj: Z) (match_r: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_2 )) ,
  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_2 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.undef_full match_r right_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_max_matching_safety_wit_7 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_2: (@list Z)) (match_r: Z) (adj: Z) (mm_matrix_3: (@list Z)) (r: Z) (PreH1 : (r < right_size_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= r)) (PreH11 : (r <= right_size_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_3 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) (PreH21 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_2 )) ,
  (IntArray.full match_r (r + 1 ) (app ((Unseen (r))) ((cons ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg match_r (r + 1 ) right_size_pre )
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_3 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
|--
  “ ((r + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition algoveri_max_matching_safety_wit_8 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_2: (@list Z)) (match_r: Z) (adj: Z) (mm_matrix_3: (@list Z)) (r: Z) (PreH1 : (r < right_size_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= r)) (PreH11 : (r <= right_size_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_3 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) (PreH21 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_2 )) ,
  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_3 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r r (Unseen (r)) )
  **  (IntArray.undef_seg match_r r right_size_pre )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition algoveri_max_matching_safety_wit_9 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_2: (@list Z)) (match_r: Z) (adj: Z) (mm_matrix_3: (@list Z)) (r: Z) (PreH1 : (r < right_size_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= r)) (PreH11 : (r <= right_size_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_3 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) (PreH21 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_2 )) ,
  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_3 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r r (Unseen (r)) )
  **  (IntArray.undef_seg match_r r right_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_max_matching_safety_wit_10 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_4: (@list Z)) (adj: Z) (match_r: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_4 )) ,
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_4 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre (Unseen (right_size_pre)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_max_matching_safety_wit_11 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_4: (@list Z)) (adj: Z) (match_r: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_4 )) ,
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "result" ) )) # Int  |-> 0)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_4 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre (Unseen (right_size_pre)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_max_matching_safety_wit_12 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (adj: Z) (match_r: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= left)) (PreH10 : (left < left_size_pre)) (PreH11 : (0 <= result)) (PreH12 : (result <= left)) (PreH13 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  ((( &( "augment_right" ) )) # Int  |->_)
  **  ((( &( "top" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval_4 right_size_pre )
  **  ((( &( "parent_right" ) )) # Ptr  |-> retval_4)
  **  (IntArray.undef_full retval_3 left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 left_size_pre )
  **  ((( &( "stack_left" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval right_size_pre (Zeros (right_size_pre)) )
  **  ((( &( "seen" ) )) # Ptr  |-> retval)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition algoveri_max_matching_safety_wit_13 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (adj: Z) (match_r: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= left)) (PreH10 : (left < left_size_pre)) (PreH11 : (0 <= result)) (PreH12 : (result <= left)) (PreH13 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  ((( &( "augment_right" ) )) # Int  |->_)
  **  ((( &( "top" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval_4 right_size_pre )
  **  ((( &( "parent_right" ) )) # Ptr  |-> retval_4)
  **  (IntArray.undef_full retval_3 left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 left_size_pre )
  **  ((( &( "stack_left" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval right_size_pre (Zeros (right_size_pre)) )
  **  ((( &( "seen" ) )) # Ptr  |-> retval)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_max_matching_safety_wit_14 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (adj: Z) (match_r: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= left)) (PreH10 : (left < left_size_pre)) (PreH11 : (0 <= result)) (PreH12 : (result <= left)) (PreH13 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  ((( &( "top" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_4 right_size_pre )
  **  ((( &( "parent_right" ) )) # Ptr  |-> retval_4)
  **  (IntArray.undef_full retval_3 left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 left_size_pre )
  **  ((( &( "stack_left" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval right_size_pre (Zeros (right_size_pre)) )
  **  ((( &( "seen" ) )) # Ptr  |-> retval)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_max_matching_safety_wit_15 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (adj: Z) (match_r: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= left)) (PreH10 : (left < left_size_pre)) (PreH11 : (0 <= result)) (PreH12 : (result <= left)) (PreH13 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "augment_right" ) )) # Int  |-> (-1))
  **  ((( &( "top" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval_4 right_size_pre )
  **  ((( &( "parent_right" ) )) # Ptr  |-> retval_4)
  **  (IntArray.undef_full retval_3 left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 left_size_pre )
  **  ((( &( "stack_left" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval right_size_pre (Zeros (right_size_pre)) )
  **  ((( &( "seen" ) )) # Ptr  |-> retval)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_max_matching_safety_wit_16 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (parent_right: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (match_r: Z) (adj: Z) (i: Z) (result_2: Z) (left_2: Z) (augment_right: Z) (top: Z) (PreH1 : (i < right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left_2)) (PreH15 : (left_2 < left_size_pre)) (PreH16 : (0 <= result_2)) (PreH17 : (result_2 <= left_2)) (PreH18 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (top = 0)) (PreH20 : (augment_right = (-1))) (PreH21 : (0 <= i)) (PreH22 : (i <= right_size_pre)) (PreH23 : (0 <= left_size_pre)) (PreH24 : (left_size_pre <= 1000)) (PreH25 : (0 <= right_size_pre)) (PreH26 : (right_size_pre <= 1000)) (PreH27 : (0 <= m_pre)) (PreH28 : (m_pre <= INT_MAX)) (PreH29 : (m_pre = (Zlength (us)))) (PreH30 : (Inputs left_size_pre right_size_pre us vs )) (PreH31 : (0 <= left)) (PreH32 : (left < left_size_pre)) (PreH33 : (0 <= result)) (PreH34 : (result <= left)) (PreH35 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  (IntArray.full parent_right (i + 1 ) (app ((Unseen (i))) ((cons ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg parent_right (i + 1 ) right_size_pre )
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left_2)
  **  ((( &( "result" ) )) # Int  |-> result_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre (Zeros (right_size_pre)) )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.undef_full stack_left left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.undef_full stack_next left_size_pre )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition algoveri_max_matching_safety_wit_17 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (parent_right: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (match_r: Z) (adj: Z) (i: Z) (result_2: Z) (left_2: Z) (augment_right: Z) (top: Z) (PreH1 : (i < right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left_2)) (PreH15 : (left_2 < left_size_pre)) (PreH16 : (0 <= result_2)) (PreH17 : (result_2 <= left_2)) (PreH18 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (top = 0)) (PreH20 : (augment_right = (-1))) (PreH21 : (0 <= i)) (PreH22 : (i <= right_size_pre)) (PreH23 : (0 <= left_size_pre)) (PreH24 : (left_size_pre <= 1000)) (PreH25 : (0 <= right_size_pre)) (PreH26 : (right_size_pre <= 1000)) (PreH27 : (0 <= m_pre)) (PreH28 : (m_pre <= INT_MAX)) (PreH29 : (m_pre = (Zlength (us)))) (PreH30 : (Inputs left_size_pre right_size_pre us vs )) (PreH31 : (0 <= left)) (PreH32 : (left < left_size_pre)) (PreH33 : (0 <= result)) (PreH34 : (result <= left)) (PreH35 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left_2)
  **  ((( &( "result" ) )) # Int  |-> result_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre (Zeros (right_size_pre)) )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.undef_full stack_left left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.undef_full stack_next left_size_pre )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right i (Unseen (i)) )
  **  (IntArray.undef_seg parent_right i right_size_pre )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition algoveri_max_matching_safety_wit_18 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (parent_right: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (match_r: Z) (adj: Z) (i: Z) (result_2: Z) (left_2: Z) (augment_right: Z) (top: Z) (PreH1 : (i < right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left_2)) (PreH15 : (left_2 < left_size_pre)) (PreH16 : (0 <= result_2)) (PreH17 : (result_2 <= left_2)) (PreH18 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (top = 0)) (PreH20 : (augment_right = (-1))) (PreH21 : (0 <= i)) (PreH22 : (i <= right_size_pre)) (PreH23 : (0 <= left_size_pre)) (PreH24 : (left_size_pre <= 1000)) (PreH25 : (0 <= right_size_pre)) (PreH26 : (right_size_pre <= 1000)) (PreH27 : (0 <= m_pre)) (PreH28 : (m_pre <= INT_MAX)) (PreH29 : (m_pre = (Zlength (us)))) (PreH30 : (Inputs left_size_pre right_size_pre us vs )) (PreH31 : (0 <= left)) (PreH32 : (left < left_size_pre)) (PreH33 : (0 <= result)) (PreH34 : (result <= left)) (PreH35 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left_2)
  **  ((( &( "result" ) )) # Int  |-> result_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre (Zeros (right_size_pre)) )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.undef_full stack_left left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.undef_full stack_next left_size_pre )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right i (Unseen (i)) )
  **  (IntArray.undef_seg parent_right i right_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_max_matching_safety_wit_19 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (top = 0)) (PreH19 : (augment_right = (-1))) ,
  (IntArray.full stack_left (0 + 1 ) (app (EmptyInts) ((cons (left) ((@nil Z))))) )
  **  (IntArray.undef_seg stack_left (0 + 1 ) left_size_pre )
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre (Zeros (right_size_pre)) )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre (Unseen (right_size_pre)) )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next 0 EmptyInts )
  **  (IntArray.undef_seg stack_next 0 left_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_max_matching_safety_wit_20 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (top = 0)) (PreH19 : (augment_right = (-1))) ,
  (IntArray.full stack_next (0 + 1 ) (app (EmptyInts) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg stack_next (0 + 1 ) left_size_pre )
  **  (IntArray.full stack_left (0 + 1 ) (app (EmptyInts) ((cons (left) ((@nil Z))))) )
  **  (IntArray.undef_seg stack_left (0 + 1 ) left_size_pre )
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre (Zeros (right_size_pre)) )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre (Unseen (right_size_pre)) )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
|--
  “ ((top + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (top + 1 )) ”
.

Definition algoveri_max_matching_safety_wit_21 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top: Z) (augment_right: Z) (left: Z) (result: Z) (stack_next: Z) (stack_left: Z) (parent_right: Z) (seen: Z) (match_r: Z) (adj: Z) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (result_2: Z) (left_2: Z) (augment_right_2: Z) (top_2: Z) (PreH1 : (0 <= top_2)) (PreH2 : (top_2 <= left_size_pre)) (PreH3 : ((-1) <= augment_right_2)) (PreH4 : (augment_right_2 < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left_2)) (PreH14 : (left_2 < left_size_pre)) (PreH15 : (0 <= result_2)) (PreH16 : (result_2 <= left_2)) (PreH17 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top_2)) (PreH19 : (top_2 <= left_size_pre)) (PreH20 : ((-1) <= augment_right_2)) (PreH21 : (augment_right_2 < right_size_pre)) (PreH22 : (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right_2 )) (PreH23 : (0 <= top)) (PreH24 : (top <= left_size_pre)) (PreH25 : ((-1) <= augment_right)) (PreH26 : (augment_right < right_size_pre)) (PreH27 : (0 <= left_size_pre)) (PreH28 : (left_size_pre <= 1000)) (PreH29 : (0 <= right_size_pre)) (PreH30 : (right_size_pre <= 1000)) (PreH31 : (0 <= m_pre)) (PreH32 : (m_pre <= INT_MAX)) (PreH33 : (m_pre = (Zlength (us)))) (PreH34 : (Inputs left_size_pre right_size_pre us vs )) (PreH35 : (0 <= left)) (PreH36 : (left < left_size_pre)) (PreH37 : (0 <= result)) (PreH38 : (result <= left)) (PreH39 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH40 : (top = 0)) (PreH41 : (augment_right = (-1))) ,
  ((( &( "top" ) )) # Int  |-> top_2)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right_2)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left_2)
  **  ((( &( "result" ) )) # Int  |-> result_2)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_11 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.full stack_left top_2 mm_stack_12 )
  **  (IntArray.undef_seg stack_left top_2 left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next top_2 mm_steps_13 )
  **  (IntArray.undef_seg stack_next top_2 left_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_max_matching_safety_wit_22 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top: Z) (augment_right: Z) (left: Z) (result: Z) (stack_next: Z) (stack_left: Z) (parent_right: Z) (seen: Z) (match_r: Z) (adj: Z) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (result_2: Z) (left_2: Z) (augment_right_2: Z) (top_2: Z) (PreH1 : (top_2 > 0)) (PreH2 : (0 <= top_2)) (PreH3 : (top_2 <= left_size_pre)) (PreH4 : ((-1) <= augment_right_2)) (PreH5 : (augment_right_2 < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left_2)) (PreH15 : (left_2 < left_size_pre)) (PreH16 : (0 <= result_2)) (PreH17 : (result_2 <= left_2)) (PreH18 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top_2)) (PreH20 : (top_2 <= left_size_pre)) (PreH21 : ((-1) <= augment_right_2)) (PreH22 : (augment_right_2 < right_size_pre)) (PreH23 : (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right_2 )) (PreH24 : (0 <= top)) (PreH25 : (top <= left_size_pre)) (PreH26 : ((-1) <= augment_right)) (PreH27 : (augment_right < right_size_pre)) (PreH28 : (0 <= left_size_pre)) (PreH29 : (left_size_pre <= 1000)) (PreH30 : (0 <= right_size_pre)) (PreH31 : (right_size_pre <= 1000)) (PreH32 : (0 <= m_pre)) (PreH33 : (m_pre <= INT_MAX)) (PreH34 : (m_pre = (Zlength (us)))) (PreH35 : (Inputs left_size_pre right_size_pre us vs )) (PreH36 : (0 <= left)) (PreH37 : (left < left_size_pre)) (PreH38 : (0 <= result)) (PreH39 : (result <= left)) (PreH40 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH41 : (top = 0)) (PreH42 : (augment_right = (-1))) ,
  ((( &( "top" ) )) # Int  |-> top_2)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right_2)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left_2)
  **  ((( &( "result" ) )) # Int  |-> result_2)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_11 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.full stack_left top_2 mm_stack_12 )
  **  (IntArray.undef_seg stack_left top_2 left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next top_2 mm_steps_13 )
  **  (IntArray.undef_seg stack_next top_2 left_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_max_matching_safety_wit_23 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top)) (PreH19 : (top <= left_size_pre)) (PreH20 : ((-1) <= augment_right)) (PreH21 : (augment_right < right_size_pre)) (PreH22 : (0 < top)) (PreH23 : (augment_right = (-1))) (PreH24 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH25 : (0 <= (Znth ((top - 1 )) (mm_stack_12) (0)))) (PreH26 : ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left)) (PreH27 : (0 <= (Znth ((top - 1 )) (mm_steps_13) (0)))) (PreH28 : ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre)) ,
  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_11 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.full stack_left top mm_stack_12 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next top mm_steps_13 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ ((top - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (top - 1 )) ”
.

Definition algoveri_max_matching_safety_wit_24 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top)) (PreH19 : (top <= left_size_pre)) (PreH20 : ((-1) <= augment_right)) (PreH21 : (augment_right < right_size_pre)) (PreH22 : (0 < top)) (PreH23 : (augment_right = (-1))) (PreH24 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH25 : (0 <= (Znth ((top - 1 )) (mm_stack_12) (0)))) (PreH26 : ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left)) (PreH27 : (0 <= (Znth ((top - 1 )) (mm_steps_13) (0)))) (PreH28 : ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre)) ,
  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_11 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.full stack_left top mm_stack_12 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next top mm_steps_13 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_max_matching_safety_wit_25 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top)) (PreH19 : (top <= left_size_pre)) (PreH20 : ((-1) <= augment_right)) (PreH21 : (augment_right < right_size_pre)) (PreH22 : (0 < top)) (PreH23 : (augment_right = (-1))) (PreH24 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH25 : (0 <= (Znth ((top - 1 )) (mm_stack_12) (0)))) (PreH26 : ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left)) (PreH27 : (0 <= (Znth ((top - 1 )) (mm_steps_13) (0)))) (PreH28 : ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre)) ,
  ((( &( "advanced" ) )) # Int  |->_)
  **  (IntArray.full stack_left top mm_stack_12 )
  **  ((( &( "x" ) )) # Int  |-> (Znth (top - 1 ) mm_stack_12 0))
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_11 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next top mm_steps_13 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_max_matching_safety_wit_26 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top)) (PreH19 : (top <= left_size_pre)) (PreH20 : ((-1) <= augment_right)) (PreH21 : (augment_right < right_size_pre)) (PreH22 : (0 < top)) (PreH23 : (augment_right = (-1))) (PreH24 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH25 : (0 <= (Znth ((top - 1 )) (mm_stack_12) (0)))) (PreH26 : ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left)) (PreH27 : (0 <= (Znth ((top - 1 )) (mm_steps_13) (0)))) (PreH28 : ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre)) ,
  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "advanced" ) )) # Int  |-> 0)
  **  (IntArray.full stack_left top mm_stack_12 )
  **  ((( &( "x" ) )) # Int  |-> (Znth (top - 1 ) mm_stack_12 0))
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_11 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next top mm_steps_13 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ ((top - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (top - 1 )) ”
.

Definition algoveri_max_matching_safety_wit_27 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top)) (PreH19 : (top <= left_size_pre)) (PreH20 : ((-1) <= augment_right)) (PreH21 : (augment_right < right_size_pre)) (PreH22 : (0 < top)) (PreH23 : (augment_right = (-1))) (PreH24 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH25 : (0 <= (Znth ((top - 1 )) (mm_stack_12) (0)))) (PreH26 : ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left)) (PreH27 : (0 <= (Znth ((top - 1 )) (mm_steps_13) (0)))) (PreH28 : ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre)) ,
  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "advanced" ) )) # Int  |-> 0)
  **  (IntArray.full stack_left top mm_stack_12 )
  **  ((( &( "x" ) )) # Int  |-> (Znth (top - 1 ) mm_stack_12 0))
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_11 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next top mm_steps_13 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_max_matching_safety_wit_28 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top_2: Z) (augment_right: Z) (left: Z) (result: Z) (stack_next: Z) (stack_left: Z) (parent_right: Z) (seen: Z) (match_r: Z) (adj: Z) (r: Z) (advanced: Z) (x: Z) (result_2: Z) (left_2: Z) (augment_right_2: Z) (top: Z) (mm_seen_values_15: (@list Z)) (mm_parents_16: (@list Z)) (mm_stack_17: (@list Z)) (mm_steps_18: (@list Z)) (mm_finished_19: (@list Z)) (PreH1 : (r < right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right_2)) (PreH5 : (augment_right_2 < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left_2)) (PreH15 : (left_2 < left_size_pre)) (PreH16 : (0 <= result_2)) (PreH17 : (result_2 <= left_2)) (PreH18 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top)) (PreH20 : (top <= left_size_pre)) (PreH21 : ((-1) <= augment_right_2)) (PreH22 : (augment_right_2 < right_size_pre)) (PreH23 : (0 < top)) (PreH24 : (0 <= x)) (PreH25 : (x <= left_2)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right_2 = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r <= right_size_pre)) (PreH30 : (RowState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_15 mm_parents_16 mm_stack_17 mm_steps_18 mm_finished_19 x r )) (PreH31 : (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH32 : (StackSize mm_stack_12 top )) (PreH33 : (0 <= top_2)) (PreH34 : (top_2 <= left_size_pre)) (PreH35 : ((-1) <= augment_right)) (PreH36 : (augment_right < right_size_pre)) (PreH37 : (0 <= left_size_pre)) (PreH38 : (left_size_pre <= 1000)) (PreH39 : (0 <= right_size_pre)) (PreH40 : (right_size_pre <= 1000)) (PreH41 : (0 <= m_pre)) (PreH42 : (m_pre <= INT_MAX)) (PreH43 : (m_pre = (Zlength (us)))) (PreH44 : (Inputs left_size_pre right_size_pre us vs )) (PreH45 : (0 <= left)) (PreH46 : (left < left_size_pre)) (PreH47 : (0 <= result)) (PreH48 : (result <= left)) (PreH49 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH50 : (0 <= top_2)) (PreH51 : (top_2 <= left_size_pre)) (PreH52 : ((-1) <= augment_right)) (PreH53 : (augment_right < right_size_pre)) (PreH54 : (0 < top_2)) (PreH55 : (augment_right = (-1))) (PreH56 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH57 : (0 <= (Znth ((top_2 - 1 )) (mm_stack_12) (0)))) (PreH58 : ((Znth ((top_2 - 1 )) (mm_stack_12) (0)) <= left)) (PreH59 : (0 <= (Znth ((top_2 - 1 )) (mm_steps_13) (0)))) (PreH60 : ((Znth ((top_2 - 1 )) (mm_steps_13) (0)) <= right_size_pre)) ,
  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right_2)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left_2)
  **  ((( &( "result" ) )) # Int  |-> result_2)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "advanced" ) )) # Int  |-> advanced)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre mm_seen_values_15 )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_16 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.full stack_left top mm_stack_17 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next top mm_steps_18 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ ((top - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (top - 1 )) ”
.

Definition algoveri_max_matching_safety_wit_29 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (stack_next: Z) (stack_left: Z) (parent_right: Z) (seen: Z) (match_r: Z) (adj: Z) (r: Z) (advanced: Z) (x: Z) (result_2: Z) (left_2: Z) (augment_right_2: Z) (top_2: Z) (mm_seen_values_15: (@list Z)) (mm_parents_16: (@list Z)) (mm_stack_17: (@list Z)) (mm_steps_18: (@list Z)) (mm_finished_19: (@list Z)) (PreH1 : (r < right_size_pre)) (PreH2 : (0 <= top_2)) (PreH3 : (top_2 <= left_size_pre)) (PreH4 : ((-1) <= augment_right_2)) (PreH5 : (augment_right_2 < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left_2)) (PreH15 : (left_2 < left_size_pre)) (PreH16 : (0 <= result_2)) (PreH17 : (result_2 <= left_2)) (PreH18 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top_2)) (PreH20 : (top_2 <= left_size_pre)) (PreH21 : ((-1) <= augment_right_2)) (PreH22 : (augment_right_2 < right_size_pre)) (PreH23 : (0 < top_2)) (PreH24 : (0 <= x)) (PreH25 : (x <= left_2)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right_2 = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r <= right_size_pre)) (PreH30 : (RowState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_15 mm_parents_16 mm_stack_17 mm_steps_18 mm_finished_19 x r )) (PreH31 : (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH32 : (StackSize mm_stack_12 top_2 )) (PreH33 : (0 <= top)) (PreH34 : (top <= left_size_pre)) (PreH35 : ((-1) <= augment_right)) (PreH36 : (augment_right < right_size_pre)) (PreH37 : (0 <= left_size_pre)) (PreH38 : (left_size_pre <= 1000)) (PreH39 : (0 <= right_size_pre)) (PreH40 : (right_size_pre <= 1000)) (PreH41 : (0 <= m_pre)) (PreH42 : (m_pre <= INT_MAX)) (PreH43 : (m_pre = (Zlength (us)))) (PreH44 : (Inputs left_size_pre right_size_pre us vs )) (PreH45 : (0 <= left)) (PreH46 : (left < left_size_pre)) (PreH47 : (0 <= result)) (PreH48 : (result <= left)) (PreH49 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH50 : (0 <= top)) (PreH51 : (top <= left_size_pre)) (PreH52 : ((-1) <= augment_right)) (PreH53 : (augment_right < right_size_pre)) (PreH54 : (0 < top)) (PreH55 : (augment_right = (-1))) (PreH56 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH57 : (0 <= (Znth ((top - 1 )) (mm_stack_12) (0)))) (PreH58 : ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left)) (PreH59 : (0 <= (Znth ((top - 1 )) (mm_steps_13) (0)))) (PreH60 : ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre)) ,
  ((( &( "top" ) )) # Int  |-> top_2)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right_2)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left_2)
  **  ((( &( "result" ) )) # Int  |-> result_2)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "advanced" ) )) # Int  |-> advanced)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre mm_seen_values_15 )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_16 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.full stack_left top_2 mm_stack_17 )
  **  (IntArray.undef_seg stack_left top_2 left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next top_2 mm_steps_18 )
  **  (IntArray.undef_seg stack_next top_2 left_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_max_matching_safety_wit_30 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (stack_next: Z) (stack_left: Z) (parent_right: Z) (seen: Z) (match_r: Z) (adj: Z) (r: Z) (advanced: Z) (x: Z) (result_2: Z) (left_2: Z) (augment_right_2: Z) (top_2: Z) (mm_seen_values_15: (@list Z)) (mm_parents_16: (@list Z)) (mm_stack_17: (@list Z)) (mm_steps_18: (@list Z)) (mm_finished_19: (@list Z)) (PreH1 : (r < right_size_pre)) (PreH2 : (0 <= top_2)) (PreH3 : (top_2 <= left_size_pre)) (PreH4 : ((-1) <= augment_right_2)) (PreH5 : (augment_right_2 < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left_2)) (PreH15 : (left_2 < left_size_pre)) (PreH16 : (0 <= result_2)) (PreH17 : (result_2 <= left_2)) (PreH18 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top_2)) (PreH20 : (top_2 <= left_size_pre)) (PreH21 : ((-1) <= augment_right_2)) (PreH22 : (augment_right_2 < right_size_pre)) (PreH23 : (0 < top_2)) (PreH24 : (0 <= x)) (PreH25 : (x <= left_2)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right_2 = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r <= right_size_pre)) (PreH30 : (RowState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_15 mm_parents_16 mm_stack_17 mm_steps_18 mm_finished_19 x r )) (PreH31 : (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH32 : (StackSize mm_stack_12 top_2 )) (PreH33 : (0 <= top)) (PreH34 : (top <= left_size_pre)) (PreH35 : ((-1) <= augment_right)) (PreH36 : (augment_right < right_size_pre)) (PreH37 : (0 <= left_size_pre)) (PreH38 : (left_size_pre <= 1000)) (PreH39 : (0 <= right_size_pre)) (PreH40 : (right_size_pre <= 1000)) (PreH41 : (0 <= m_pre)) (PreH42 : (m_pre <= INT_MAX)) (PreH43 : (m_pre = (Zlength (us)))) (PreH44 : (Inputs left_size_pre right_size_pre us vs )) (PreH45 : (0 <= left)) (PreH46 : (left < left_size_pre)) (PreH47 : (0 <= result)) (PreH48 : (result <= left)) (PreH49 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH50 : (0 <= top)) (PreH51 : (top <= left_size_pre)) (PreH52 : ((-1) <= augment_right)) (PreH53 : (augment_right < right_size_pre)) (PreH54 : (0 < top)) (PreH55 : (augment_right = (-1))) (PreH56 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH57 : (0 <= (Znth ((top - 1 )) (mm_stack_12) (0)))) (PreH58 : ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left)) (PreH59 : (0 <= (Znth ((top - 1 )) (mm_steps_13) (0)))) (PreH60 : ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre)) ,
  ((( &( "top" ) )) # Int  |-> top_2)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right_2)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left_2)
  **  ((( &( "result" ) )) # Int  |-> result_2)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "advanced" ) )) # Int  |-> advanced)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre mm_seen_values_15 )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_16 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.full stack_left top_2 mm_stack_17 )
  **  (IntArray.undef_seg stack_left top_2 left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next top_2 mm_steps_18 )
  **  (IntArray.undef_seg stack_next top_2 left_size_pre )
|--
  “ ((r + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition algoveri_max_matching_safety_wit_31 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (stack_next: Z) (stack_left: Z) (parent_right: Z) (seen: Z) (match_r: Z) (adj: Z) (r: Z) (advanced: Z) (x: Z) (result_2: Z) (left_2: Z) (augment_right_2: Z) (top_2: Z) (mm_seen_values_15: (@list Z)) (mm_parents_16: (@list Z)) (mm_stack_17: (@list Z)) (mm_steps_18: (@list Z)) (mm_finished_19: (@list Z)) (PreH1 : (r < right_size_pre)) (PreH2 : (0 <= top_2)) (PreH3 : (top_2 <= left_size_pre)) (PreH4 : ((-1) <= augment_right_2)) (PreH5 : (augment_right_2 < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left_2)) (PreH15 : (left_2 < left_size_pre)) (PreH16 : (0 <= result_2)) (PreH17 : (result_2 <= left_2)) (PreH18 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top_2)) (PreH20 : (top_2 <= left_size_pre)) (PreH21 : ((-1) <= augment_right_2)) (PreH22 : (augment_right_2 < right_size_pre)) (PreH23 : (0 < top_2)) (PreH24 : (0 <= x)) (PreH25 : (x <= left_2)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right_2 = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r <= right_size_pre)) (PreH30 : (RowState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_15 mm_parents_16 mm_stack_17 mm_steps_18 mm_finished_19 x r )) (PreH31 : (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH32 : (StackSize mm_stack_12 top_2 )) (PreH33 : (0 <= top)) (PreH34 : (top <= left_size_pre)) (PreH35 : ((-1) <= augment_right)) (PreH36 : (augment_right < right_size_pre)) (PreH37 : (0 <= left_size_pre)) (PreH38 : (left_size_pre <= 1000)) (PreH39 : (0 <= right_size_pre)) (PreH40 : (right_size_pre <= 1000)) (PreH41 : (0 <= m_pre)) (PreH42 : (m_pre <= INT_MAX)) (PreH43 : (m_pre = (Zlength (us)))) (PreH44 : (Inputs left_size_pre right_size_pre us vs )) (PreH45 : (0 <= left)) (PreH46 : (left < left_size_pre)) (PreH47 : (0 <= result)) (PreH48 : (result <= left)) (PreH49 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH50 : (0 <= top)) (PreH51 : (top <= left_size_pre)) (PreH52 : ((-1) <= augment_right)) (PreH53 : (augment_right < right_size_pre)) (PreH54 : (0 < top)) (PreH55 : (augment_right = (-1))) (PreH56 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH57 : (0 <= (Znth ((top - 1 )) (mm_stack_12) (0)))) (PreH58 : ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left)) (PreH59 : (0 <= (Znth ((top - 1 )) (mm_steps_13) (0)))) (PreH60 : ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre)) ,
  ((( &( "top" ) )) # Int  |-> top_2)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right_2)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left_2)
  **  ((( &( "result" ) )) # Int  |-> result_2)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "advanced" ) )) # Int  |-> advanced)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre mm_seen_values_15 )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_16 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.full stack_left top_2 mm_stack_17 )
  **  (IntArray.undef_seg stack_left top_2 left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next top_2 mm_steps_18 )
  **  (IntArray.undef_seg stack_next top_2 left_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_max_matching_safety_wit_32 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_20: (@list Z)) (mm_parents_21: (@list Z)) (mm_stack_22: (@list Z)) (mm_steps_23: (@list Z)) (mm_finished_24: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top)) (PreH19 : (top <= left_size_pre)) (PreH20 : ((-1) <= augment_right)) (PreH21 : (augment_right < right_size_pre)) (PreH22 : (0 < top)) (PreH23 : (0 <= x)) (PreH24 : (x <= left)) (PreH25 : (advanced = 0)) (PreH26 : (augment_right = (-1))) (PreH27 : (0 <= r)) (PreH28 : (r < right_size_pre)) (PreH29 : (0 <= ((x * right_size_pre ) + r ))) (PreH30 : (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre ))) (PreH31 : (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r )) (PreH32 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH33 : (StackSize mm_stack_12 top )) ,
  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "advanced" ) )) # Int  |-> advanced)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre mm_seen_values_20 )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_21 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.full stack_left top mm_stack_22 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next top mm_steps_23 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ (((x * right_size_pre ) + r ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((x * right_size_pre ) + r )) ”
.

Definition algoveri_max_matching_safety_wit_33 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_20: (@list Z)) (mm_parents_21: (@list Z)) (mm_stack_22: (@list Z)) (mm_steps_23: (@list Z)) (mm_finished_24: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top)) (PreH19 : (top <= left_size_pre)) (PreH20 : ((-1) <= augment_right)) (PreH21 : (augment_right < right_size_pre)) (PreH22 : (0 < top)) (PreH23 : (0 <= x)) (PreH24 : (x <= left)) (PreH25 : (advanced = 0)) (PreH26 : (augment_right = (-1))) (PreH27 : (0 <= r)) (PreH28 : (r < right_size_pre)) (PreH29 : (0 <= ((x * right_size_pre ) + r ))) (PreH30 : (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre ))) (PreH31 : (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r )) (PreH32 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH33 : (StackSize mm_stack_12 top )) ,
  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "advanced" ) )) # Int  |-> advanced)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre mm_seen_values_20 )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_21 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.full stack_left top mm_stack_22 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next top mm_steps_23 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ ((x * right_size_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x * right_size_pre )) ”
.

Definition algoveri_max_matching_safety_wit_34 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_20: (@list Z)) (mm_parents_21: (@list Z)) (mm_stack_22: (@list Z)) (mm_steps_23: (@list Z)) (mm_finished_24: (@list Z)) (PreH1 : ((Znth r mm_seen_values_20 0) = 0)) (PreH2 : ((Znth ((x * right_size_pre ) + r ) mm_matrix_7 0) <> 0)) (PreH3 : (0 <= top)) (PreH4 : (top <= left_size_pre)) (PreH5 : ((-1) <= augment_right)) (PreH6 : (augment_right < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left)) (PreH16 : (left < left_size_pre)) (PreH17 : (0 <= result)) (PreH18 : (result <= left)) (PreH19 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top)) (PreH21 : (top <= left_size_pre)) (PreH22 : ((-1) <= augment_right)) (PreH23 : (augment_right < right_size_pre)) (PreH24 : (0 < top)) (PreH25 : (0 <= x)) (PreH26 : (x <= left)) (PreH27 : (advanced = 0)) (PreH28 : (augment_right = (-1))) (PreH29 : (0 <= r)) (PreH30 : (r < right_size_pre)) (PreH31 : (0 <= ((x * right_size_pre ) + r ))) (PreH32 : (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre ))) (PreH33 : (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r )) (PreH34 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH35 : (StackSize mm_stack_12 top )) ,
  (IntArray.full seen right_size_pre mm_seen_values_20 )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "advanced" ) )) # Int  |-> advanced)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_21 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.full stack_left top mm_stack_22 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next top mm_steps_23 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_max_matching_safety_wit_35 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_20: (@list Z)) (mm_parents_21: (@list Z)) (mm_stack_22: (@list Z)) (mm_steps_23: (@list Z)) (mm_finished_24: (@list Z)) (PreH1 : ((Znth r mm_seen_values_20 0) = 0)) (PreH2 : ((Znth ((x * right_size_pre ) + r ) mm_matrix_7 0) <> 0)) (PreH3 : (0 <= top)) (PreH4 : (top <= left_size_pre)) (PreH5 : ((-1) <= augment_right)) (PreH6 : (augment_right < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left)) (PreH16 : (left < left_size_pre)) (PreH17 : (0 <= result)) (PreH18 : (result <= left)) (PreH19 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top)) (PreH21 : (top <= left_size_pre)) (PreH22 : ((-1) <= augment_right)) (PreH23 : (augment_right < right_size_pre)) (PreH24 : (0 < top)) (PreH25 : (0 <= x)) (PreH26 : (x <= left)) (PreH27 : (advanced = 0)) (PreH28 : (augment_right = (-1))) (PreH29 : (0 <= r)) (PreH30 : (r < right_size_pre)) (PreH31 : (0 <= ((x * right_size_pre ) + r ))) (PreH32 : (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre ))) (PreH33 : (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r )) (PreH34 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH35 : (StackSize mm_stack_12 top )) ,
  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full parent_right right_size_pre (replace_Znth (r) (x) (mm_parents_21)) )
  **  (IntArray.full seen right_size_pre (replace_Znth (r) (1) (mm_seen_values_20)) )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "advanced" ) )) # Int  |-> advanced)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.full stack_left top mm_stack_22 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next top mm_steps_23 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_max_matching_safety_wit_36 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_25: (@list Z)) (mm_parents_26: (@list Z)) (mm_stack_27: (@list Z)) (mm_steps_28: (@list Z)) (mm_finished_29: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top)) (PreH19 : (top <= left_size_pre)) (PreH20 : ((-1) <= augment_right)) (PreH21 : (augment_right < right_size_pre)) (PreH22 : (0 < top)) (PreH23 : (top < left_size_pre)) (PreH24 : (0 <= x)) (PreH25 : (x <= left)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r < right_size_pre)) (PreH30 : (0 <= (Znth (r) (mm_base_values_8) (0)))) (PreH31 : ((Znth (r) (mm_base_values_8) (0)) < left)) (PreH32 : (PushReady (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_25 mm_parents_26 mm_stack_27 mm_steps_28 mm_finished_29 x r )) (PreH33 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH34 : (StackSize mm_stack_12 top )) ,
  (IntArray.full stack_left (top + 1 ) (app (mm_stack_27) ((cons ((Znth r mm_base_values_8 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg stack_left (top + 1 ) left_size_pre )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "advanced" ) )) # Int  |-> advanced)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre mm_seen_values_25 )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_26 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next top mm_steps_28 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_max_matching_safety_wit_37 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_25: (@list Z)) (mm_parents_26: (@list Z)) (mm_stack_27: (@list Z)) (mm_steps_28: (@list Z)) (mm_finished_29: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top)) (PreH19 : (top <= left_size_pre)) (PreH20 : ((-1) <= augment_right)) (PreH21 : (augment_right < right_size_pre)) (PreH22 : (0 < top)) (PreH23 : (top < left_size_pre)) (PreH24 : (0 <= x)) (PreH25 : (x <= left)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r < right_size_pre)) (PreH30 : (0 <= (Znth (r) (mm_base_values_8) (0)))) (PreH31 : ((Znth (r) (mm_base_values_8) (0)) < left)) (PreH32 : (PushReady (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_25 mm_parents_26 mm_stack_27 mm_steps_28 mm_finished_29 x r )) (PreH33 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH34 : (StackSize mm_stack_12 top )) ,
  (IntArray.full stack_next (top + 1 ) (app (mm_steps_28) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg stack_next (top + 1 ) left_size_pre )
  **  (IntArray.full stack_left (top + 1 ) (app (mm_stack_27) ((cons ((Znth r mm_base_values_8 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg stack_left (top + 1 ) left_size_pre )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "advanced" ) )) # Int  |-> advanced)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre mm_seen_values_25 )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_26 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
|--
  “ ((top + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (top + 1 )) ”
.

Definition algoveri_max_matching_safety_wit_38 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_25: (@list Z)) (mm_parents_26: (@list Z)) (mm_stack_27: (@list Z)) (mm_steps_28: (@list Z)) (mm_finished_29: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top)) (PreH19 : (top <= left_size_pre)) (PreH20 : ((-1) <= augment_right)) (PreH21 : (augment_right < right_size_pre)) (PreH22 : (0 < top)) (PreH23 : (top < left_size_pre)) (PreH24 : (0 <= x)) (PreH25 : (x <= left)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r < right_size_pre)) (PreH30 : (0 <= (Znth (r) (mm_base_values_8) (0)))) (PreH31 : ((Znth (r) (mm_base_values_8) (0)) < left)) (PreH32 : (PushReady (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_25 mm_parents_26 mm_stack_27 mm_steps_28 mm_finished_29 x r )) (PreH33 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH34 : (StackSize mm_stack_12 top )) ,
  (IntArray.full stack_next (top + 1 ) (app (mm_steps_28) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg stack_next (top + 1 ) left_size_pre )
  **  (IntArray.full stack_left (top + 1 ) (app (mm_stack_27) ((cons ((Znth r mm_base_values_8 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg stack_left (top + 1 ) left_size_pre )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "top" ) )) # Int  |-> (top + 1 ))
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "advanced" ) )) # Int  |-> advanced)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre mm_seen_values_25 )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_26 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_max_matching_safety_wit_39 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_20: (@list Z)) (mm_parents_21: (@list Z)) (mm_stack_22: (@list Z)) (mm_steps_23: (@list Z)) (mm_finished_24: (@list Z)) (PreH1 : ((Znth ((x * right_size_pre ) + r ) mm_matrix_7 0) = 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top)) (PreH20 : (top <= left_size_pre)) (PreH21 : ((-1) <= augment_right)) (PreH22 : (augment_right < right_size_pre)) (PreH23 : (0 < top)) (PreH24 : (0 <= x)) (PreH25 : (x <= left)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r < right_size_pre)) (PreH30 : (0 <= ((x * right_size_pre ) + r ))) (PreH31 : (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre ))) (PreH32 : (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r )) (PreH33 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH34 : (StackSize mm_stack_12 top )) ,
  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "advanced" ) )) # Int  |-> advanced)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre mm_seen_values_20 )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_21 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.full stack_left top mm_stack_22 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next top mm_steps_23 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ ((r + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition algoveri_max_matching_safety_wit_40 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_20: (@list Z)) (mm_parents_21: (@list Z)) (mm_stack_22: (@list Z)) (mm_steps_23: (@list Z)) (mm_finished_24: (@list Z)) (PreH1 : ((Znth r mm_seen_values_20 0) <> 0)) (PreH2 : ((Znth ((x * right_size_pre ) + r ) mm_matrix_7 0) <> 0)) (PreH3 : (0 <= top)) (PreH4 : (top <= left_size_pre)) (PreH5 : ((-1) <= augment_right)) (PreH6 : (augment_right < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left)) (PreH16 : (left < left_size_pre)) (PreH17 : (0 <= result)) (PreH18 : (result <= left)) (PreH19 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top)) (PreH21 : (top <= left_size_pre)) (PreH22 : ((-1) <= augment_right)) (PreH23 : (augment_right < right_size_pre)) (PreH24 : (0 < top)) (PreH25 : (0 <= x)) (PreH26 : (x <= left)) (PreH27 : (advanced = 0)) (PreH28 : (augment_right = (-1))) (PreH29 : (0 <= r)) (PreH30 : (r < right_size_pre)) (PreH31 : (0 <= ((x * right_size_pre ) + r ))) (PreH32 : (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre ))) (PreH33 : (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r )) (PreH34 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH35 : (StackSize mm_stack_12 top )) ,
  (IntArray.full seen right_size_pre mm_seen_values_20 )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "advanced" ) )) # Int  |-> advanced)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_21 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.full stack_left top mm_stack_22 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next top mm_steps_23 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ ((r + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition algoveri_max_matching_safety_wit_41 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_30: (@list Z)) (mm_parents_31: (@list Z)) (mm_stack_32: (@list Z)) (mm_steps_33: (@list Z)) (mm_finished_34: (@list Z)) (PreH1 : (advanced = 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top)) (PreH20 : (top <= left_size_pre)) (PreH21 : ((-1) <= augment_right)) (PreH22 : (augment_right < right_size_pre)) (PreH23 : (0 <= x)) (PreH24 : (x <= left)) (PreH25 : (0 <= advanced)) (PreH26 : (advanced <= 1)) (PreH27 : (RowResult (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_30 mm_parents_31 mm_stack_32 mm_steps_33 mm_finished_34 x advanced augment_right )) ,
  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "advanced" ) )) # Int  |-> advanced)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre mm_seen_values_30 )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_31 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.full stack_left top mm_stack_32 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next top mm_steps_33 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_max_matching_safety_wit_42 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_30: (@list Z)) (mm_parents_31: (@list Z)) (mm_stack_32: (@list Z)) (mm_steps_33: (@list Z)) (mm_finished_34: (@list Z)) (PreH1 : (augment_right < 0)) (PreH2 : (advanced = 0)) (PreH3 : (0 <= top)) (PreH4 : (top <= left_size_pre)) (PreH5 : ((-1) <= augment_right)) (PreH6 : (augment_right < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left)) (PreH16 : (left < left_size_pre)) (PreH17 : (0 <= result)) (PreH18 : (result <= left)) (PreH19 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top)) (PreH21 : (top <= left_size_pre)) (PreH22 : ((-1) <= augment_right)) (PreH23 : (augment_right < right_size_pre)) (PreH24 : (0 <= x)) (PreH25 : (x <= left)) (PreH26 : (0 <= advanced)) (PreH27 : (advanced <= 1)) (PreH28 : (RowResult (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_30 mm_parents_31 mm_stack_32 mm_steps_33 mm_finished_34 x advanced augment_right )) ,
  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "advanced" ) )) # Int  |-> advanced)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.full seen right_size_pre mm_seen_values_30 )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_31 )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.full stack_left top mm_stack_32 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.full stack_next top mm_steps_33 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ ((top - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (top - 1 )) ”
.

Definition algoveri_max_matching_safety_wit_43 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (stack_left: Z) (stack_next: Z) (parent_right: Z) (mm_parents_35: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : ((-1) <= augment_right)) (PreH19 : (augment_right < right_size_pre)) (PreH20 : (SearchExit (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_35 augment_right )) ,
  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.undef_full seen right_size_pre )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.undef_full stack_left left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.undef_full stack_next left_size_pre )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_max_matching_safety_wit_44 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (mm_path_36: EdgeList) (parent_right: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (match_r: Z) (adj: Z) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (r: Z) (result_2: Z) (left_2: Z) (augment_right_2: Z) (top_2: Z) (PreH1 : (0 <= top_2)) (PreH2 : (top_2 <= left_size_pre)) (PreH3 : ((-1) <= augment_right_2)) (PreH4 : (augment_right_2 < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left_2)) (PreH14 : (left_2 < left_size_pre)) (PreH15 : (0 <= result_2)) (PreH16 : (result_2 <= left_2)) (PreH17 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : ((-1) <= r)) (PreH19 : (r < right_size_pre)) (PreH20 : (AugmentState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH21 : (0 <= top)) (PreH22 : (top <= left_size_pre)) (PreH23 : ((-1) <= augment_right)) (PreH24 : (augment_right < right_size_pre)) (PreH25 : (0 <= left_size_pre)) (PreH26 : (left_size_pre <= 1000)) (PreH27 : (0 <= right_size_pre)) (PreH28 : (right_size_pre <= 1000)) (PreH29 : (0 <= m_pre)) (PreH30 : (m_pre <= INT_MAX)) (PreH31 : (m_pre = (Zlength (us)))) (PreH32 : (Inputs left_size_pre right_size_pre us vs )) (PreH33 : (0 <= left)) (PreH34 : (left < left_size_pre)) (PreH35 : (0 <= result)) (PreH36 : (result <= left)) (PreH37 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH38 : (0 <= augment_right)) (PreH39 : (augment_right < right_size_pre)) (PreH40 : (SuccessPath (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_35 augment_right mm_path_36 )) ,
  ((( &( "top" ) )) # Int  |-> top_2)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right_2)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left_2)
  **  ((( &( "result" ) )) # Int  |-> result_2)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_values_39 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.undef_full seen right_size_pre )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.undef_full stack_left left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.undef_full stack_next left_size_pre )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_max_matching_safety_wit_45 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (stack_left: Z) (stack_next: Z) (parent_right: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= r)) (PreH19 : (r < right_size_pre)) (PreH20 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH21 : (0 <= (Znth (r) (mm_parents_35) ((-1))))) (PreH22 : ((Znth (r) (mm_parents_35) ((-1))) <= left)) (PreH23 : ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH24 : (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  ((( &( "next_r" ) )) # Int  |->_)
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
  **  ((( &( "x" ) )) # Int  |-> (Znth r mm_parents_35 0))
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_values_39 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.undef_full seen right_size_pre )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.undef_full stack_left left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.undef_full stack_next left_size_pre )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition algoveri_max_matching_safety_wit_46 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (stack_left: Z) (stack_next: Z) (parent_right: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= r)) (PreH19 : (r < right_size_pre)) (PreH20 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH21 : (0 <= (Znth (r) (mm_parents_35) ((-1))))) (PreH22 : ((Znth (r) (mm_parents_35) ((-1))) <= left)) (PreH23 : ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH24 : (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  ((( &( "next_r" ) )) # Int  |->_)
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
  **  ((( &( "x" ) )) # Int  |-> (Znth r mm_parents_35 0))
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_values_39 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.undef_full seen right_size_pre )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.undef_full stack_left left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.undef_full stack_next left_size_pre )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_max_matching_safety_wit_47 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (stack_left: Z) (stack_next: Z) (parent_right: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= r)) (PreH19 : (r < right_size_pre)) (PreH20 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH21 : (0 <= (Znth (r) (mm_parents_35) ((-1))))) (PreH22 : ((Znth (r) (mm_parents_35) ((-1))) <= left)) (PreH23 : ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH24 : (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  ((( &( "old_r" ) )) # Int  |->_)
  **  ((( &( "next_r" ) )) # Int  |-> (-1))
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
  **  ((( &( "x" ) )) # Int  |-> (Znth r mm_parents_35 0))
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_values_39 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.undef_full seen right_size_pre )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.undef_full stack_left left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.undef_full stack_next left_size_pre )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_max_matching_safety_wit_48 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (parent_right: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (match_r: Z) (adj: Z) (next_r: Z) (old_r: Z) (x: Z) (r_2: Z) (result_2: Z) (left_2: Z) (augment_right_2: Z) (top_2: Z) (PreH1 : ((Znth old_r mm_values_39 0) = x)) (PreH2 : (old_r < right_size_pre)) (PreH3 : (0 <= top_2)) (PreH4 : (top_2 <= left_size_pre)) (PreH5 : ((-1) <= augment_right_2)) (PreH6 : (augment_right_2 < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left_2)) (PreH16 : (left_2 < left_size_pre)) (PreH17 : (0 <= result_2)) (PreH18 : (result_2 <= left_2)) (PreH19 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= r_2)) (PreH21 : (r_2 < right_size_pre)) (PreH22 : (0 <= x)) (PreH23 : (x <= left_2)) (PreH24 : (0 <= old_r)) (PreH25 : (old_r <= right_size_pre)) (PreH26 : ((-1) <= next_r)) (PreH27 : (next_r < right_size_pre)) (PreH28 : (ScanState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 x old_r next_r )) (PreH29 : (0 <= top)) (PreH30 : (top <= left_size_pre)) (PreH31 : ((-1) <= augment_right)) (PreH32 : (augment_right < right_size_pre)) (PreH33 : (0 <= left_size_pre)) (PreH34 : (left_size_pre <= 1000)) (PreH35 : (0 <= right_size_pre)) (PreH36 : (right_size_pre <= 1000)) (PreH37 : (0 <= m_pre)) (PreH38 : (m_pre <= INT_MAX)) (PreH39 : (m_pre = (Zlength (us)))) (PreH40 : (Inputs left_size_pre right_size_pre us vs )) (PreH41 : (0 <= left)) (PreH42 : (left < left_size_pre)) (PreH43 : (0 <= result)) (PreH44 : (result <= left)) (PreH45 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH46 : (0 <= r)) (PreH47 : (r < right_size_pre)) (PreH48 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH49 : (0 <= (Znth (r) (mm_parents_35) ((-1))))) (PreH50 : ((Znth (r) (mm_parents_35) ((-1))) <= left)) (PreH51 : ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH52 : (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  (IntArray.full match_r right_size_pre mm_values_39 )
  **  ((( &( "top" ) )) # Int  |-> top_2)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right_2)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left_2)
  **  ((( &( "result" ) )) # Int  |-> result_2)
  **  ((( &( "r" ) )) # Int  |-> r_2)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "old_r" ) )) # Int  |-> old_r)
  **  ((( &( "next_r" ) )) # Int  |-> old_r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.undef_full seen right_size_pre )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.undef_full stack_left left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.undef_full stack_next left_size_pre )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  “ ((old_r + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (old_r + 1 )) ”
.

Definition algoveri_max_matching_safety_wit_49 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (parent_right: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (match_r: Z) (adj: Z) (next_r: Z) (old_r: Z) (x: Z) (r_2: Z) (result_2: Z) (left_2: Z) (augment_right_2: Z) (top_2: Z) (PreH1 : ((Znth old_r mm_values_39 0) <> x)) (PreH2 : (old_r < right_size_pre)) (PreH3 : (0 <= top_2)) (PreH4 : (top_2 <= left_size_pre)) (PreH5 : ((-1) <= augment_right_2)) (PreH6 : (augment_right_2 < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left_2)) (PreH16 : (left_2 < left_size_pre)) (PreH17 : (0 <= result_2)) (PreH18 : (result_2 <= left_2)) (PreH19 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= r_2)) (PreH21 : (r_2 < right_size_pre)) (PreH22 : (0 <= x)) (PreH23 : (x <= left_2)) (PreH24 : (0 <= old_r)) (PreH25 : (old_r <= right_size_pre)) (PreH26 : ((-1) <= next_r)) (PreH27 : (next_r < right_size_pre)) (PreH28 : (ScanState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 x old_r next_r )) (PreH29 : (0 <= top)) (PreH30 : (top <= left_size_pre)) (PreH31 : ((-1) <= augment_right)) (PreH32 : (augment_right < right_size_pre)) (PreH33 : (0 <= left_size_pre)) (PreH34 : (left_size_pre <= 1000)) (PreH35 : (0 <= right_size_pre)) (PreH36 : (right_size_pre <= 1000)) (PreH37 : (0 <= m_pre)) (PreH38 : (m_pre <= INT_MAX)) (PreH39 : (m_pre = (Zlength (us)))) (PreH40 : (Inputs left_size_pre right_size_pre us vs )) (PreH41 : (0 <= left)) (PreH42 : (left < left_size_pre)) (PreH43 : (0 <= result)) (PreH44 : (result <= left)) (PreH45 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH46 : (0 <= r)) (PreH47 : (r < right_size_pre)) (PreH48 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH49 : (0 <= (Znth (r) (mm_parents_35) ((-1))))) (PreH50 : ((Znth (r) (mm_parents_35) ((-1))) <= left)) (PreH51 : ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH52 : (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  (IntArray.full match_r right_size_pre mm_values_39 )
  **  ((( &( "top" ) )) # Int  |-> top_2)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right_2)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left_2)
  **  ((( &( "result" ) )) # Int  |-> result_2)
  **  ((( &( "r" ) )) # Int  |-> r_2)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "old_r" ) )) # Int  |-> old_r)
  **  ((( &( "next_r" ) )) # Int  |-> next_r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.undef_full seen right_size_pre )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.undef_full stack_left left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.undef_full stack_next left_size_pre )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  “ ((old_r + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (old_r + 1 )) ”
.

Definition algoveri_max_matching_safety_wit_50 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_parents_35: (@list Z)) (mm_values_40: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (stack_left: Z) (stack_next: Z) (parent_right: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (r = (-1))) (PreH18 : (OuterState left_size_pre right_size_pre us vs (left + 1 ) (result + 1 ) mm_matrix_7 mm_values_40 )) ,
  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_values_40 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.undef_full seen right_size_pre )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.undef_full stack_left left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.undef_full stack_next left_size_pre )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  “ ((result + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (result + 1 )) ”
.

Definition algoveri_max_matching_safety_wit_51 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (mm_matrix_41: (@list Z)) (mm_values_42: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= (left + 1 ))) (PreH17 : (OuterState left_size_pre right_size_pre us vs (left + 1 ) result mm_matrix_41 mm_values_42 )) ,
  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_41 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_values_42 )
|--
  “ ((left + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (left + 1 )) ”
.

Definition algoveri_max_matching_entail_wit_1 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) ,
  (IntArray.undef_full retval_2 right_size_pre )
  **  (IntArray.full retval (left_size_pre * right_size_pre ) (Zeros ((left_size_pre * right_size_pre ))) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
|--
  EX (mm_matrix_1: (@list Z)) ,
  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (BuildState left_size_pre right_size_pre us vs 0 mm_matrix_1 ) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full retval (left_size_pre * right_size_pre ) mm_matrix_1 )
  **  (IntArray.undef_full retval_2 right_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) ,
  TT && emp 
|--
  “ (BuildState left_size_pre right_size_pre us vs 0 (Zeros ((left_size_pre * right_size_pre ))) ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_1_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) ,
  (BuildState left_size_pre right_size_pre us vs 0 (Zeros ((left_size_pre * right_size_pre ))) )
.

Definition algoveri_max_matching_entail_wit_2 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (match_r: Z) (adj: Z) (i: Z) (mm_matrix_1: (@list Z)) (PreH1 : (i < m_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= i)) (PreH11 : (i <= m_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_1 )
  **  (IntArray.undef_full match_r right_size_pre )
|--
  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < m_pre) ” 
  &&  “ (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 ) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < left_size_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (vs) (0)) < right_size_pre) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ) < (left_size_pre * right_size_pre )) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_1 )
  **  (IntArray.undef_full match_r right_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (mm_matrix_1: (@list Z)) (PreH1 : (i < m_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= i)) (PreH11 : (i <= m_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) ,
  TT && emp 
|--
  “ ((((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ) < (left_size_pre * right_size_pre )) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((Znth (i) (vs) (0)) < right_size_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < left_size_pre) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_2_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (mm_matrix_1: (@list Z)) (PreH1 : (i < m_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= i)) (PreH11 : (i <= m_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) ,
  ((((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ) < (left_size_pre * right_size_pre ))
.

Definition algoveri_max_matching_entail_wit_2_split_goal_2 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (mm_matrix_1: (@list Z)) (PreH1 : (i < m_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= i)) (PreH11 : (i <= m_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) ,
  (0 <= (((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ))
.

Definition algoveri_max_matching_entail_wit_2_split_goal_3 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (mm_matrix_1: (@list Z)) (PreH1 : (i < m_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= i)) (PreH11 : (i <= m_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) ,
  ((Znth (i) (vs) (0)) < right_size_pre)
.

Definition algoveri_max_matching_entail_wit_2_split_goal_4 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (mm_matrix_1: (@list Z)) (PreH1 : (i < m_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= i)) (PreH11 : (i <= m_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) ,
  (0 <= (Znth (i) (vs) (0)))
.

Definition algoveri_max_matching_entail_wit_2_split_goal_5 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (mm_matrix_1: (@list Z)) (PreH1 : (i < m_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= i)) (PreH11 : (i <= m_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) ,
  ((Znth (i) (us) (0)) < left_size_pre)
.

Definition algoveri_max_matching_entail_wit_2_split_goal_6 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (mm_matrix_1: (@list Z)) (PreH1 : (i < m_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= i)) (PreH11 : (i <= m_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) ,
  (0 <= (Znth (i) (us) (0)))
.

Definition algoveri_max_matching_entail_wit_3 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_1_2: (@list Z)) (i: Z) (adj: Z) (match_r: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i < m_pre)) (PreH11 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1_2 )) (PreH12 : (0 <= (Znth (i) (us) (0)))) (PreH13 : ((Znth (i) (us) (0)) < left_size_pre)) (PreH14 : (0 <= (Znth (i) (vs) (0)))) (PreH15 : ((Znth (i) (vs) (0)) < right_size_pre)) (PreH16 : (0 <= (((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ))) (PreH17 : ((((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ) < (left_size_pre * right_size_pre ))) ,
  (IntArray.full adj (left_size_pre * right_size_pre ) (replace_Znth ((((Znth i us 0) * right_size_pre ) + (Znth i vs 0) )) (1) (mm_matrix_1_2)) )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.undef_full match_r right_size_pre )
|--
  EX (mm_matrix_1: (@list Z)) ,
  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= m_pre) ” 
  &&  “ (BuildState left_size_pre right_size_pre us vs (i + 1 ) mm_matrix_1 ) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_1 )
  **  (IntArray.undef_full match_r right_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_1_2: (@list Z)) (i: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i < m_pre)) (PreH11 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1_2 )) (PreH12 : (0 <= (Znth (i) (us) (0)))) (PreH13 : ((Znth (i) (us) (0)) < left_size_pre)) (PreH14 : (0 <= (Znth (i) (vs) (0)))) (PreH15 : ((Znth (i) (vs) (0)) < right_size_pre)) (PreH16 : (0 <= (((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ))) (PreH17 : ((((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ) < (left_size_pre * right_size_pre ))) ,
  TT && emp 
|--
  “ (BuildState left_size_pre right_size_pre us vs (i + 1 ) (replace_Znth ((((Znth i us 0) * right_size_pre ) + (Znth i vs 0) )) (1) (mm_matrix_1_2)) ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_3_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_1_2: (@list Z)) (i: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i < m_pre)) (PreH11 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1_2 )) (PreH12 : (0 <= (Znth (i) (us) (0)))) (PreH13 : ((Znth (i) (us) (0)) < left_size_pre)) (PreH14 : (0 <= (Znth (i) (vs) (0)))) (PreH15 : ((Znth (i) (vs) (0)) < right_size_pre)) (PreH16 : (0 <= (((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ))) (PreH17 : ((((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ) < (left_size_pre * right_size_pre ))) ,
  (BuildState left_size_pre right_size_pre us vs (i + 1 ) (replace_Znth ((((Znth i us 0) * right_size_pre ) + (Znth i vs 0) )) (1) (mm_matrix_1_2)) )
.

Definition algoveri_max_matching_entail_wit_4 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (match_r: Z) (adj: Z) (mm_matrix_1: (@list Z)) (i: Z) (PreH1 : (i >= m_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= i)) (PreH11 : (i <= m_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_1 )
  **  (IntArray.undef_full match_r right_size_pre )
|--
  EX (mm_matrix_2: (@list Z)) ,
  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_2 ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_2 )
  **  (IntArray.undef_full match_r right_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_1: (@list Z)) (i: Z) (PreH1 : (i >= m_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= i)) (PreH11 : (i <= m_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) ,
  TT && emp 
|--
  “ (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_1 ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_4_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_1: (@list Z)) (i: Z) (PreH1 : (i >= m_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= i)) (PreH11 : (i <= m_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) ,
  (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_1 )
.

Definition algoveri_max_matching_entail_wit_5 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_2: (@list Z)) (adj: Z) (match_r: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_2 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_2 )
  **  (IntArray.undef_full match_r right_size_pre )
|--
  EX (mm_matrix_3: (@list Z)) ,
  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_3 ) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_2 ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_3 )
  **  (IntArray.full match_r 0 (Unseen (0)) )
  **  (IntArray.undef_seg match_r 0 right_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_2: (@list Z)) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_2 )) ,
  TT && emp 
|--
  “ ((Unseen (0)) = (@nil Z)) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_5_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_2: (@list Z)) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_2 )) ,
  ((Unseen (0)) = (@nil Z))
.

Definition algoveri_max_matching_entail_wit_6 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_2: (@list Z)) (match_r: Z) (adj: Z) (mm_matrix_3_2: (@list Z)) (r: Z) (PreH1 : (r < right_size_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= r)) (PreH11 : (r <= right_size_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_3_2 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) (PreH21 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_2 )) ,
  (IntArray.full match_r (r + 1 ) (app ((Unseen (r))) ((cons ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg match_r (r + 1 ) right_size_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_3_2 )
|--
  EX (mm_matrix_3: (@list Z)) ,
  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= (r + 1 )) ” 
  &&  “ ((r + 1 ) <= right_size_pre) ” 
  &&  “ (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_3 ) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_2 ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_3 )
  **  (IntArray.full match_r (r + 1 ) (Unseen ((r + 1 ))) )
  **  (IntArray.undef_seg match_r (r + 1 ) right_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_2: (@list Z)) (mm_matrix_3_2: (@list Z)) (r: Z) (PreH1 : (r < right_size_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= r)) (PreH11 : (r <= right_size_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_3_2 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) (PreH21 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_2 )) ,
  TT && emp 
|--
  “ ((app ((Unseen (r))) ((cons ((-1)) ((@nil Z))))) = (Unseen ((r + 1 )))) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_6_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_2: (@list Z)) (mm_matrix_3_2: (@list Z)) (r: Z) (PreH1 : (r < right_size_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= r)) (PreH11 : (r <= right_size_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_3_2 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) (PreH21 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_2 )) ,
  ((app ((Unseen (r))) ((cons ((-1)) ((@nil Z))))) = (Unseen ((r + 1 ))))
.

Definition algoveri_max_matching_entail_wit_7 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_2: (@list Z)) (match_r: Z) (adj: Z) (mm_matrix_3: (@list Z)) (r: Z) (PreH1 : (r >= right_size_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= r)) (PreH11 : (r <= right_size_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_3 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) (PreH21 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_2 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_3 )
  **  (IntArray.full match_r r (Unseen (r)) )
  **  (IntArray.undef_seg match_r r right_size_pre )
|--
  EX (mm_matrix_4: (@list Z)) ,
  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_4 ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_4 )
  **  (IntArray.full match_r right_size_pre (Unseen (right_size_pre)) )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_2: (@list Z)) (match_r: Z) (mm_matrix_3: (@list Z)) (r: Z) (PreH1 : (r >= right_size_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= r)) (PreH11 : (r <= right_size_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_3 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) (PreH21 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_2 )) ,
  (IntArray.full match_r r (Unseen (r)) )
|--
  (IntArray.full match_r right_size_pre (Unseen (right_size_pre)) )
).

Definition algoveri_max_matching_entail_wit_7_split_goal_spatial := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_2: (@list Z)) (match_r: Z) (mm_matrix_3: (@list Z)) (r: Z) (PreH1 : (r >= right_size_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= r)) (PreH11 : (r <= right_size_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_3 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) (PreH21 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_2 )) ,
  (IntArray.full match_r r (Unseen (r)) )
|--
  (IntArray.full match_r right_size_pre (Unseen (right_size_pre)) )
.

Definition algoveri_max_matching_entail_wit_8 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_4: (@list Z)) (adj: Z) (match_r: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_4 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_4 )
  **  (IntArray.full match_r right_size_pre (Unseen (right_size_pre)) )
|--
  EX (mm_matrix_5: (@list Z))  (mm_values_6: (@list Z)) ,
  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (OuterState left_size_pre right_size_pre us vs 0 0 mm_matrix_5 mm_values_6 ) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_4 ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_5 )
  **  (IntArray.full match_r right_size_pre mm_values_6 )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_4: (@list Z)) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_4 )) ,
  TT && emp 
|--
  “ (OuterState left_size_pre right_size_pre us vs 0 0 mm_matrix_4 (Unseen (right_size_pre)) ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_8_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_4: (@list Z)) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_4 )) ,
  (OuterState left_size_pre right_size_pre us vs 0 0 mm_matrix_4 (Unseen (right_size_pre)) )
.

Definition algoveri_max_matching_entail_wit_9 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_4: (@list Z)) (match_r: Z) (adj: Z) (mm_matrix_5: (@list Z)) (mm_values_6: (@list Z)) (result: Z) (left: Z) (PreH1 : (left < left_size_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= left)) (PreH11 : (left <= left_size_pre)) (PreH12 : (0 <= result)) (PreH13 : (result <= left)) (PreH14 : (OuterState left_size_pre right_size_pre us vs left result mm_matrix_5 mm_values_6 )) (PreH15 : (0 <= left_size_pre)) (PreH16 : (left_size_pre <= 1000)) (PreH17 : (0 <= right_size_pre)) (PreH18 : (right_size_pre <= 1000)) (PreH19 : (0 <= m_pre)) (PreH20 : (m_pre <= INT_MAX)) (PreH21 : (m_pre = (Zlength (us)))) (PreH22 : (Inputs left_size_pre right_size_pre us vs )) (PreH23 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_4 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_5 )
  **  (IntArray.full match_r right_size_pre mm_values_6 )
|--
  EX (mm_matrix_7: (@list Z))  (mm_base_values_8: (@list Z))  (mm_old_9: EdgeList) ,
  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_4: (@list Z)) (mm_matrix_5: (@list Z)) (mm_values_6: (@list Z)) (result: Z) (left: Z) (PreH1 : (left < left_size_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= left)) (PreH11 : (left <= left_size_pre)) (PreH12 : (0 <= result)) (PreH13 : (result <= left)) (PreH14 : (OuterState left_size_pre right_size_pre us vs left result mm_matrix_5 mm_values_6 )) (PreH15 : (0 <= left_size_pre)) (PreH16 : (left_size_pre <= 1000)) (PreH17 : (0 <= right_size_pre)) (PreH18 : (right_size_pre <= 1000)) (PreH19 : (0 <= m_pre)) (PreH20 : (m_pre <= INT_MAX)) (PreH21 : (m_pre = (Zlength (us)))) (PreH22 : (Inputs left_size_pre right_size_pre us vs )) (PreH23 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_4 )) ,
  TT && emp 
|--
  EX (mm_old_9: EdgeList) ,
  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= (Zlength (us))) ” 
  &&  “ ((Zlength (us)) <= INT_MAX) ” 
  &&  “ ((Zlength (us)) = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_5 mm_values_6 mm_old_9 ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_10 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (adj: Z) (match_r: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= left)) (PreH10 : (left < left_size_pre)) (PreH11 : (0 <= result)) (PreH12 : (result <= left)) (PreH13 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  (IntArray.undef_full retval_4 right_size_pre )
  **  (IntArray.undef_full retval_3 left_size_pre )
  **  (IntArray.undef_full retval_2 left_size_pre )
  **  (IntArray.full retval right_size_pre (Zeros (right_size_pre)) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full retval right_size_pre (Zeros (right_size_pre)) )
  **  (IntArray.undef_full retval_2 left_size_pre )
  **  (IntArray.undef_full retval_3 left_size_pre )
  **  (IntArray.full retval_4 0 (Unseen (0)) )
  **  (IntArray.undef_seg retval_4 0 right_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= left)) (PreH10 : (left < left_size_pre)) (PreH11 : (0 <= result)) (PreH12 : (result <= left)) (PreH13 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  TT && emp 
|--
  “ ((Unseen (0)) = (@nil Z)) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_10_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= left)) (PreH10 : (left < left_size_pre)) (PreH11 : (0 <= result)) (PreH12 : (result <= left)) (PreH13 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  ((Unseen (0)) = (@nil Z))
.

Definition algoveri_max_matching_entail_wit_11 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (parent_right: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (match_r: Z) (adj: Z) (i: Z) (result_2: Z) (left_2: Z) (augment_right: Z) (top: Z) (PreH1 : (i < right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left_2)) (PreH15 : (left_2 < left_size_pre)) (PreH16 : (0 <= result_2)) (PreH17 : (result_2 <= left_2)) (PreH18 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (top = 0)) (PreH20 : (augment_right = (-1))) (PreH21 : (0 <= i)) (PreH22 : (i <= right_size_pre)) (PreH23 : (0 <= left_size_pre)) (PreH24 : (left_size_pre <= 1000)) (PreH25 : (0 <= right_size_pre)) (PreH26 : (right_size_pre <= 1000)) (PreH27 : (0 <= m_pre)) (PreH28 : (m_pre <= INT_MAX)) (PreH29 : (m_pre = (Zlength (us)))) (PreH30 : (Inputs left_size_pre right_size_pre us vs )) (PreH31 : (0 <= left)) (PreH32 : (left < left_size_pre)) (PreH33 : (0 <= result)) (PreH34 : (result <= left)) (PreH35 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  (IntArray.full parent_right (i + 1 ) (app ((Unseen (i))) ((cons ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg parent_right (i + 1 ) right_size_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre (Zeros (right_size_pre)) )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
|--
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left_2) ” 
  &&  “ (left_2 < left_size_pre) ” 
  &&  “ (0 <= result_2) ” 
  &&  “ (result_2 <= left_2) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (top = 0) ” 
  &&  “ (augment_right = (-1)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre (Zeros (right_size_pre)) )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right (i + 1 ) (Unseen ((i + 1 ))) )
  **  (IntArray.undef_seg parent_right (i + 1 ) right_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (i: Z) (result_2: Z) (left_2: Z) (augment_right: Z) (top: Z) (PreH1 : (i < right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left_2)) (PreH15 : (left_2 < left_size_pre)) (PreH16 : (0 <= result_2)) (PreH17 : (result_2 <= left_2)) (PreH18 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (top = 0)) (PreH20 : (augment_right = (-1))) (PreH21 : (0 <= i)) (PreH22 : (i <= right_size_pre)) (PreH23 : (0 <= left_size_pre)) (PreH24 : (left_size_pre <= 1000)) (PreH25 : (0 <= right_size_pre)) (PreH26 : (right_size_pre <= 1000)) (PreH27 : (0 <= m_pre)) (PreH28 : (m_pre <= INT_MAX)) (PreH29 : (m_pre = (Zlength (us)))) (PreH30 : (Inputs left_size_pre right_size_pre us vs )) (PreH31 : (0 <= left)) (PreH32 : (left < left_size_pre)) (PreH33 : (0 <= result)) (PreH34 : (result <= left)) (PreH35 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  TT && emp 
|--
  “ ((app ((Unseen (i))) ((cons ((-1)) ((@nil Z))))) = (Unseen ((i + 1 )))) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_11_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (i: Z) (result_2: Z) (left_2: Z) (augment_right: Z) (top: Z) (PreH1 : (i < right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left_2)) (PreH15 : (left_2 < left_size_pre)) (PreH16 : (0 <= result_2)) (PreH17 : (result_2 <= left_2)) (PreH18 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (top = 0)) (PreH20 : (augment_right = (-1))) (PreH21 : (0 <= i)) (PreH22 : (i <= right_size_pre)) (PreH23 : (0 <= left_size_pre)) (PreH24 : (left_size_pre <= 1000)) (PreH25 : (0 <= right_size_pre)) (PreH26 : (right_size_pre <= 1000)) (PreH27 : (0 <= m_pre)) (PreH28 : (m_pre <= INT_MAX)) (PreH29 : (m_pre = (Zlength (us)))) (PreH30 : (Inputs left_size_pre right_size_pre us vs )) (PreH31 : (0 <= left)) (PreH32 : (left < left_size_pre)) (PreH33 : (0 <= result)) (PreH34 : (result <= left)) (PreH35 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  ((app ((Unseen (i))) ((cons ((-1)) ((@nil Z))))) = (Unseen ((i + 1 ))))
.

Definition algoveri_max_matching_entail_wit_12 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left_2: Z) (result_2: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (parent_right: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (match_r: Z) (adj: Z) (i: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (i >= right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (top = 0)) (PreH20 : (augment_right = (-1))) (PreH21 : (0 <= i)) (PreH22 : (i <= right_size_pre)) (PreH23 : (0 <= left_size_pre)) (PreH24 : (left_size_pre <= 1000)) (PreH25 : (0 <= right_size_pre)) (PreH26 : (right_size_pre <= 1000)) (PreH27 : (0 <= m_pre)) (PreH28 : (m_pre <= INT_MAX)) (PreH29 : (m_pre = (Zlength (us)))) (PreH30 : (Inputs left_size_pre right_size_pre us vs )) (PreH31 : (0 <= left_2)) (PreH32 : (left_2 < left_size_pre)) (PreH33 : (0 <= result_2)) (PreH34 : (result_2 <= left_2)) (PreH35 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre (Zeros (right_size_pre)) )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right i (Unseen (i)) )
  **  (IntArray.undef_seg parent_right i right_size_pre )
|--
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (top = 0) ” 
  &&  “ (augment_right = (-1)) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre (Zeros (right_size_pre)) )
  **  (IntArray.full parent_right right_size_pre (Unseen (right_size_pre)) )
  **  (IntArray.full stack_left 0 EmptyInts )
  **  (IntArray.undef_seg stack_left 0 left_size_pre )
  **  (IntArray.full stack_next 0 EmptyInts )
  **  (IntArray.undef_seg stack_next 0 left_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left_2: Z) (result_2: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (parent_right: Z) (i: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (i >= right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (top = 0)) (PreH20 : (augment_right = (-1))) (PreH21 : (0 <= i)) (PreH22 : (i <= right_size_pre)) (PreH23 : (0 <= left_size_pre)) (PreH24 : (left_size_pre <= 1000)) (PreH25 : (0 <= right_size_pre)) (PreH26 : (right_size_pre <= 1000)) (PreH27 : (0 <= m_pre)) (PreH28 : (m_pre <= INT_MAX)) (PreH29 : (m_pre = (Zlength (us)))) (PreH30 : (Inputs left_size_pre right_size_pre us vs )) (PreH31 : (0 <= left_2)) (PreH32 : (left_2 < left_size_pre)) (PreH33 : (0 <= result_2)) (PreH34 : (result_2 <= left_2)) (PreH35 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  (IntArray.full parent_right i (Unseen (i)) )
|--
  “ (EmptyInts = (@nil Z)) ” 
  &&  “ (EmptyInts = (@nil Z)) ”
  &&  (IntArray.full parent_right right_size_pre (Unseen (right_size_pre)) )
).

Definition algoveri_max_matching_entail_wit_12_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left_2: Z) (result_2: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (parent_right: Z) (i: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (i >= right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (top = 0)) (PreH20 : (augment_right = (-1))) (PreH21 : (0 <= i)) (PreH22 : (i <= right_size_pre)) (PreH23 : (0 <= left_size_pre)) (PreH24 : (left_size_pre <= 1000)) (PreH25 : (0 <= right_size_pre)) (PreH26 : (right_size_pre <= 1000)) (PreH27 : (0 <= m_pre)) (PreH28 : (m_pre <= INT_MAX)) (PreH29 : (m_pre = (Zlength (us)))) (PreH30 : (Inputs left_size_pre right_size_pre us vs )) (PreH31 : (0 <= left_2)) (PreH32 : (left_2 < left_size_pre)) (PreH33 : (0 <= result_2)) (PreH34 : (result_2 <= left_2)) (PreH35 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  (IntArray.full parent_right i (Unseen (i)) )
|--
  “ (EmptyInts = (@nil Z)) ”
.

Definition algoveri_max_matching_entail_wit_12_split_goal_2 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left_2: Z) (result_2: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (parent_right: Z) (i: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (i >= right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (top = 0)) (PreH20 : (augment_right = (-1))) (PreH21 : (0 <= i)) (PreH22 : (i <= right_size_pre)) (PreH23 : (0 <= left_size_pre)) (PreH24 : (left_size_pre <= 1000)) (PreH25 : (0 <= right_size_pre)) (PreH26 : (right_size_pre <= 1000)) (PreH27 : (0 <= m_pre)) (PreH28 : (m_pre <= INT_MAX)) (PreH29 : (m_pre = (Zlength (us)))) (PreH30 : (Inputs left_size_pre right_size_pre us vs )) (PreH31 : (0 <= left_2)) (PreH32 : (left_2 < left_size_pre)) (PreH33 : (0 <= result_2)) (PreH34 : (result_2 <= left_2)) (PreH35 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  (IntArray.full parent_right i (Unseen (i)) )
|--
  “ (EmptyInts = (@nil Z)) ”
.

Definition algoveri_max_matching_entail_wit_12_split_goal_spatial := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left_2: Z) (result_2: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (parent_right: Z) (i: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (i >= right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (top = 0)) (PreH20 : (augment_right = (-1))) (PreH21 : (0 <= i)) (PreH22 : (i <= right_size_pre)) (PreH23 : (0 <= left_size_pre)) (PreH24 : (left_size_pre <= 1000)) (PreH25 : (0 <= right_size_pre)) (PreH26 : (right_size_pre <= 1000)) (PreH27 : (0 <= m_pre)) (PreH28 : (m_pre <= INT_MAX)) (PreH29 : (m_pre = (Zlength (us)))) (PreH30 : (Inputs left_size_pre right_size_pre us vs )) (PreH31 : (0 <= left_2)) (PreH32 : (left_2 < left_size_pre)) (PreH33 : (0 <= result_2)) (PreH34 : (result_2 <= left_2)) (PreH35 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  (IntArray.full parent_right i (Unseen (i)) )
|--
  (IntArray.full parent_right right_size_pre (Unseen (right_size_pre)) )
.

Definition algoveri_max_matching_entail_wit_13 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (top = 0)) (PreH19 : (augment_right = (-1))) ,
  (IntArray.full stack_next (0 + 1 ) (app (EmptyInts) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg stack_next (0 + 1 ) left_size_pre )
  **  (IntArray.full stack_left (0 + 1 ) (app (EmptyInts) ((cons (left) ((@nil Z))))) )
  **  (IntArray.undef_seg stack_left (0 + 1 ) left_size_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre (Zeros (right_size_pre)) )
  **  (IntArray.full parent_right right_size_pre (Unseen (right_size_pre)) )
|--
  EX (mm_seen_values_10: (@list Z))  (mm_parents_11: (@list Z))  (mm_stack_12: (@list Z))  (mm_steps_13: (@list Z))  (mm_finished_14: (@list Z)) ,
  “ (0 <= (top + 1 )) ” 
  &&  “ ((top + 1 ) <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= (top + 1 )) ” 
  &&  “ ((top + 1 ) <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (top = 0) ” 
  &&  “ (augment_right = (-1)) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  (IntArray.full parent_right right_size_pre mm_parents_11 )
  **  (IntArray.full stack_left (top + 1 ) mm_stack_12 )
  **  (IntArray.undef_seg stack_left (top + 1 ) left_size_pre )
  **  (IntArray.full stack_next (top + 1 ) mm_steps_13 )
  **  (IntArray.undef_seg stack_next (top + 1 ) left_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top: Z) (augment_right: Z) (left: Z) (result: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (top = 0)) (PreH19 : (augment_right = (-1))) ,
  TT && emp 
|--
  EX (mm_finished_14: (@list Z)) ,
  “ (0 <= (0 + 1 )) ” 
  &&  “ ((0 + 1 ) <= left_size_pre) ” 
  &&  “ (0 <= (0 + 1 )) ” 
  &&  “ ((0 + 1 ) <= left_size_pre) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 (Zeros (right_size_pre)) (Unseen (right_size_pre)) (app (EmptyInts) ((cons (left) ((@nil Z))))) (app (EmptyInts) ((cons (0) ((@nil Z))))) mm_finished_14 (-1) ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_14 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (stack_next: Z) (stack_left: Z) (parent_right: Z) (seen: Z) (match_r: Z) (adj: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (PreH1 : (augment_right < 0)) (PreH2 : (top > 0)) (PreH3 : (0 <= top)) (PreH4 : (top <= left_size_pre)) (PreH5 : ((-1) <= augment_right)) (PreH6 : (augment_right < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left)) (PreH16 : (left < left_size_pre)) (PreH17 : (0 <= result)) (PreH18 : (result <= left)) (PreH19 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top)) (PreH21 : (top <= left_size_pre)) (PreH22 : ((-1) <= augment_right)) (PreH23 : (augment_right < right_size_pre)) (PreH24 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH25 : (0 <= top_2)) (PreH26 : (top_2 <= left_size_pre)) (PreH27 : ((-1) <= augment_right_2)) (PreH28 : (augment_right_2 < right_size_pre)) (PreH29 : (0 <= left_size_pre)) (PreH30 : (left_size_pre <= 1000)) (PreH31 : (0 <= right_size_pre)) (PreH32 : (right_size_pre <= 1000)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs left_size_pre right_size_pre us vs )) (PreH37 : (0 <= left_2)) (PreH38 : (left_2 < left_size_pre)) (PreH39 : (0 <= result_2)) (PreH40 : (result_2 <= left_2)) (PreH41 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH42 : (top_2 = 0)) (PreH43 : (augment_right_2 = (-1))) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  (IntArray.full parent_right right_size_pre mm_parents_11 )
  **  (IntArray.full stack_left top mm_stack_12 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_13 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 < top) ” 
  &&  “ (augment_right = (-1)) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right ) ” 
  &&  “ (0 <= (Znth ((top - 1 )) (mm_stack_12) (0))) ” 
  &&  “ ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left) ” 
  &&  “ (0 <= (Znth ((top - 1 )) (mm_steps_13) (0))) ” 
  &&  “ ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  (IntArray.full parent_right right_size_pre mm_parents_11 )
  **  (IntArray.full stack_left top mm_stack_12 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_13 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (PreH1 : (augment_right < 0)) (PreH2 : (top > 0)) (PreH3 : (0 <= top)) (PreH4 : (top <= left_size_pre)) (PreH5 : ((-1) <= augment_right)) (PreH6 : (augment_right < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left)) (PreH16 : (left < left_size_pre)) (PreH17 : (0 <= result)) (PreH18 : (result <= left)) (PreH19 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top)) (PreH21 : (top <= left_size_pre)) (PreH22 : ((-1) <= augment_right)) (PreH23 : (augment_right < right_size_pre)) (PreH24 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH25 : (0 <= top_2)) (PreH26 : (top_2 <= left_size_pre)) (PreH27 : ((-1) <= augment_right_2)) (PreH28 : (augment_right_2 < right_size_pre)) (PreH29 : (0 <= left_size_pre)) (PreH30 : (left_size_pre <= 1000)) (PreH31 : (0 <= right_size_pre)) (PreH32 : (right_size_pre <= 1000)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs left_size_pre right_size_pre us vs )) (PreH37 : (0 <= left_2)) (PreH38 : (left_2 < left_size_pre)) (PreH39 : (0 <= result_2)) (PreH40 : (result_2 <= left_2)) (PreH41 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH42 : (top_2 = 0)) (PreH43 : (augment_right_2 = (-1))) ,
  TT && emp 
|--
  “ ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre) ” 
  &&  “ (0 <= (Znth ((top - 1 )) (mm_steps_13) (0))) ” 
  &&  “ ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left) ” 
  &&  “ (0 <= (Znth ((top - 1 )) (mm_stack_12) (0))) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_14_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (PreH1 : (augment_right < 0)) (PreH2 : (top > 0)) (PreH3 : (0 <= top)) (PreH4 : (top <= left_size_pre)) (PreH5 : ((-1) <= augment_right)) (PreH6 : (augment_right < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left)) (PreH16 : (left < left_size_pre)) (PreH17 : (0 <= result)) (PreH18 : (result <= left)) (PreH19 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top)) (PreH21 : (top <= left_size_pre)) (PreH22 : ((-1) <= augment_right)) (PreH23 : (augment_right < right_size_pre)) (PreH24 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH25 : (0 <= top_2)) (PreH26 : (top_2 <= left_size_pre)) (PreH27 : ((-1) <= augment_right_2)) (PreH28 : (augment_right_2 < right_size_pre)) (PreH29 : (0 <= left_size_pre)) (PreH30 : (left_size_pre <= 1000)) (PreH31 : (0 <= right_size_pre)) (PreH32 : (right_size_pre <= 1000)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs left_size_pre right_size_pre us vs )) (PreH37 : (0 <= left_2)) (PreH38 : (left_2 < left_size_pre)) (PreH39 : (0 <= result_2)) (PreH40 : (result_2 <= left_2)) (PreH41 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH42 : (top_2 = 0)) (PreH43 : (augment_right_2 = (-1))) ,
  ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre)
.

Definition algoveri_max_matching_entail_wit_14_split_goal_2 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (PreH1 : (augment_right < 0)) (PreH2 : (top > 0)) (PreH3 : (0 <= top)) (PreH4 : (top <= left_size_pre)) (PreH5 : ((-1) <= augment_right)) (PreH6 : (augment_right < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left)) (PreH16 : (left < left_size_pre)) (PreH17 : (0 <= result)) (PreH18 : (result <= left)) (PreH19 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top)) (PreH21 : (top <= left_size_pre)) (PreH22 : ((-1) <= augment_right)) (PreH23 : (augment_right < right_size_pre)) (PreH24 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH25 : (0 <= top_2)) (PreH26 : (top_2 <= left_size_pre)) (PreH27 : ((-1) <= augment_right_2)) (PreH28 : (augment_right_2 < right_size_pre)) (PreH29 : (0 <= left_size_pre)) (PreH30 : (left_size_pre <= 1000)) (PreH31 : (0 <= right_size_pre)) (PreH32 : (right_size_pre <= 1000)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs left_size_pre right_size_pre us vs )) (PreH37 : (0 <= left_2)) (PreH38 : (left_2 < left_size_pre)) (PreH39 : (0 <= result_2)) (PreH40 : (result_2 <= left_2)) (PreH41 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH42 : (top_2 = 0)) (PreH43 : (augment_right_2 = (-1))) ,
  (0 <= (Znth ((top - 1 )) (mm_steps_13) (0)))
.

Definition algoveri_max_matching_entail_wit_14_split_goal_3 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (PreH1 : (augment_right < 0)) (PreH2 : (top > 0)) (PreH3 : (0 <= top)) (PreH4 : (top <= left_size_pre)) (PreH5 : ((-1) <= augment_right)) (PreH6 : (augment_right < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left)) (PreH16 : (left < left_size_pre)) (PreH17 : (0 <= result)) (PreH18 : (result <= left)) (PreH19 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top)) (PreH21 : (top <= left_size_pre)) (PreH22 : ((-1) <= augment_right)) (PreH23 : (augment_right < right_size_pre)) (PreH24 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH25 : (0 <= top_2)) (PreH26 : (top_2 <= left_size_pre)) (PreH27 : ((-1) <= augment_right_2)) (PreH28 : (augment_right_2 < right_size_pre)) (PreH29 : (0 <= left_size_pre)) (PreH30 : (left_size_pre <= 1000)) (PreH31 : (0 <= right_size_pre)) (PreH32 : (right_size_pre <= 1000)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs left_size_pre right_size_pre us vs )) (PreH37 : (0 <= left_2)) (PreH38 : (left_2 < left_size_pre)) (PreH39 : (0 <= result_2)) (PreH40 : (result_2 <= left_2)) (PreH41 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH42 : (top_2 = 0)) (PreH43 : (augment_right_2 = (-1))) ,
  ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left)
.

Definition algoveri_max_matching_entail_wit_14_split_goal_4 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (PreH1 : (augment_right < 0)) (PreH2 : (top > 0)) (PreH3 : (0 <= top)) (PreH4 : (top <= left_size_pre)) (PreH5 : ((-1) <= augment_right)) (PreH6 : (augment_right < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left)) (PreH16 : (left < left_size_pre)) (PreH17 : (0 <= result)) (PreH18 : (result <= left)) (PreH19 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top)) (PreH21 : (top <= left_size_pre)) (PreH22 : ((-1) <= augment_right)) (PreH23 : (augment_right < right_size_pre)) (PreH24 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH25 : (0 <= top_2)) (PreH26 : (top_2 <= left_size_pre)) (PreH27 : ((-1) <= augment_right_2)) (PreH28 : (augment_right_2 < right_size_pre)) (PreH29 : (0 <= left_size_pre)) (PreH30 : (left_size_pre <= 1000)) (PreH31 : (0 <= right_size_pre)) (PreH32 : (right_size_pre <= 1000)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs left_size_pre right_size_pre us vs )) (PreH37 : (0 <= left_2)) (PreH38 : (left_2 < left_size_pre)) (PreH39 : (0 <= result_2)) (PreH40 : (result_2 <= left_2)) (PreH41 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH42 : (top_2 = 0)) (PreH43 : (augment_right_2 = (-1))) ,
  (0 <= (Znth ((top - 1 )) (mm_stack_12) (0)))
.

Definition algoveri_max_matching_entail_wit_15 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top)) (PreH19 : (top <= left_size_pre)) (PreH20 : ((-1) <= augment_right)) (PreH21 : (augment_right < right_size_pre)) (PreH22 : (0 < top)) (PreH23 : (augment_right = (-1))) (PreH24 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH25 : (0 <= (Znth ((top - 1 )) (mm_stack_12) (0)))) (PreH26 : ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left)) (PreH27 : (0 <= (Znth ((top - 1 )) (mm_steps_13) (0)))) (PreH28 : ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre)) ,
  (IntArray.full stack_next top mm_steps_13 )
  **  (IntArray.full stack_left top mm_stack_12 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  (IntArray.full parent_right right_size_pre mm_parents_11 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  EX (mm_seen_values_15: (@list Z))  (mm_parents_16: (@list Z))  (mm_stack_17: (@list Z))  (mm_steps_18: (@list Z))  (mm_finished_19: (@list Z)) ,
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 < top) ” 
  &&  “ (0 <= (Znth (top - 1 ) mm_stack_12 0)) ” 
  &&  “ ((Znth (top - 1 ) mm_stack_12 0) <= left) ” 
  &&  “ (0 = 0) ” 
  &&  “ (augment_right = (-1)) ” 
  &&  “ (0 <= (Znth (top - 1 ) mm_steps_13 0)) ” 
  &&  “ ((Znth (top - 1 ) mm_steps_13 0) <= right_size_pre) ” 
  &&  “ (RowState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_15 mm_parents_16 mm_stack_17 mm_steps_18 mm_finished_19 (Znth (top - 1 ) mm_stack_12 0) (Znth (top - 1 ) mm_steps_13 0) ) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) ) ” 
  &&  “ (StackSize mm_stack_12 top ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 < top) ” 
  &&  “ (augment_right = (-1)) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right ) ” 
  &&  “ (0 <= (Znth ((top - 1 )) (mm_stack_12) (0))) ” 
  &&  “ ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left) ” 
  &&  “ (0 <= (Znth ((top - 1 )) (mm_steps_13) (0))) ” 
  &&  “ ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_15 )
  **  (IntArray.full parent_right right_size_pre mm_parents_16 )
  **  (IntArray.full stack_left top mm_stack_17 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_18 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top)) (PreH19 : (top <= left_size_pre)) (PreH20 : ((-1) <= augment_right)) (PreH21 : (augment_right < right_size_pre)) (PreH22 : (0 < top)) (PreH23 : (augment_right = (-1))) (PreH24 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH25 : (0 <= (Znth ((top - 1 )) (mm_stack_12) (0)))) (PreH26 : ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left)) (PreH27 : (0 <= (Znth ((top - 1 )) (mm_steps_13) (0)))) (PreH28 : ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre)) ,
  TT && emp 
|--
  EX (mm_finished_19: (@list Z)) ,
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 <= (Znth (top - 1 ) mm_stack_12 0)) ” 
  &&  “ ((Znth (top - 1 ) mm_stack_12 0) <= left) ” 
  &&  “ (0 <= (Znth (top - 1 ) mm_steps_13 0)) ” 
  &&  “ ((Znth (top - 1 ) mm_steps_13 0) <= right_size_pre) ” 
  &&  “ (RowState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_19 (Znth (top - 1 ) mm_stack_12 0) (Znth (top - 1 ) mm_steps_13 0) ) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) ) ” 
  &&  “ (StackSize mm_stack_12 top ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_16 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (stack_next: Z) (stack_left: Z) (parent_right: Z) (seen: Z) (match_r: Z) (adj: Z) (r: Z) (advanced: Z) (x: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (mm_seen_values_15: (@list Z)) (mm_parents_16: (@list Z)) (mm_stack_17: (@list Z)) (mm_steps_18: (@list Z)) (mm_finished_19: (@list Z)) (PreH1 : (r < right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top)) (PreH20 : (top <= left_size_pre)) (PreH21 : ((-1) <= augment_right)) (PreH22 : (augment_right < right_size_pre)) (PreH23 : (0 < top)) (PreH24 : (0 <= x)) (PreH25 : (x <= left)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r <= right_size_pre)) (PreH30 : (RowState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_15 mm_parents_16 mm_stack_17 mm_steps_18 mm_finished_19 x r )) (PreH31 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH32 : (StackSize mm_stack_12 top )) (PreH33 : (0 <= top_2)) (PreH34 : (top_2 <= left_size_pre)) (PreH35 : ((-1) <= augment_right_2)) (PreH36 : (augment_right_2 < right_size_pre)) (PreH37 : (0 <= left_size_pre)) (PreH38 : (left_size_pre <= 1000)) (PreH39 : (0 <= right_size_pre)) (PreH40 : (right_size_pre <= 1000)) (PreH41 : (0 <= m_pre)) (PreH42 : (m_pre <= INT_MAX)) (PreH43 : (m_pre = (Zlength (us)))) (PreH44 : (Inputs left_size_pre right_size_pre us vs )) (PreH45 : (0 <= left_2)) (PreH46 : (left_2 < left_size_pre)) (PreH47 : (0 <= result_2)) (PreH48 : (result_2 <= left_2)) (PreH49 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH50 : (0 <= top_2)) (PreH51 : (top_2 <= left_size_pre)) (PreH52 : ((-1) <= augment_right_2)) (PreH53 : (augment_right_2 < right_size_pre)) (PreH54 : (0 < top_2)) (PreH55 : (augment_right_2 = (-1))) (PreH56 : (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right_2 )) (PreH57 : (0 <= (Znth ((top_2 - 1 )) (mm_stack_12) (0)))) (PreH58 : ((Znth ((top_2 - 1 )) (mm_stack_12) (0)) <= left_2)) (PreH59 : (0 <= (Znth ((top_2 - 1 )) (mm_steps_13) (0)))) (PreH60 : ((Znth ((top_2 - 1 )) (mm_steps_13) (0)) <= right_size_pre)) ,
  (IntArray.full stack_next top (replace_Znth ((top - 1 )) ((r + 1 )) (mm_steps_18)) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_15 )
  **  (IntArray.full parent_right right_size_pre mm_parents_16 )
  **  (IntArray.full stack_left top mm_stack_17 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  EX (mm_seen_values_20: (@list Z))  (mm_parents_21: (@list Z))  (mm_stack_22: (@list Z))  (mm_steps_23: (@list Z))  (mm_finished_24: (@list Z)) ,
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 < top) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left) ” 
  &&  “ (advanced = 0) ” 
  &&  “ (augment_right = (-1)) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (0 <= ((x * right_size_pre ) + r )) ” 
  &&  “ (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre )) ” 
  &&  “ (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r ) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) ) ” 
  &&  “ (StackSize mm_stack_12 top ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_20 )
  **  (IntArray.full parent_right right_size_pre mm_parents_21 )
  **  (IntArray.full stack_left top mm_stack_22 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_23 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (r: Z) (advanced: Z) (x: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (mm_seen_values_15: (@list Z)) (mm_parents_16: (@list Z)) (mm_stack_17: (@list Z)) (mm_steps_18: (@list Z)) (mm_finished_19: (@list Z)) (PreH1 : (r < right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top)) (PreH20 : (top <= left_size_pre)) (PreH21 : ((-1) <= augment_right)) (PreH22 : (augment_right < right_size_pre)) (PreH23 : (0 < top)) (PreH24 : (0 <= x)) (PreH25 : (x <= left)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r <= right_size_pre)) (PreH30 : (RowState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_15 mm_parents_16 mm_stack_17 mm_steps_18 mm_finished_19 x r )) (PreH31 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH32 : (StackSize mm_stack_12 top )) (PreH33 : (0 <= top_2)) (PreH34 : (top_2 <= left_size_pre)) (PreH35 : ((-1) <= augment_right_2)) (PreH36 : (augment_right_2 < right_size_pre)) (PreH37 : (0 <= left_size_pre)) (PreH38 : (left_size_pre <= 1000)) (PreH39 : (0 <= right_size_pre)) (PreH40 : (right_size_pre <= 1000)) (PreH41 : (0 <= m_pre)) (PreH42 : (m_pre <= INT_MAX)) (PreH43 : (m_pre = (Zlength (us)))) (PreH44 : (Inputs left_size_pre right_size_pre us vs )) (PreH45 : (0 <= left_2)) (PreH46 : (left_2 < left_size_pre)) (PreH47 : (0 <= result_2)) (PreH48 : (result_2 <= left_2)) (PreH49 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH50 : (0 <= top_2)) (PreH51 : (top_2 <= left_size_pre)) (PreH52 : ((-1) <= augment_right_2)) (PreH53 : (augment_right_2 < right_size_pre)) (PreH54 : (0 < top_2)) (PreH55 : (augment_right_2 = (-1))) (PreH56 : (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right_2 )) (PreH57 : (0 <= (Znth ((top_2 - 1 )) (mm_stack_12) (0)))) (PreH58 : ((Znth ((top_2 - 1 )) (mm_stack_12) (0)) <= left_2)) (PreH59 : (0 <= (Znth ((top_2 - 1 )) (mm_steps_13) (0)))) (PreH60 : ((Znth ((top_2 - 1 )) (mm_steps_13) (0)) <= right_size_pre)) ,
  TT && emp 
|--
  EX (mm_finished_24: (@list Z)) ,
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= (Zlength (us))) ” 
  &&  “ ((Zlength (us)) <= INT_MAX) ” 
  &&  “ ((Zlength (us)) = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 <= ((x * right_size_pre ) + r )) ” 
  &&  “ (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre )) ” 
  &&  “ (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_15 mm_parents_16 mm_stack_17 (replace_Znth ((top - 1 )) ((r + 1 )) (mm_steps_18)) mm_finished_24 x r ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_17 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_20: (@list Z)) (mm_parents_21: (@list Z)) (mm_stack_22: (@list Z)) (mm_steps_23: (@list Z)) (mm_finished_24: (@list Z)) (PreH1 : ((Znth r mm_base_values_8 0) >= 0)) (PreH2 : ((Znth r mm_seen_values_20 0) = 0)) (PreH3 : ((Znth ((x * right_size_pre ) + r ) mm_matrix_7 0) <> 0)) (PreH4 : (0 <= top)) (PreH5 : (top <= left_size_pre)) (PreH6 : ((-1) <= augment_right)) (PreH7 : (augment_right < right_size_pre)) (PreH8 : (0 <= left_size_pre)) (PreH9 : (left_size_pre <= 1000)) (PreH10 : (0 <= right_size_pre)) (PreH11 : (right_size_pre <= 1000)) (PreH12 : (0 <= m_pre)) (PreH13 : (m_pre <= INT_MAX)) (PreH14 : (m_pre = (Zlength (us)))) (PreH15 : (Inputs left_size_pre right_size_pre us vs )) (PreH16 : (0 <= left)) (PreH17 : (left < left_size_pre)) (PreH18 : (0 <= result)) (PreH19 : (result <= left)) (PreH20 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH21 : (0 <= top)) (PreH22 : (top <= left_size_pre)) (PreH23 : ((-1) <= augment_right)) (PreH24 : (augment_right < right_size_pre)) (PreH25 : (0 < top)) (PreH26 : (0 <= x)) (PreH27 : (x <= left)) (PreH28 : (advanced = 0)) (PreH29 : (augment_right = (-1))) (PreH30 : (0 <= r)) (PreH31 : (r < right_size_pre)) (PreH32 : (0 <= ((x * right_size_pre ) + r ))) (PreH33 : (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre ))) (PreH34 : (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r )) (PreH35 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH36 : (StackSize mm_stack_12 top )) ,
  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full parent_right right_size_pre (replace_Znth (r) (x) (mm_parents_21)) )
  **  (IntArray.full seen right_size_pre (replace_Znth (r) (1) (mm_seen_values_20)) )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full stack_left top mm_stack_22 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_23 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  EX (mm_seen_values_25: (@list Z))  (mm_parents_26: (@list Z))  (mm_stack_27: (@list Z))  (mm_steps_28: (@list Z))  (mm_finished_29: (@list Z)) ,
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 < top) ” 
  &&  “ (top < left_size_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left) ” 
  &&  “ (advanced = 0) ” 
  &&  “ (augment_right = (-1)) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (0 <= (Znth (r) (mm_base_values_8) (0))) ” 
  &&  “ ((Znth (r) (mm_base_values_8) (0)) < left) ” 
  &&  “ (PushReady (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_25 mm_parents_26 mm_stack_27 mm_steps_28 mm_finished_29 x r ) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) ) ” 
  &&  “ (StackSize mm_stack_12 top ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_25 )
  **  (IntArray.full parent_right right_size_pre mm_parents_26 )
  **  (IntArray.full stack_left top mm_stack_27 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_28 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (mm_seen_values_20: (@list Z)) (mm_parents_21: (@list Z)) (mm_stack_22: (@list Z)) (mm_steps_23: (@list Z)) (mm_finished_24: (@list Z)) (PreH1 : ((Znth r mm_base_values_8 0) >= 0)) (PreH2 : ((Znth r mm_seen_values_20 0) = 0)) (PreH3 : ((Znth ((x * right_size_pre ) + r ) mm_matrix_7 0) <> 0)) (PreH4 : (0 <= top)) (PreH5 : (top <= left_size_pre)) (PreH6 : ((-1) <= augment_right)) (PreH7 : (augment_right < right_size_pre)) (PreH8 : (0 <= left_size_pre)) (PreH9 : (left_size_pre <= 1000)) (PreH10 : (0 <= right_size_pre)) (PreH11 : (right_size_pre <= 1000)) (PreH12 : (0 <= m_pre)) (PreH13 : (m_pre <= INT_MAX)) (PreH14 : (m_pre = (Zlength (us)))) (PreH15 : (Inputs left_size_pre right_size_pre us vs )) (PreH16 : (0 <= left)) (PreH17 : (left < left_size_pre)) (PreH18 : (0 <= result)) (PreH19 : (result <= left)) (PreH20 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH21 : (0 <= top)) (PreH22 : (top <= left_size_pre)) (PreH23 : ((-1) <= augment_right)) (PreH24 : (augment_right < right_size_pre)) (PreH25 : (0 < top)) (PreH26 : (0 <= x)) (PreH27 : (x <= left)) (PreH28 : (advanced = 0)) (PreH29 : (augment_right = (-1))) (PreH30 : (0 <= r)) (PreH31 : (r < right_size_pre)) (PreH32 : (0 <= ((x * right_size_pre ) + r ))) (PreH33 : (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre ))) (PreH34 : (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r )) (PreH35 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH36 : (StackSize mm_stack_12 top )) ,
  TT && emp 
|--
  EX (mm_finished_29: (@list Z)) ,
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (top < left_size_pre) ” 
  &&  “ (0 <= (Znth (r) (mm_base_values_8) (0))) ” 
  &&  “ ((Znth (r) (mm_base_values_8) (0)) < left) ” 
  &&  “ (PushReady (GraphEdges (us) (vs)) left right_size_pre mm_old_9 (replace_Znth (r) (1) (mm_seen_values_20)) (replace_Znth (r) (x) (mm_parents_21)) mm_stack_22 mm_steps_23 mm_finished_29 x r ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_18_1 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_20: (@list Z)) (mm_parents_21: (@list Z)) (mm_stack_22: (@list Z)) (mm_steps_23: (@list Z)) (mm_finished_24: (@list Z)) (PreH1 : ((Znth ((x * right_size_pre ) + r ) mm_matrix_7 0) = 0)) (PreH2 : (0 <= top_2)) (PreH3 : (top_2 <= left_size_pre)) (PreH4 : ((-1) <= augment_right_2)) (PreH5 : (augment_right_2 < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left_2)) (PreH15 : (left_2 < left_size_pre)) (PreH16 : (0 <= result_2)) (PreH17 : (result_2 <= left_2)) (PreH18 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top_2)) (PreH20 : (top_2 <= left_size_pre)) (PreH21 : ((-1) <= augment_right_2)) (PreH22 : (augment_right_2 < right_size_pre)) (PreH23 : (0 < top_2)) (PreH24 : (0 <= x)) (PreH25 : (x <= left_2)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right_2 = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r < right_size_pre)) (PreH30 : (0 <= ((x * right_size_pre ) + r ))) (PreH31 : (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre ))) (PreH32 : (RowOpen (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r )) (PreH33 : (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH34 : (StackSize mm_stack_12 top_2 )) ,
  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_20 )
  **  (IntArray.full parent_right right_size_pre mm_parents_21 )
  **  (IntArray.full stack_left top_2 mm_stack_22 )
  **  (IntArray.undef_seg stack_left top_2 left_size_pre )
  **  (IntArray.full stack_next top_2 mm_steps_23 )
  **  (IntArray.undef_seg stack_next top_2 left_size_pre )
|--
  EX (mm_seen_values_15: (@list Z))  (mm_parents_16: (@list Z))  (mm_stack_17: (@list Z))  (mm_steps_18: (@list Z))  (mm_finished_19: (@list Z))  (top: Z)  (augment_right: Z)  (left: Z)  (result: Z) ,
  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left_2) ” 
  &&  “ (left_2 < left_size_pre) ” 
  &&  “ (0 <= result_2) ” 
  &&  “ (result_2 <= left_2) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (0 < top_2) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left_2) ” 
  &&  “ (advanced = 0) ” 
  &&  “ (augment_right_2 = (-1)) ” 
  &&  “ (0 <= (r + 1 )) ” 
  &&  “ ((r + 1 ) <= right_size_pre) ” 
  &&  “ (RowState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_15 mm_parents_16 mm_stack_17 mm_steps_18 mm_finished_19 x (r + 1 ) ) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) ) ” 
  &&  “ (StackSize mm_stack_12 top_2 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 < top) ” 
  &&  “ (augment_right = (-1)) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right ) ” 
  &&  “ (0 <= (Znth ((top - 1 )) (mm_stack_12) (0))) ” 
  &&  “ ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left) ” 
  &&  “ (0 <= (Znth ((top - 1 )) (mm_steps_13) (0))) ” 
  &&  “ ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_15 )
  **  (IntArray.full parent_right right_size_pre mm_parents_16 )
  **  (IntArray.full stack_left top_2 mm_stack_17 )
  **  (IntArray.undef_seg stack_left top_2 left_size_pre )
  **  (IntArray.full stack_next top_2 mm_steps_18 )
  **  (IntArray.undef_seg stack_next top_2 left_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (x: Z) (advanced: Z) (r: Z) (mm_seen_values_20: (@list Z)) (mm_parents_21: (@list Z)) (mm_stack_22: (@list Z)) (mm_steps_23: (@list Z)) (mm_finished_24: (@list Z)) (PreH1 : ((Znth ((x * right_size_pre ) + r ) mm_matrix_7 0) = 0)) (PreH2 : (0 <= top_2)) (PreH3 : (top_2 <= left_size_pre)) (PreH4 : ((-1) <= augment_right_2)) (PreH5 : (augment_right_2 < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left_2)) (PreH15 : (left_2 < left_size_pre)) (PreH16 : (0 <= result_2)) (PreH17 : (result_2 <= left_2)) (PreH18 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top_2)) (PreH20 : (top_2 <= left_size_pre)) (PreH21 : ((-1) <= augment_right_2)) (PreH22 : (augment_right_2 < right_size_pre)) (PreH23 : (0 < top_2)) (PreH24 : (0 <= x)) (PreH25 : (x <= left_2)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right_2 = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r < right_size_pre)) (PreH30 : (0 <= ((x * right_size_pre ) + r ))) (PreH31 : (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre ))) (PreH32 : (RowOpen (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r )) (PreH33 : (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH34 : (StackSize mm_stack_12 top_2 )) ,
  TT && emp 
|--
  EX (mm_finished_19: (@list Z))  (top: Z)  (left: Z)  (result: Z) ,
  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 <= (r + 1 )) ” 
  &&  “ ((r + 1 ) <= right_size_pre) ” 
  &&  “ (RowState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_19 x (r + 1 ) ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 < top) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) ) ” 
  &&  “ (0 <= (Znth ((top - 1 )) (mm_stack_12) (0))) ” 
  &&  “ ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left) ” 
  &&  “ (0 <= (Znth ((top - 1 )) (mm_steps_13) (0))) ” 
  &&  “ ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_18_2 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_20: (@list Z)) (mm_parents_21: (@list Z)) (mm_stack_22: (@list Z)) (mm_steps_23: (@list Z)) (mm_finished_24: (@list Z)) (PreH1 : ((Znth r mm_seen_values_20 0) <> 0)) (PreH2 : ((Znth ((x * right_size_pre ) + r ) mm_matrix_7 0) <> 0)) (PreH3 : (0 <= top_2)) (PreH4 : (top_2 <= left_size_pre)) (PreH5 : ((-1) <= augment_right_2)) (PreH6 : (augment_right_2 < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left_2)) (PreH16 : (left_2 < left_size_pre)) (PreH17 : (0 <= result_2)) (PreH18 : (result_2 <= left_2)) (PreH19 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top_2)) (PreH21 : (top_2 <= left_size_pre)) (PreH22 : ((-1) <= augment_right_2)) (PreH23 : (augment_right_2 < right_size_pre)) (PreH24 : (0 < top_2)) (PreH25 : (0 <= x)) (PreH26 : (x <= left_2)) (PreH27 : (advanced = 0)) (PreH28 : (augment_right_2 = (-1))) (PreH29 : (0 <= r)) (PreH30 : (r < right_size_pre)) (PreH31 : (0 <= ((x * right_size_pre ) + r ))) (PreH32 : (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre ))) (PreH33 : (RowOpen (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r )) (PreH34 : (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH35 : (StackSize mm_stack_12 top_2 )) ,
  (IntArray.full seen right_size_pre mm_seen_values_20 )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full parent_right right_size_pre mm_parents_21 )
  **  (IntArray.full stack_left top_2 mm_stack_22 )
  **  (IntArray.undef_seg stack_left top_2 left_size_pre )
  **  (IntArray.full stack_next top_2 mm_steps_23 )
  **  (IntArray.undef_seg stack_next top_2 left_size_pre )
|--
  EX (mm_seen_values_15: (@list Z))  (mm_parents_16: (@list Z))  (mm_stack_17: (@list Z))  (mm_steps_18: (@list Z))  (mm_finished_19: (@list Z))  (top: Z)  (augment_right: Z)  (left: Z)  (result: Z) ,
  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left_2) ” 
  &&  “ (left_2 < left_size_pre) ” 
  &&  “ (0 <= result_2) ” 
  &&  “ (result_2 <= left_2) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (0 < top_2) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left_2) ” 
  &&  “ (advanced = 0) ” 
  &&  “ (augment_right_2 = (-1)) ” 
  &&  “ (0 <= (r + 1 )) ” 
  &&  “ ((r + 1 ) <= right_size_pre) ” 
  &&  “ (RowState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_15 mm_parents_16 mm_stack_17 mm_steps_18 mm_finished_19 x (r + 1 ) ) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) ) ” 
  &&  “ (StackSize mm_stack_12 top_2 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 < top) ” 
  &&  “ (augment_right = (-1)) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right ) ” 
  &&  “ (0 <= (Znth ((top - 1 )) (mm_stack_12) (0))) ” 
  &&  “ ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left) ” 
  &&  “ (0 <= (Znth ((top - 1 )) (mm_steps_13) (0))) ” 
  &&  “ ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_15 )
  **  (IntArray.full parent_right right_size_pre mm_parents_16 )
  **  (IntArray.full stack_left top_2 mm_stack_17 )
  **  (IntArray.undef_seg stack_left top_2 left_size_pre )
  **  (IntArray.full stack_next top_2 mm_steps_18 )
  **  (IntArray.undef_seg stack_next top_2 left_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (x: Z) (advanced: Z) (r: Z) (mm_seen_values_20: (@list Z)) (mm_parents_21: (@list Z)) (mm_stack_22: (@list Z)) (mm_steps_23: (@list Z)) (mm_finished_24: (@list Z)) (PreH1 : ((Znth r mm_seen_values_20 0) <> 0)) (PreH2 : ((Znth ((x * right_size_pre ) + r ) mm_matrix_7 0) <> 0)) (PreH3 : (0 <= top_2)) (PreH4 : (top_2 <= left_size_pre)) (PreH5 : ((-1) <= augment_right_2)) (PreH6 : (augment_right_2 < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left_2)) (PreH16 : (left_2 < left_size_pre)) (PreH17 : (0 <= result_2)) (PreH18 : (result_2 <= left_2)) (PreH19 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top_2)) (PreH21 : (top_2 <= left_size_pre)) (PreH22 : ((-1) <= augment_right_2)) (PreH23 : (augment_right_2 < right_size_pre)) (PreH24 : (0 < top_2)) (PreH25 : (0 <= x)) (PreH26 : (x <= left_2)) (PreH27 : (advanced = 0)) (PreH28 : (augment_right_2 = (-1))) (PreH29 : (0 <= r)) (PreH30 : (r < right_size_pre)) (PreH31 : (0 <= ((x * right_size_pre ) + r ))) (PreH32 : (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre ))) (PreH33 : (RowOpen (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r )) (PreH34 : (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH35 : (StackSize mm_stack_12 top_2 )) ,
  TT && emp 
|--
  EX (mm_finished_19: (@list Z))  (top: Z)  (left: Z)  (result: Z) ,
  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 <= (r + 1 )) ” 
  &&  “ ((r + 1 ) <= right_size_pre) ” 
  &&  “ (RowState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_19 x (r + 1 ) ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 < top) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) ) ” 
  &&  “ (0 <= (Znth ((top - 1 )) (mm_stack_12) (0))) ” 
  &&  “ ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left) ” 
  &&  “ (0 <= (Znth ((top - 1 )) (mm_steps_13) (0))) ” 
  &&  “ ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_19_1 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (stack_next: Z) (stack_left: Z) (parent_right: Z) (seen: Z) (match_r: Z) (adj: Z) (mm_seen_values_15: (@list Z)) (mm_parents_16: (@list Z)) (mm_stack_17: (@list Z)) (mm_steps_18: (@list Z)) (mm_finished_19: (@list Z)) (r: Z) (advanced: Z) (x: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (r >= right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top)) (PreH20 : (top <= left_size_pre)) (PreH21 : ((-1) <= augment_right)) (PreH22 : (augment_right < right_size_pre)) (PreH23 : (0 < top)) (PreH24 : (0 <= x)) (PreH25 : (x <= left)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r <= right_size_pre)) (PreH30 : (RowState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_15 mm_parents_16 mm_stack_17 mm_steps_18 mm_finished_19 x r )) (PreH31 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH32 : (StackSize mm_stack_12 top )) (PreH33 : (0 <= top_2)) (PreH34 : (top_2 <= left_size_pre)) (PreH35 : ((-1) <= augment_right_2)) (PreH36 : (augment_right_2 < right_size_pre)) (PreH37 : (0 <= left_size_pre)) (PreH38 : (left_size_pre <= 1000)) (PreH39 : (0 <= right_size_pre)) (PreH40 : (right_size_pre <= 1000)) (PreH41 : (0 <= m_pre)) (PreH42 : (m_pre <= INT_MAX)) (PreH43 : (m_pre = (Zlength (us)))) (PreH44 : (Inputs left_size_pre right_size_pre us vs )) (PreH45 : (0 <= left_2)) (PreH46 : (left_2 < left_size_pre)) (PreH47 : (0 <= result_2)) (PreH48 : (result_2 <= left_2)) (PreH49 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH50 : (0 <= top_2)) (PreH51 : (top_2 <= left_size_pre)) (PreH52 : ((-1) <= augment_right_2)) (PreH53 : (augment_right_2 < right_size_pre)) (PreH54 : (0 < top_2)) (PreH55 : (augment_right_2 = (-1))) (PreH56 : (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right_2 )) (PreH57 : (0 <= (Znth ((top_2 - 1 )) (mm_stack_12) (0)))) (PreH58 : ((Znth ((top_2 - 1 )) (mm_stack_12) (0)) <= left_2)) (PreH59 : (0 <= (Znth ((top_2 - 1 )) (mm_steps_13) (0)))) (PreH60 : ((Znth ((top_2 - 1 )) (mm_steps_13) (0)) <= right_size_pre)) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_15 )
  **  (IntArray.full parent_right right_size_pre mm_parents_16 )
  **  (IntArray.full stack_left top mm_stack_17 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_18 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  EX (mm_seen_values_30: (@list Z))  (mm_parents_31: (@list Z))  (mm_stack_32: (@list Z))  (mm_steps_33: (@list Z))  (mm_finished_34: (@list Z)) ,
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left) ” 
  &&  “ (0 <= advanced) ” 
  &&  “ (advanced <= 1) ” 
  &&  “ (RowResult (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_30 mm_parents_31 mm_stack_32 mm_steps_33 mm_finished_34 x advanced augment_right ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_30 )
  **  (IntArray.full parent_right right_size_pre mm_parents_31 )
  **  (IntArray.full stack_left top mm_stack_32 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_33 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (mm_seen_values_15: (@list Z)) (mm_parents_16: (@list Z)) (mm_stack_17: (@list Z)) (mm_steps_18: (@list Z)) (mm_finished_19: (@list Z)) (r: Z) (advanced: Z) (x: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (r >= right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top)) (PreH20 : (top <= left_size_pre)) (PreH21 : ((-1) <= augment_right)) (PreH22 : (augment_right < right_size_pre)) (PreH23 : (0 < top)) (PreH24 : (0 <= x)) (PreH25 : (x <= left)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r <= right_size_pre)) (PreH30 : (RowState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_15 mm_parents_16 mm_stack_17 mm_steps_18 mm_finished_19 x r )) (PreH31 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH32 : (StackSize mm_stack_12 top )) (PreH33 : (0 <= top_2)) (PreH34 : (top_2 <= left_size_pre)) (PreH35 : ((-1) <= augment_right_2)) (PreH36 : (augment_right_2 < right_size_pre)) (PreH37 : (0 <= left_size_pre)) (PreH38 : (left_size_pre <= 1000)) (PreH39 : (0 <= right_size_pre)) (PreH40 : (right_size_pre <= 1000)) (PreH41 : (0 <= m_pre)) (PreH42 : (m_pre <= INT_MAX)) (PreH43 : (m_pre = (Zlength (us)))) (PreH44 : (Inputs left_size_pre right_size_pre us vs )) (PreH45 : (0 <= left_2)) (PreH46 : (left_2 < left_size_pre)) (PreH47 : (0 <= result_2)) (PreH48 : (result_2 <= left_2)) (PreH49 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH50 : (0 <= top_2)) (PreH51 : (top_2 <= left_size_pre)) (PreH52 : ((-1) <= augment_right_2)) (PreH53 : (augment_right_2 < right_size_pre)) (PreH54 : (0 < top_2)) (PreH55 : (augment_right_2 = (-1))) (PreH56 : (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right_2 )) (PreH57 : (0 <= (Znth ((top_2 - 1 )) (mm_stack_12) (0)))) (PreH58 : ((Znth ((top_2 - 1 )) (mm_stack_12) (0)) <= left_2)) (PreH59 : (0 <= (Znth ((top_2 - 1 )) (mm_steps_13) (0)))) (PreH60 : ((Znth ((top_2 - 1 )) (mm_steps_13) (0)) <= right_size_pre)) ,
  TT && emp 
|--
  EX (mm_finished_34: (@list Z)) ,
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= (Zlength (us))) ” 
  &&  “ ((Zlength (us)) <= INT_MAX) ” 
  &&  “ ((Zlength (us)) = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (RowResult (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_15 mm_parents_16 mm_stack_17 mm_steps_18 mm_finished_34 x 0 (-1) ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_19_2 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_20: (@list Z)) (mm_parents_21: (@list Z)) (mm_stack_22: (@list Z)) (mm_steps_23: (@list Z)) (mm_finished_24: (@list Z)) (PreH1 : ((Znth r mm_base_values_8 0) < 0)) (PreH2 : ((Znth r mm_seen_values_20 0) = 0)) (PreH3 : ((Znth ((x * right_size_pre ) + r ) mm_matrix_7 0) <> 0)) (PreH4 : (0 <= top)) (PreH5 : (top <= left_size_pre)) (PreH6 : ((-1) <= augment_right)) (PreH7 : (augment_right < right_size_pre)) (PreH8 : (0 <= left_size_pre)) (PreH9 : (left_size_pre <= 1000)) (PreH10 : (0 <= right_size_pre)) (PreH11 : (right_size_pre <= 1000)) (PreH12 : (0 <= m_pre)) (PreH13 : (m_pre <= INT_MAX)) (PreH14 : (m_pre = (Zlength (us)))) (PreH15 : (Inputs left_size_pre right_size_pre us vs )) (PreH16 : (0 <= left)) (PreH17 : (left < left_size_pre)) (PreH18 : (0 <= result)) (PreH19 : (result <= left)) (PreH20 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH21 : (0 <= top)) (PreH22 : (top <= left_size_pre)) (PreH23 : ((-1) <= augment_right)) (PreH24 : (augment_right < right_size_pre)) (PreH25 : (0 < top)) (PreH26 : (0 <= x)) (PreH27 : (x <= left)) (PreH28 : (advanced = 0)) (PreH29 : (augment_right = (-1))) (PreH30 : (0 <= r)) (PreH31 : (r < right_size_pre)) (PreH32 : (0 <= ((x * right_size_pre ) + r ))) (PreH33 : (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre ))) (PreH34 : (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r )) (PreH35 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH36 : (StackSize mm_stack_12 top )) ,
  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full parent_right right_size_pre (replace_Znth (r) (x) (mm_parents_21)) )
  **  (IntArray.full seen right_size_pre (replace_Znth (r) (1) (mm_seen_values_20)) )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full stack_left top mm_stack_22 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_23 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  EX (mm_seen_values_30: (@list Z))  (mm_parents_31: (@list Z))  (mm_stack_32: (@list Z))  (mm_steps_33: (@list Z))  (mm_finished_34: (@list Z)) ,
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left) ” 
  &&  “ (0 <= advanced) ” 
  &&  “ (advanced <= 1) ” 
  &&  “ (RowResult (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_30 mm_parents_31 mm_stack_32 mm_steps_33 mm_finished_34 x advanced r ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_30 )
  **  (IntArray.full parent_right right_size_pre mm_parents_31 )
  **  (IntArray.full stack_left top mm_stack_32 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_33 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (mm_seen_values_20: (@list Z)) (mm_parents_21: (@list Z)) (mm_stack_22: (@list Z)) (mm_steps_23: (@list Z)) (mm_finished_24: (@list Z)) (PreH1 : ((Znth r mm_base_values_8 0) < 0)) (PreH2 : ((Znth r mm_seen_values_20 0) = 0)) (PreH3 : ((Znth ((x * right_size_pre ) + r ) mm_matrix_7 0) <> 0)) (PreH4 : (0 <= top)) (PreH5 : (top <= left_size_pre)) (PreH6 : ((-1) <= augment_right)) (PreH7 : (augment_right < right_size_pre)) (PreH8 : (0 <= left_size_pre)) (PreH9 : (left_size_pre <= 1000)) (PreH10 : (0 <= right_size_pre)) (PreH11 : (right_size_pre <= 1000)) (PreH12 : (0 <= m_pre)) (PreH13 : (m_pre <= INT_MAX)) (PreH14 : (m_pre = (Zlength (us)))) (PreH15 : (Inputs left_size_pre right_size_pre us vs )) (PreH16 : (0 <= left)) (PreH17 : (left < left_size_pre)) (PreH18 : (0 <= result)) (PreH19 : (result <= left)) (PreH20 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH21 : (0 <= top)) (PreH22 : (top <= left_size_pre)) (PreH23 : ((-1) <= augment_right)) (PreH24 : (augment_right < right_size_pre)) (PreH25 : (0 < top)) (PreH26 : (0 <= x)) (PreH27 : (x <= left)) (PreH28 : (advanced = 0)) (PreH29 : (augment_right = (-1))) (PreH30 : (0 <= r)) (PreH31 : (r < right_size_pre)) (PreH32 : (0 <= ((x * right_size_pre ) + r ))) (PreH33 : (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre ))) (PreH34 : (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r )) (PreH35 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH36 : (StackSize mm_stack_12 top )) ,
  TT && emp 
|--
  EX (mm_finished_34: (@list Z)) ,
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= r) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= r) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (RowResult (GraphEdges (us) (vs)) left right_size_pre mm_old_9 (replace_Znth (r) (1) (mm_seen_values_20)) (replace_Znth (r) (x) (mm_parents_21)) mm_stack_22 mm_steps_23 mm_finished_34 x 0 r ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_19_3 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_25: (@list Z)) (mm_parents_26: (@list Z)) (mm_stack_27: (@list Z)) (mm_steps_28: (@list Z)) (mm_finished_29: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top)) (PreH19 : (top <= left_size_pre)) (PreH20 : ((-1) <= augment_right)) (PreH21 : (augment_right < right_size_pre)) (PreH22 : (0 < top)) (PreH23 : (top < left_size_pre)) (PreH24 : (0 <= x)) (PreH25 : (x <= left)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r < right_size_pre)) (PreH30 : (0 <= (Znth (r) (mm_base_values_8) (0)))) (PreH31 : ((Znth (r) (mm_base_values_8) (0)) < left)) (PreH32 : (PushReady (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_25 mm_parents_26 mm_stack_27 mm_steps_28 mm_finished_29 x r )) (PreH33 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH34 : (StackSize mm_stack_12 top )) ,
  (IntArray.full stack_next (top + 1 ) (app (mm_steps_28) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg stack_next (top + 1 ) left_size_pre )
  **  (IntArray.full stack_left (top + 1 ) (app (mm_stack_27) ((cons ((Znth r mm_base_values_8 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg stack_left (top + 1 ) left_size_pre )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full seen right_size_pre mm_seen_values_25 )
  **  (IntArray.full parent_right right_size_pre mm_parents_26 )
|--
  EX (mm_seen_values_30: (@list Z))  (mm_parents_31: (@list Z))  (mm_stack_32: (@list Z))  (mm_steps_33: (@list Z))  (mm_finished_34: (@list Z)) ,
  “ (0 <= (top + 1 )) ” 
  &&  “ ((top + 1 ) <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= (top + 1 )) ” 
  &&  “ ((top + 1 ) <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (RowResult (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_30 mm_parents_31 mm_stack_32 mm_steps_33 mm_finished_34 x 1 augment_right ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_30 )
  **  (IntArray.full parent_right right_size_pre mm_parents_31 )
  **  (IntArray.full stack_left (top + 1 ) mm_stack_32 )
  **  (IntArray.undef_seg stack_left (top + 1 ) left_size_pre )
  **  (IntArray.full stack_next (top + 1 ) mm_steps_33 )
  **  (IntArray.undef_seg stack_next (top + 1 ) left_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (mm_seen_values_25: (@list Z)) (mm_parents_26: (@list Z)) (mm_stack_27: (@list Z)) (mm_steps_28: (@list Z)) (mm_finished_29: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top)) (PreH19 : (top <= left_size_pre)) (PreH20 : ((-1) <= augment_right)) (PreH21 : (augment_right < right_size_pre)) (PreH22 : (0 < top)) (PreH23 : (top < left_size_pre)) (PreH24 : (0 <= x)) (PreH25 : (x <= left)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r < right_size_pre)) (PreH30 : (0 <= (Znth (r) (mm_base_values_8) (0)))) (PreH31 : ((Znth (r) (mm_base_values_8) (0)) < left)) (PreH32 : (PushReady (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_25 mm_parents_26 mm_stack_27 mm_steps_28 mm_finished_29 x r )) (PreH33 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH34 : (StackSize mm_stack_12 top )) ,
  TT && emp 
|--
  EX (mm_finished_34: (@list Z)) ,
  “ (0 <= (top + 1 )) ” 
  &&  “ ((top + 1 ) <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 <= (top + 1 )) ” 
  &&  “ ((top + 1 ) <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (RowResult (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_25 mm_parents_26 (app (mm_stack_27) ((cons ((Znth r mm_base_values_8 0)) ((@nil Z))))) (app (mm_steps_28) ((cons (0) ((@nil Z))))) mm_finished_34 x 1 (-1) ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_20_1 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (x: Z) (advanced: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_30: (@list Z)) (mm_parents_31: (@list Z)) (mm_stack_32: (@list Z)) (mm_steps_33: (@list Z)) (mm_finished_34: (@list Z)) (PreH1 : (augment_right_2 < 0)) (PreH2 : (advanced = 0)) (PreH3 : (0 <= top_2)) (PreH4 : (top_2 <= left_size_pre)) (PreH5 : ((-1) <= augment_right_2)) (PreH6 : (augment_right_2 < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left_2)) (PreH16 : (left_2 < left_size_pre)) (PreH17 : (0 <= result_2)) (PreH18 : (result_2 <= left_2)) (PreH19 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top_2)) (PreH21 : (top_2 <= left_size_pre)) (PreH22 : ((-1) <= augment_right_2)) (PreH23 : (augment_right_2 < right_size_pre)) (PreH24 : (0 <= x)) (PreH25 : (x <= left_2)) (PreH26 : (0 <= advanced)) (PreH27 : (advanced <= 1)) (PreH28 : (RowResult (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_30 mm_parents_31 mm_stack_32 mm_steps_33 mm_finished_34 x advanced augment_right_2 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_30 )
  **  (IntArray.full parent_right right_size_pre mm_parents_31 )
  **  (IntArray.full stack_left top_2 mm_stack_32 )
  **  (IntArray.undef_seg stack_left top_2 left_size_pre )
  **  (IntArray.full stack_next top_2 mm_steps_33 )
  **  (IntArray.undef_seg stack_next top_2 left_size_pre )
|--
  EX (mm_seen_values_10: (@list Z))  (mm_parents_11: (@list Z))  (mm_stack_12: (@list Z))  (mm_steps_13: (@list Z))  (mm_finished_14: (@list Z))  (top: Z)  (augment_right: Z)  (left: Z)  (result: Z) ,
  “ (0 <= (top_2 - 1 )) ” 
  &&  “ ((top_2 - 1 ) <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left_2) ” 
  &&  “ (left_2 < left_size_pre) ” 
  &&  “ (0 <= result_2) ” 
  &&  “ (result_2 <= left_2) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= (top_2 - 1 )) ” 
  &&  “ ((top_2 - 1 ) <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right_2 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (top = 0) ” 
  &&  “ (augment_right = (-1)) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  (IntArray.full parent_right right_size_pre mm_parents_11 )
  **  (IntArray.full stack_left (top_2 - 1 ) mm_stack_12 )
  **  (IntArray.undef_seg stack_left (top_2 - 1 ) left_size_pre )
  **  (IntArray.full stack_next (top_2 - 1 ) mm_steps_13 )
  **  (IntArray.undef_seg stack_next (top_2 - 1 ) left_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (x: Z) (advanced: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_30: (@list Z)) (mm_parents_31: (@list Z)) (mm_stack_32: (@list Z)) (mm_steps_33: (@list Z)) (mm_finished_34: (@list Z)) (PreH1 : (augment_right_2 < 0)) (PreH2 : (advanced = 0)) (PreH3 : (0 <= top_2)) (PreH4 : (top_2 <= left_size_pre)) (PreH5 : ((-1) <= augment_right_2)) (PreH6 : (augment_right_2 < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left_2)) (PreH16 : (left_2 < left_size_pre)) (PreH17 : (0 <= result_2)) (PreH18 : (result_2 <= left_2)) (PreH19 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top_2)) (PreH21 : (top_2 <= left_size_pre)) (PreH22 : ((-1) <= augment_right_2)) (PreH23 : (augment_right_2 < right_size_pre)) (PreH24 : (0 <= x)) (PreH25 : (x <= left_2)) (PreH26 : (0 <= advanced)) (PreH27 : (advanced <= 1)) (PreH28 : (RowResult (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_30 mm_parents_31 mm_stack_32 mm_steps_33 mm_finished_34 x advanced augment_right_2 )) ,
  (IntArray.full stack_left top_2 mm_stack_32 )
  **  (IntArray.undef_seg stack_left top_2 left_size_pre )
  **  (IntArray.full stack_next top_2 mm_steps_33 )
  **  (IntArray.undef_seg stack_next top_2 left_size_pre )
|--
  EX (mm_stack_12: (@list Z))  (mm_steps_13: (@list Z))  (mm_finished_14: (@list Z))  (left: Z)  (result: Z) ,
  “ (0 <= (top_2 - 1 )) ” 
  &&  “ ((top_2 - 1 ) <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left_2) ” 
  &&  “ (left_2 < left_size_pre) ” 
  &&  “ (0 <= result_2) ” 
  &&  “ (result_2 <= left_2) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= (top_2 - 1 )) ” 
  &&  “ ((top_2 - 1 ) <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_30 mm_parents_31 mm_stack_12 mm_steps_13 mm_finished_14 augment_right_2 ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ”
  &&  (IntArray.full stack_left (top_2 - 1 ) mm_stack_12 )
  **  (IntArray.undef_seg stack_left (top_2 - 1 ) left_size_pre )
  **  (IntArray.full stack_next (top_2 - 1 ) mm_steps_13 )
  **  (IntArray.undef_seg stack_next (top_2 - 1 ) left_size_pre )
).

Definition algoveri_max_matching_entail_wit_20_2 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (x: Z) (advanced: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_30: (@list Z)) (mm_parents_31: (@list Z)) (mm_stack_32: (@list Z)) (mm_steps_33: (@list Z)) (mm_finished_34: (@list Z)) (PreH1 : (advanced <> 0)) (PreH2 : (0 <= top_2)) (PreH3 : (top_2 <= left_size_pre)) (PreH4 : ((-1) <= augment_right_2)) (PreH5 : (augment_right_2 < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left_2)) (PreH15 : (left_2 < left_size_pre)) (PreH16 : (0 <= result_2)) (PreH17 : (result_2 <= left_2)) (PreH18 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top_2)) (PreH20 : (top_2 <= left_size_pre)) (PreH21 : ((-1) <= augment_right_2)) (PreH22 : (augment_right_2 < right_size_pre)) (PreH23 : (0 <= x)) (PreH24 : (x <= left_2)) (PreH25 : (0 <= advanced)) (PreH26 : (advanced <= 1)) (PreH27 : (RowResult (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_30 mm_parents_31 mm_stack_32 mm_steps_33 mm_finished_34 x advanced augment_right_2 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_30 )
  **  (IntArray.full parent_right right_size_pre mm_parents_31 )
  **  (IntArray.full stack_left top_2 mm_stack_32 )
  **  (IntArray.undef_seg stack_left top_2 left_size_pre )
  **  (IntArray.full stack_next top_2 mm_steps_33 )
  **  (IntArray.undef_seg stack_next top_2 left_size_pre )
|--
  EX (mm_seen_values_10: (@list Z))  (mm_parents_11: (@list Z))  (mm_stack_12: (@list Z))  (mm_steps_13: (@list Z))  (mm_finished_14: (@list Z))  (top: Z)  (augment_right: Z)  (left: Z)  (result: Z) ,
  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left_2) ” 
  &&  “ (left_2 < left_size_pre) ” 
  &&  “ (0 <= result_2) ” 
  &&  “ (result_2 <= left_2) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right_2 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (top = 0) ” 
  &&  “ (augment_right = (-1)) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  (IntArray.full parent_right right_size_pre mm_parents_11 )
  **  (IntArray.full stack_left top_2 mm_stack_12 )
  **  (IntArray.undef_seg stack_left top_2 left_size_pre )
  **  (IntArray.full stack_next top_2 mm_steps_13 )
  **  (IntArray.undef_seg stack_next top_2 left_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (x: Z) (advanced: Z) (mm_seen_values_30: (@list Z)) (mm_parents_31: (@list Z)) (mm_stack_32: (@list Z)) (mm_steps_33: (@list Z)) (mm_finished_34: (@list Z)) (PreH1 : (advanced <> 0)) (PreH2 : (0 <= top_2)) (PreH3 : (top_2 <= left_size_pre)) (PreH4 : ((-1) <= augment_right_2)) (PreH5 : (augment_right_2 < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left_2)) (PreH15 : (left_2 < left_size_pre)) (PreH16 : (0 <= result_2)) (PreH17 : (result_2 <= left_2)) (PreH18 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top_2)) (PreH20 : (top_2 <= left_size_pre)) (PreH21 : ((-1) <= augment_right_2)) (PreH22 : (augment_right_2 < right_size_pre)) (PreH23 : (0 <= x)) (PreH24 : (x <= left_2)) (PreH25 : (0 <= advanced)) (PreH26 : (advanced <= 1)) (PreH27 : (RowResult (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_30 mm_parents_31 mm_stack_32 mm_steps_33 mm_finished_34 x advanced augment_right_2 )) ,
  TT && emp 
|--
  EX (mm_finished_14: (@list Z))  (left: Z)  (result: Z) ,
  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_30 mm_parents_31 mm_stack_32 mm_steps_33 mm_finished_14 augment_right_2 ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_20_3 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (x: Z) (advanced: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_30: (@list Z)) (mm_parents_31: (@list Z)) (mm_stack_32: (@list Z)) (mm_steps_33: (@list Z)) (mm_finished_34: (@list Z)) (PreH1 : (augment_right_2 >= 0)) (PreH2 : (advanced = 0)) (PreH3 : (0 <= top_2)) (PreH4 : (top_2 <= left_size_pre)) (PreH5 : ((-1) <= augment_right_2)) (PreH6 : (augment_right_2 < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left_2)) (PreH16 : (left_2 < left_size_pre)) (PreH17 : (0 <= result_2)) (PreH18 : (result_2 <= left_2)) (PreH19 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top_2)) (PreH21 : (top_2 <= left_size_pre)) (PreH22 : ((-1) <= augment_right_2)) (PreH23 : (augment_right_2 < right_size_pre)) (PreH24 : (0 <= x)) (PreH25 : (x <= left_2)) (PreH26 : (0 <= advanced)) (PreH27 : (advanced <= 1)) (PreH28 : (RowResult (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_30 mm_parents_31 mm_stack_32 mm_steps_33 mm_finished_34 x advanced augment_right_2 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_30 )
  **  (IntArray.full parent_right right_size_pre mm_parents_31 )
  **  (IntArray.full stack_left top_2 mm_stack_32 )
  **  (IntArray.undef_seg stack_left top_2 left_size_pre )
  **  (IntArray.full stack_next top_2 mm_steps_33 )
  **  (IntArray.undef_seg stack_next top_2 left_size_pre )
|--
  EX (mm_seen_values_10: (@list Z))  (mm_parents_11: (@list Z))  (mm_stack_12: (@list Z))  (mm_steps_13: (@list Z))  (mm_finished_14: (@list Z))  (top: Z)  (augment_right: Z)  (left: Z)  (result: Z) ,
  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left_2) ” 
  &&  “ (left_2 < left_size_pre) ” 
  &&  “ (0 <= result_2) ” 
  &&  “ (result_2 <= left_2) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right_2 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (top = 0) ” 
  &&  “ (augment_right = (-1)) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  (IntArray.full parent_right right_size_pre mm_parents_11 )
  **  (IntArray.full stack_left top_2 mm_stack_12 )
  **  (IntArray.undef_seg stack_left top_2 left_size_pre )
  **  (IntArray.full stack_next top_2 mm_steps_13 )
  **  (IntArray.undef_seg stack_next top_2 left_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (x: Z) (advanced: Z) (mm_seen_values_30: (@list Z)) (mm_parents_31: (@list Z)) (mm_stack_32: (@list Z)) (mm_steps_33: (@list Z)) (mm_finished_34: (@list Z)) (PreH1 : (augment_right_2 >= 0)) (PreH2 : (advanced = 0)) (PreH3 : (0 <= top_2)) (PreH4 : (top_2 <= left_size_pre)) (PreH5 : ((-1) <= augment_right_2)) (PreH6 : (augment_right_2 < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left_2)) (PreH16 : (left_2 < left_size_pre)) (PreH17 : (0 <= result_2)) (PreH18 : (result_2 <= left_2)) (PreH19 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top_2)) (PreH21 : (top_2 <= left_size_pre)) (PreH22 : ((-1) <= augment_right_2)) (PreH23 : (augment_right_2 < right_size_pre)) (PreH24 : (0 <= x)) (PreH25 : (x <= left_2)) (PreH26 : (0 <= advanced)) (PreH27 : (advanced <= 1)) (PreH28 : (RowResult (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_30 mm_parents_31 mm_stack_32 mm_steps_33 mm_finished_34 x advanced augment_right_2 )) ,
  TT && emp 
|--
  EX (mm_finished_14: (@list Z))  (left: Z)  (result: Z) ,
  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_30 mm_parents_31 mm_stack_32 mm_steps_33 mm_finished_14 augment_right_2 ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_21_1 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (stack_next: Z) (stack_left: Z) (parent_right: Z) (seen: Z) (match_r: Z) (adj: Z) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (top <= 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top)) (PreH20 : (top <= left_size_pre)) (PreH21 : ((-1) <= augment_right)) (PreH22 : (augment_right < right_size_pre)) (PreH23 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH24 : (0 <= top_2)) (PreH25 : (top_2 <= left_size_pre)) (PreH26 : ((-1) <= augment_right_2)) (PreH27 : (augment_right_2 < right_size_pre)) (PreH28 : (0 <= left_size_pre)) (PreH29 : (left_size_pre <= 1000)) (PreH30 : (0 <= right_size_pre)) (PreH31 : (right_size_pre <= 1000)) (PreH32 : (0 <= m_pre)) (PreH33 : (m_pre <= INT_MAX)) (PreH34 : (m_pre = (Zlength (us)))) (PreH35 : (Inputs left_size_pre right_size_pre us vs )) (PreH36 : (0 <= left_2)) (PreH37 : (left_2 < left_size_pre)) (PreH38 : (0 <= result_2)) (PreH39 : (result_2 <= left_2)) (PreH40 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH41 : (top_2 = 0)) (PreH42 : (augment_right_2 = (-1))) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  (IntArray.full parent_right right_size_pre mm_parents_11 )
  **  (IntArray.full stack_left top mm_stack_12 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_13 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  EX (mm_parents_35: (@list Z)) ,
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (SearchExit (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_35 augment_right ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (top <= 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top)) (PreH20 : (top <= left_size_pre)) (PreH21 : ((-1) <= augment_right)) (PreH22 : (augment_right < right_size_pre)) (PreH23 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH24 : (0 <= top_2)) (PreH25 : (top_2 <= left_size_pre)) (PreH26 : ((-1) <= augment_right_2)) (PreH27 : (augment_right_2 < right_size_pre)) (PreH28 : (0 <= left_size_pre)) (PreH29 : (left_size_pre <= 1000)) (PreH30 : (0 <= right_size_pre)) (PreH31 : (right_size_pre <= 1000)) (PreH32 : (0 <= m_pre)) (PreH33 : (m_pre <= INT_MAX)) (PreH34 : (m_pre = (Zlength (us)))) (PreH35 : (Inputs left_size_pre right_size_pre us vs )) (PreH36 : (0 <= left_2)) (PreH37 : (left_2 < left_size_pre)) (PreH38 : (0 <= result_2)) (PreH39 : (result_2 <= left_2)) (PreH40 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH41 : (top_2 = 0)) (PreH42 : (augment_right_2 = (-1))) ,
  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  (IntArray.full stack_left top mm_stack_12 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_13 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ (SearchExit (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_11 augment_right ) ”
  &&  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
).

Definition algoveri_max_matching_entail_wit_21_1_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (top <= 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top)) (PreH20 : (top <= left_size_pre)) (PreH21 : ((-1) <= augment_right)) (PreH22 : (augment_right < right_size_pre)) (PreH23 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH24 : (0 <= top_2)) (PreH25 : (top_2 <= left_size_pre)) (PreH26 : ((-1) <= augment_right_2)) (PreH27 : (augment_right_2 < right_size_pre)) (PreH28 : (0 <= left_size_pre)) (PreH29 : (left_size_pre <= 1000)) (PreH30 : (0 <= right_size_pre)) (PreH31 : (right_size_pre <= 1000)) (PreH32 : (0 <= m_pre)) (PreH33 : (m_pre <= INT_MAX)) (PreH34 : (m_pre = (Zlength (us)))) (PreH35 : (Inputs left_size_pre right_size_pre us vs )) (PreH36 : (0 <= left_2)) (PreH37 : (left_2 < left_size_pre)) (PreH38 : (0 <= result_2)) (PreH39 : (result_2 <= left_2)) (PreH40 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH41 : (top_2 = 0)) (PreH42 : (augment_right_2 = (-1))) ,
  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  (IntArray.full stack_left top mm_stack_12 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_13 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ (SearchExit (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_11 augment_right ) ”
.

Definition algoveri_max_matching_entail_wit_21_1_split_goal_spatial := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (top <= 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top)) (PreH20 : (top <= left_size_pre)) (PreH21 : ((-1) <= augment_right)) (PreH22 : (augment_right < right_size_pre)) (PreH23 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH24 : (0 <= top_2)) (PreH25 : (top_2 <= left_size_pre)) (PreH26 : ((-1) <= augment_right_2)) (PreH27 : (augment_right_2 < right_size_pre)) (PreH28 : (0 <= left_size_pre)) (PreH29 : (left_size_pre <= 1000)) (PreH30 : (0 <= right_size_pre)) (PreH31 : (right_size_pre <= 1000)) (PreH32 : (0 <= m_pre)) (PreH33 : (m_pre <= INT_MAX)) (PreH34 : (m_pre = (Zlength (us)))) (PreH35 : (Inputs left_size_pre right_size_pre us vs )) (PreH36 : (0 <= left_2)) (PreH37 : (left_2 < left_size_pre)) (PreH38 : (0 <= result_2)) (PreH39 : (result_2 <= left_2)) (PreH40 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH41 : (top_2 = 0)) (PreH42 : (augment_right_2 = (-1))) ,
  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  (IntArray.full stack_left top mm_stack_12 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_13 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
.

Definition algoveri_max_matching_entail_wit_21_2 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (stack_next: Z) (stack_left: Z) (parent_right: Z) (seen: Z) (match_r: Z) (adj: Z) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (augment_right >= 0)) (PreH2 : (top > 0)) (PreH3 : (0 <= top)) (PreH4 : (top <= left_size_pre)) (PreH5 : ((-1) <= augment_right)) (PreH6 : (augment_right < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left)) (PreH16 : (left < left_size_pre)) (PreH17 : (0 <= result)) (PreH18 : (result <= left)) (PreH19 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top)) (PreH21 : (top <= left_size_pre)) (PreH22 : ((-1) <= augment_right)) (PreH23 : (augment_right < right_size_pre)) (PreH24 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH25 : (0 <= top_2)) (PreH26 : (top_2 <= left_size_pre)) (PreH27 : ((-1) <= augment_right_2)) (PreH28 : (augment_right_2 < right_size_pre)) (PreH29 : (0 <= left_size_pre)) (PreH30 : (left_size_pre <= 1000)) (PreH31 : (0 <= right_size_pre)) (PreH32 : (right_size_pre <= 1000)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs left_size_pre right_size_pre us vs )) (PreH37 : (0 <= left_2)) (PreH38 : (left_2 < left_size_pre)) (PreH39 : (0 <= result_2)) (PreH40 : (result_2 <= left_2)) (PreH41 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH42 : (top_2 = 0)) (PreH43 : (augment_right_2 = (-1))) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  (IntArray.full parent_right right_size_pre mm_parents_11 )
  **  (IntArray.full stack_left top mm_stack_12 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_13 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  EX (mm_parents_35: (@list Z)) ,
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (SearchExit (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_35 augment_right ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (augment_right >= 0)) (PreH2 : (top > 0)) (PreH3 : (0 <= top)) (PreH4 : (top <= left_size_pre)) (PreH5 : ((-1) <= augment_right)) (PreH6 : (augment_right < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left)) (PreH16 : (left < left_size_pre)) (PreH17 : (0 <= result)) (PreH18 : (result <= left)) (PreH19 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top)) (PreH21 : (top <= left_size_pre)) (PreH22 : ((-1) <= augment_right)) (PreH23 : (augment_right < right_size_pre)) (PreH24 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH25 : (0 <= top_2)) (PreH26 : (top_2 <= left_size_pre)) (PreH27 : ((-1) <= augment_right_2)) (PreH28 : (augment_right_2 < right_size_pre)) (PreH29 : (0 <= left_size_pre)) (PreH30 : (left_size_pre <= 1000)) (PreH31 : (0 <= right_size_pre)) (PreH32 : (right_size_pre <= 1000)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs left_size_pre right_size_pre us vs )) (PreH37 : (0 <= left_2)) (PreH38 : (left_2 < left_size_pre)) (PreH39 : (0 <= result_2)) (PreH40 : (result_2 <= left_2)) (PreH41 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH42 : (top_2 = 0)) (PreH43 : (augment_right_2 = (-1))) ,
  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  (IntArray.full stack_left top mm_stack_12 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_13 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ (SearchExit (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_11 augment_right ) ”
  &&  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
).

Definition algoveri_max_matching_entail_wit_21_2_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (augment_right >= 0)) (PreH2 : (top > 0)) (PreH3 : (0 <= top)) (PreH4 : (top <= left_size_pre)) (PreH5 : ((-1) <= augment_right)) (PreH6 : (augment_right < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left)) (PreH16 : (left < left_size_pre)) (PreH17 : (0 <= result)) (PreH18 : (result <= left)) (PreH19 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top)) (PreH21 : (top <= left_size_pre)) (PreH22 : ((-1) <= augment_right)) (PreH23 : (augment_right < right_size_pre)) (PreH24 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH25 : (0 <= top_2)) (PreH26 : (top_2 <= left_size_pre)) (PreH27 : ((-1) <= augment_right_2)) (PreH28 : (augment_right_2 < right_size_pre)) (PreH29 : (0 <= left_size_pre)) (PreH30 : (left_size_pre <= 1000)) (PreH31 : (0 <= right_size_pre)) (PreH32 : (right_size_pre <= 1000)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs left_size_pre right_size_pre us vs )) (PreH37 : (0 <= left_2)) (PreH38 : (left_2 < left_size_pre)) (PreH39 : (0 <= result_2)) (PreH40 : (result_2 <= left_2)) (PreH41 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH42 : (top_2 = 0)) (PreH43 : (augment_right_2 = (-1))) ,
  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  (IntArray.full stack_left top mm_stack_12 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_13 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ (SearchExit (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_11 augment_right ) ”
.

Definition algoveri_max_matching_entail_wit_21_2_split_goal_spatial := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (augment_right >= 0)) (PreH2 : (top > 0)) (PreH3 : (0 <= top)) (PreH4 : (top <= left_size_pre)) (PreH5 : ((-1) <= augment_right)) (PreH6 : (augment_right < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left)) (PreH16 : (left < left_size_pre)) (PreH17 : (0 <= result)) (PreH18 : (result <= left)) (PreH19 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top)) (PreH21 : (top <= left_size_pre)) (PreH22 : ((-1) <= augment_right)) (PreH23 : (augment_right < right_size_pre)) (PreH24 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH25 : (0 <= top_2)) (PreH26 : (top_2 <= left_size_pre)) (PreH27 : ((-1) <= augment_right_2)) (PreH28 : (augment_right_2 < right_size_pre)) (PreH29 : (0 <= left_size_pre)) (PreH30 : (left_size_pre <= 1000)) (PreH31 : (0 <= right_size_pre)) (PreH32 : (right_size_pre <= 1000)) (PreH33 : (0 <= m_pre)) (PreH34 : (m_pre <= INT_MAX)) (PreH35 : (m_pre = (Zlength (us)))) (PreH36 : (Inputs left_size_pre right_size_pre us vs )) (PreH37 : (0 <= left_2)) (PreH38 : (left_2 < left_size_pre)) (PreH39 : (0 <= result_2)) (PreH40 : (result_2 <= left_2)) (PreH41 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH42 : (top_2 = 0)) (PreH43 : (augment_right_2 = (-1))) ,
  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  (IntArray.full stack_left top mm_stack_12 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_13 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
.

Definition algoveri_max_matching_entail_wit_22 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (stack_left: Z) (stack_next: Z) (parent_right: Z) (mm_parents_35: (@list Z)) (PreH1 : (augment_right >= 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : ((-1) <= augment_right)) (PreH20 : (augment_right < right_size_pre)) (PreH21 : (SearchExit (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_35 augment_right )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  EX (mm_path_36: EdgeList) ,
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (SuccessPath (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_35 augment_right mm_path_36 ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top: Z) (augment_right: Z) (left: Z) (result: Z) (mm_parents_35: (@list Z)) (PreH1 : (augment_right >= 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : ((-1) <= augment_right)) (PreH20 : (augment_right < right_size_pre)) (PreH21 : (SearchExit (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_35 augment_right )) ,
  TT && emp 
|--
  EX (mm_path_36: EdgeList) ,
  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (SuccessPath (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_35 augment_right mm_path_36 ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_23 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (stack_left: Z) (stack_next: Z) (parent_right: Z) (mm_path_36: EdgeList) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= augment_right)) (PreH19 : (augment_right < right_size_pre)) (PreH20 : (SuccessPath (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_35 augment_right mm_path_36 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  EX (mm_pending_37: EdgeList)  (mm_done_38: EdgeList)  (mm_values_39: (@list Z)) ,
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 augment_right ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (SuccessPath (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_35 augment_right mm_path_36 ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_values_39 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (mm_path_36: EdgeList) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= augment_right)) (PreH19 : (augment_right < right_size_pre)) (PreH20 : (SuccessPath (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_35 augment_right mm_path_36 )) ,
  TT && emp 
|--
  EX (mm_pending_37: EdgeList)  (mm_done_38: EdgeList) ,
  “ (augment_right < right_size_pre) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_base_values_8 augment_right ) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (augment_right < right_size_pre) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_24 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (mm_path_36: EdgeList) (parent_right: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (match_r: Z) (adj: Z) (r: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (PreH1 : (r >= 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : ((-1) <= r)) (PreH20 : (r < right_size_pre)) (PreH21 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH22 : (0 <= top_2)) (PreH23 : (top_2 <= left_size_pre)) (PreH24 : ((-1) <= augment_right_2)) (PreH25 : (augment_right_2 < right_size_pre)) (PreH26 : (0 <= left_size_pre)) (PreH27 : (left_size_pre <= 1000)) (PreH28 : (0 <= right_size_pre)) (PreH29 : (right_size_pre <= 1000)) (PreH30 : (0 <= m_pre)) (PreH31 : (m_pre <= INT_MAX)) (PreH32 : (m_pre = (Zlength (us)))) (PreH33 : (Inputs left_size_pre right_size_pre us vs )) (PreH34 : (0 <= left_2)) (PreH35 : (left_2 < left_size_pre)) (PreH36 : (0 <= result_2)) (PreH37 : (result_2 <= left_2)) (PreH38 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH39 : (0 <= augment_right_2)) (PreH40 : (augment_right_2 < right_size_pre)) (PreH41 : (SuccessPath (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_parents_35 augment_right_2 mm_path_36 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_values_39 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r ) ” 
  &&  “ (0 <= (Znth (r) (mm_parents_35) ((-1)))) ” 
  &&  “ ((Znth (r) (mm_parents_35) ((-1))) <= left) ” 
  &&  “ ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37))) ” 
  &&  “ (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_values_39 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (mm_path_36: EdgeList) (r: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (PreH1 : (r >= 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : ((-1) <= r)) (PreH20 : (r < right_size_pre)) (PreH21 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH22 : (0 <= top_2)) (PreH23 : (top_2 <= left_size_pre)) (PreH24 : ((-1) <= augment_right_2)) (PreH25 : (augment_right_2 < right_size_pre)) (PreH26 : (0 <= left_size_pre)) (PreH27 : (left_size_pre <= 1000)) (PreH28 : (0 <= right_size_pre)) (PreH29 : (right_size_pre <= 1000)) (PreH30 : (0 <= m_pre)) (PreH31 : (m_pre <= INT_MAX)) (PreH32 : (m_pre = (Zlength (us)))) (PreH33 : (Inputs left_size_pre right_size_pre us vs )) (PreH34 : (0 <= left_2)) (PreH35 : (left_2 < left_size_pre)) (PreH36 : (0 <= result_2)) (PreH37 : (result_2 <= left_2)) (PreH38 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH39 : (0 <= augment_right_2)) (PreH40 : (augment_right_2 < right_size_pre)) (PreH41 : (SuccessPath (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_parents_35 augment_right_2 mm_path_36 )) ,
  TT && emp 
|--
  “ (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) ) ” 
  &&  “ ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37))) ” 
  &&  “ ((Znth (r) (mm_parents_35) ((-1))) <= left) ” 
  &&  “ (0 <= (Znth (r) (mm_parents_35) ((-1)))) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_24_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (mm_path_36: EdgeList) (r: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (PreH1 : (r >= 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : ((-1) <= r)) (PreH20 : (r < right_size_pre)) (PreH21 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH22 : (0 <= top_2)) (PreH23 : (top_2 <= left_size_pre)) (PreH24 : ((-1) <= augment_right_2)) (PreH25 : (augment_right_2 < right_size_pre)) (PreH26 : (0 <= left_size_pre)) (PreH27 : (left_size_pre <= 1000)) (PreH28 : (0 <= right_size_pre)) (PreH29 : (right_size_pre <= 1000)) (PreH30 : (0 <= m_pre)) (PreH31 : (m_pre <= INT_MAX)) (PreH32 : (m_pre = (Zlength (us)))) (PreH33 : (Inputs left_size_pre right_size_pre us vs )) (PreH34 : (0 <= left_2)) (PreH35 : (left_2 < left_size_pre)) (PreH36 : (0 <= result_2)) (PreH37 : (result_2 <= left_2)) (PreH38 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH39 : (0 <= augment_right_2)) (PreH40 : (augment_right_2 < right_size_pre)) (PreH41 : (SuccessPath (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_parents_35 augment_right_2 mm_path_36 )) ,
  (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )
.

Definition algoveri_max_matching_entail_wit_24_split_goal_2 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (mm_path_36: EdgeList) (r: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (PreH1 : (r >= 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : ((-1) <= r)) (PreH20 : (r < right_size_pre)) (PreH21 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH22 : (0 <= top_2)) (PreH23 : (top_2 <= left_size_pre)) (PreH24 : ((-1) <= augment_right_2)) (PreH25 : (augment_right_2 < right_size_pre)) (PreH26 : (0 <= left_size_pre)) (PreH27 : (left_size_pre <= 1000)) (PreH28 : (0 <= right_size_pre)) (PreH29 : (right_size_pre <= 1000)) (PreH30 : (0 <= m_pre)) (PreH31 : (m_pre <= INT_MAX)) (PreH32 : (m_pre = (Zlength (us)))) (PreH33 : (Inputs left_size_pre right_size_pre us vs )) (PreH34 : (0 <= left_2)) (PreH35 : (left_2 < left_size_pre)) (PreH36 : (0 <= result_2)) (PreH37 : (result_2 <= left_2)) (PreH38 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH39 : (0 <= augment_right_2)) (PreH40 : (augment_right_2 < right_size_pre)) (PreH41 : (SuccessPath (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_parents_35 augment_right_2 mm_path_36 )) ,
  ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))
.

Definition algoveri_max_matching_entail_wit_24_split_goal_3 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (mm_path_36: EdgeList) (r: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (PreH1 : (r >= 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : ((-1) <= r)) (PreH20 : (r < right_size_pre)) (PreH21 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH22 : (0 <= top_2)) (PreH23 : (top_2 <= left_size_pre)) (PreH24 : ((-1) <= augment_right_2)) (PreH25 : (augment_right_2 < right_size_pre)) (PreH26 : (0 <= left_size_pre)) (PreH27 : (left_size_pre <= 1000)) (PreH28 : (0 <= right_size_pre)) (PreH29 : (right_size_pre <= 1000)) (PreH30 : (0 <= m_pre)) (PreH31 : (m_pre <= INT_MAX)) (PreH32 : (m_pre = (Zlength (us)))) (PreH33 : (Inputs left_size_pre right_size_pre us vs )) (PreH34 : (0 <= left_2)) (PreH35 : (left_2 < left_size_pre)) (PreH36 : (0 <= result_2)) (PreH37 : (result_2 <= left_2)) (PreH38 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH39 : (0 <= augment_right_2)) (PreH40 : (augment_right_2 < right_size_pre)) (PreH41 : (SuccessPath (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_parents_35 augment_right_2 mm_path_36 )) ,
  ((Znth (r) (mm_parents_35) ((-1))) <= left)
.

Definition algoveri_max_matching_entail_wit_24_split_goal_4 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (mm_path_36: EdgeList) (r: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (PreH1 : (r >= 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : ((-1) <= r)) (PreH20 : (r < right_size_pre)) (PreH21 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH22 : (0 <= top_2)) (PreH23 : (top_2 <= left_size_pre)) (PreH24 : ((-1) <= augment_right_2)) (PreH25 : (augment_right_2 < right_size_pre)) (PreH26 : (0 <= left_size_pre)) (PreH27 : (left_size_pre <= 1000)) (PreH28 : (0 <= right_size_pre)) (PreH29 : (right_size_pre <= 1000)) (PreH30 : (0 <= m_pre)) (PreH31 : (m_pre <= INT_MAX)) (PreH32 : (m_pre = (Zlength (us)))) (PreH33 : (Inputs left_size_pre right_size_pre us vs )) (PreH34 : (0 <= left_2)) (PreH35 : (left_2 < left_size_pre)) (PreH36 : (0 <= result_2)) (PreH37 : (result_2 <= left_2)) (PreH38 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH39 : (0 <= augment_right_2)) (PreH40 : (augment_right_2 < right_size_pre)) (PreH41 : (SuccessPath (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_parents_35 augment_right_2 mm_path_36 )) ,
  (0 <= (Znth (r) (mm_parents_35) ((-1))))
.

Definition algoveri_max_matching_entail_wit_25 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (stack_left: Z) (stack_next: Z) (parent_right: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= r)) (PreH19 : (r < right_size_pre)) (PreH20 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH21 : (0 <= (Znth (r) (mm_parents_35) ((-1))))) (PreH22 : ((Znth (r) (mm_parents_35) ((-1))) <= left)) (PreH23 : ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH24 : (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  (IntArray.full parent_right right_size_pre mm_parents_35 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_values_39 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
|--
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (0 <= (Znth r mm_parents_35 0)) ” 
  &&  “ ((Znth r mm_parents_35 0) <= left) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < right_size_pre) ” 
  &&  “ (ScanState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r (Znth r mm_parents_35 0) 0 (-1) ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r ) ” 
  &&  “ (0 <= (Znth (r) (mm_parents_35) ((-1)))) ” 
  &&  “ ((Znth (r) (mm_parents_35) ((-1))) <= left) ” 
  &&  “ ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37))) ” 
  &&  “ (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_values_39 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= r)) (PreH19 : (r < right_size_pre)) (PreH20 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH21 : (0 <= (Znth (r) (mm_parents_35) ((-1))))) (PreH22 : ((Znth (r) (mm_parents_35) ((-1))) <= left)) (PreH23 : ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH24 : (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  TT && emp 
|--
  “ (ScanState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r (Znth r mm_parents_35 0) 0 (-1) ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_25_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= r)) (PreH19 : (r < right_size_pre)) (PreH20 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH21 : (0 <= (Znth (r) (mm_parents_35) ((-1))))) (PreH22 : ((Znth (r) (mm_parents_35) ((-1))) <= left)) (PreH23 : ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH24 : (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  (ScanState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r (Znth r mm_parents_35 0) 0 (-1) )
.

Definition algoveri_max_matching_entail_wit_26_1 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (parent_right: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (match_r: Z) (adj: Z) (next_r: Z) (old_r: Z) (x: Z) (r_2: Z) (result_2: Z) (left_2: Z) (augment_right_2: Z) (top_2: Z) (PreH1 : ((Znth old_r mm_values_39 0) = x)) (PreH2 : (old_r < right_size_pre)) (PreH3 : (0 <= top_2)) (PreH4 : (top_2 <= left_size_pre)) (PreH5 : ((-1) <= augment_right_2)) (PreH6 : (augment_right_2 < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left_2)) (PreH16 : (left_2 < left_size_pre)) (PreH17 : (0 <= result_2)) (PreH18 : (result_2 <= left_2)) (PreH19 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= r_2)) (PreH21 : (r_2 < right_size_pre)) (PreH22 : (0 <= x)) (PreH23 : (x <= left_2)) (PreH24 : (0 <= old_r)) (PreH25 : (old_r <= right_size_pre)) (PreH26 : ((-1) <= next_r)) (PreH27 : (next_r < right_size_pre)) (PreH28 : (ScanState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 x old_r next_r )) (PreH29 : (0 <= top)) (PreH30 : (top <= left_size_pre)) (PreH31 : ((-1) <= augment_right)) (PreH32 : (augment_right < right_size_pre)) (PreH33 : (0 <= left_size_pre)) (PreH34 : (left_size_pre <= 1000)) (PreH35 : (0 <= right_size_pre)) (PreH36 : (right_size_pre <= 1000)) (PreH37 : (0 <= m_pre)) (PreH38 : (m_pre <= INT_MAX)) (PreH39 : (m_pre = (Zlength (us)))) (PreH40 : (Inputs left_size_pre right_size_pre us vs )) (PreH41 : (0 <= left)) (PreH42 : (left < left_size_pre)) (PreH43 : (0 <= result)) (PreH44 : (result <= left)) (PreH45 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH46 : (0 <= r)) (PreH47 : (r < right_size_pre)) (PreH48 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH49 : (0 <= (Znth (r) (mm_parents_35) ((-1))))) (PreH50 : ((Znth (r) (mm_parents_35) ((-1))) <= left)) (PreH51 : ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH52 : (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  (IntArray.full match_r right_size_pre mm_values_39 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left_2) ” 
  &&  “ (left_2 < left_size_pre) ” 
  &&  “ (0 <= result_2) ” 
  &&  “ (result_2 <= left_2) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= r_2) ” 
  &&  “ (r_2 < right_size_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left_2) ” 
  &&  “ (0 <= (old_r + 1 )) ” 
  &&  “ ((old_r + 1 ) <= right_size_pre) ” 
  &&  “ ((-1) <= old_r) ” 
  &&  “ (old_r < right_size_pre) ” 
  &&  “ (ScanState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 x (old_r + 1 ) old_r ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r ) ” 
  &&  “ (0 <= (Znth (r) (mm_parents_35) ((-1)))) ” 
  &&  “ ((Znth (r) (mm_parents_35) ((-1))) <= left) ” 
  &&  “ ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37))) ” 
  &&  “ (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_values_39 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (next_r: Z) (old_r: Z) (x: Z) (r_2: Z) (result_2: Z) (left_2: Z) (augment_right_2: Z) (top_2: Z) (PreH1 : ((Znth old_r mm_values_39 0) = x)) (PreH2 : (old_r < right_size_pre)) (PreH3 : (0 <= top_2)) (PreH4 : (top_2 <= left_size_pre)) (PreH5 : ((-1) <= augment_right_2)) (PreH6 : (augment_right_2 < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left_2)) (PreH16 : (left_2 < left_size_pre)) (PreH17 : (0 <= result_2)) (PreH18 : (result_2 <= left_2)) (PreH19 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= r_2)) (PreH21 : (r_2 < right_size_pre)) (PreH22 : (0 <= x)) (PreH23 : (x <= left_2)) (PreH24 : (0 <= old_r)) (PreH25 : (old_r <= right_size_pre)) (PreH26 : ((-1) <= next_r)) (PreH27 : (next_r < right_size_pre)) (PreH28 : (ScanState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 x old_r next_r )) (PreH29 : (0 <= top)) (PreH30 : (top <= left_size_pre)) (PreH31 : ((-1) <= augment_right)) (PreH32 : (augment_right < right_size_pre)) (PreH33 : (0 <= left_size_pre)) (PreH34 : (left_size_pre <= 1000)) (PreH35 : (0 <= right_size_pre)) (PreH36 : (right_size_pre <= 1000)) (PreH37 : (0 <= m_pre)) (PreH38 : (m_pre <= INT_MAX)) (PreH39 : (m_pre = (Zlength (us)))) (PreH40 : (Inputs left_size_pre right_size_pre us vs )) (PreH41 : (0 <= left)) (PreH42 : (left < left_size_pre)) (PreH43 : (0 <= result)) (PreH44 : (result <= left)) (PreH45 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH46 : (0 <= r)) (PreH47 : (r < right_size_pre)) (PreH48 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH49 : (0 <= (Znth (r) (mm_parents_35) ((-1))))) (PreH50 : ((Znth (r) (mm_parents_35) ((-1))) <= left)) (PreH51 : ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH52 : (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  TT && emp 
|--
  “ (ScanState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 x (old_r + 1 ) old_r ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_26_1_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (next_r: Z) (old_r: Z) (x: Z) (r_2: Z) (result_2: Z) (left_2: Z) (augment_right_2: Z) (top_2: Z) (PreH1 : ((Znth old_r mm_values_39 0) = x)) (PreH2 : (old_r < right_size_pre)) (PreH3 : (0 <= top_2)) (PreH4 : (top_2 <= left_size_pre)) (PreH5 : ((-1) <= augment_right_2)) (PreH6 : (augment_right_2 < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left_2)) (PreH16 : (left_2 < left_size_pre)) (PreH17 : (0 <= result_2)) (PreH18 : (result_2 <= left_2)) (PreH19 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= r_2)) (PreH21 : (r_2 < right_size_pre)) (PreH22 : (0 <= x)) (PreH23 : (x <= left_2)) (PreH24 : (0 <= old_r)) (PreH25 : (old_r <= right_size_pre)) (PreH26 : ((-1) <= next_r)) (PreH27 : (next_r < right_size_pre)) (PreH28 : (ScanState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 x old_r next_r )) (PreH29 : (0 <= top)) (PreH30 : (top <= left_size_pre)) (PreH31 : ((-1) <= augment_right)) (PreH32 : (augment_right < right_size_pre)) (PreH33 : (0 <= left_size_pre)) (PreH34 : (left_size_pre <= 1000)) (PreH35 : (0 <= right_size_pre)) (PreH36 : (right_size_pre <= 1000)) (PreH37 : (0 <= m_pre)) (PreH38 : (m_pre <= INT_MAX)) (PreH39 : (m_pre = (Zlength (us)))) (PreH40 : (Inputs left_size_pre right_size_pre us vs )) (PreH41 : (0 <= left)) (PreH42 : (left < left_size_pre)) (PreH43 : (0 <= result)) (PreH44 : (result <= left)) (PreH45 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH46 : (0 <= r)) (PreH47 : (r < right_size_pre)) (PreH48 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH49 : (0 <= (Znth (r) (mm_parents_35) ((-1))))) (PreH50 : ((Znth (r) (mm_parents_35) ((-1))) <= left)) (PreH51 : ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH52 : (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  (ScanState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 x (old_r + 1 ) old_r )
.

Definition algoveri_max_matching_entail_wit_26_2 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (parent_right: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (match_r: Z) (adj: Z) (next_r: Z) (old_r: Z) (x: Z) (r_2: Z) (result_2: Z) (left_2: Z) (augment_right_2: Z) (top_2: Z) (PreH1 : ((Znth old_r mm_values_39 0) <> x)) (PreH2 : (old_r < right_size_pre)) (PreH3 : (0 <= top_2)) (PreH4 : (top_2 <= left_size_pre)) (PreH5 : ((-1) <= augment_right_2)) (PreH6 : (augment_right_2 < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left_2)) (PreH16 : (left_2 < left_size_pre)) (PreH17 : (0 <= result_2)) (PreH18 : (result_2 <= left_2)) (PreH19 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= r_2)) (PreH21 : (r_2 < right_size_pre)) (PreH22 : (0 <= x)) (PreH23 : (x <= left_2)) (PreH24 : (0 <= old_r)) (PreH25 : (old_r <= right_size_pre)) (PreH26 : ((-1) <= next_r)) (PreH27 : (next_r < right_size_pre)) (PreH28 : (ScanState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 x old_r next_r )) (PreH29 : (0 <= top)) (PreH30 : (top <= left_size_pre)) (PreH31 : ((-1) <= augment_right)) (PreH32 : (augment_right < right_size_pre)) (PreH33 : (0 <= left_size_pre)) (PreH34 : (left_size_pre <= 1000)) (PreH35 : (0 <= right_size_pre)) (PreH36 : (right_size_pre <= 1000)) (PreH37 : (0 <= m_pre)) (PreH38 : (m_pre <= INT_MAX)) (PreH39 : (m_pre = (Zlength (us)))) (PreH40 : (Inputs left_size_pre right_size_pre us vs )) (PreH41 : (0 <= left)) (PreH42 : (left < left_size_pre)) (PreH43 : (0 <= result)) (PreH44 : (result <= left)) (PreH45 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH46 : (0 <= r)) (PreH47 : (r < right_size_pre)) (PreH48 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH49 : (0 <= (Znth (r) (mm_parents_35) ((-1))))) (PreH50 : ((Znth (r) (mm_parents_35) ((-1))) <= left)) (PreH51 : ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH52 : (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  (IntArray.full match_r right_size_pre mm_values_39 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left_2) ” 
  &&  “ (left_2 < left_size_pre) ” 
  &&  “ (0 <= result_2) ” 
  &&  “ (result_2 <= left_2) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= r_2) ” 
  &&  “ (r_2 < right_size_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left_2) ” 
  &&  “ (0 <= (old_r + 1 )) ” 
  &&  “ ((old_r + 1 ) <= right_size_pre) ” 
  &&  “ ((-1) <= next_r) ” 
  &&  “ (next_r < right_size_pre) ” 
  &&  “ (ScanState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 x (old_r + 1 ) next_r ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r ) ” 
  &&  “ (0 <= (Znth (r) (mm_parents_35) ((-1)))) ” 
  &&  “ ((Znth (r) (mm_parents_35) ((-1))) <= left) ” 
  &&  “ ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37))) ” 
  &&  “ (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_values_39 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (next_r: Z) (old_r: Z) (x: Z) (r_2: Z) (result_2: Z) (left_2: Z) (augment_right_2: Z) (top_2: Z) (PreH1 : ((Znth old_r mm_values_39 0) <> x)) (PreH2 : (old_r < right_size_pre)) (PreH3 : (0 <= top_2)) (PreH4 : (top_2 <= left_size_pre)) (PreH5 : ((-1) <= augment_right_2)) (PreH6 : (augment_right_2 < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left_2)) (PreH16 : (left_2 < left_size_pre)) (PreH17 : (0 <= result_2)) (PreH18 : (result_2 <= left_2)) (PreH19 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= r_2)) (PreH21 : (r_2 < right_size_pre)) (PreH22 : (0 <= x)) (PreH23 : (x <= left_2)) (PreH24 : (0 <= old_r)) (PreH25 : (old_r <= right_size_pre)) (PreH26 : ((-1) <= next_r)) (PreH27 : (next_r < right_size_pre)) (PreH28 : (ScanState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 x old_r next_r )) (PreH29 : (0 <= top)) (PreH30 : (top <= left_size_pre)) (PreH31 : ((-1) <= augment_right)) (PreH32 : (augment_right < right_size_pre)) (PreH33 : (0 <= left_size_pre)) (PreH34 : (left_size_pre <= 1000)) (PreH35 : (0 <= right_size_pre)) (PreH36 : (right_size_pre <= 1000)) (PreH37 : (0 <= m_pre)) (PreH38 : (m_pre <= INT_MAX)) (PreH39 : (m_pre = (Zlength (us)))) (PreH40 : (Inputs left_size_pre right_size_pre us vs )) (PreH41 : (0 <= left)) (PreH42 : (left < left_size_pre)) (PreH43 : (0 <= result)) (PreH44 : (result <= left)) (PreH45 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH46 : (0 <= r)) (PreH47 : (r < right_size_pre)) (PreH48 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH49 : (0 <= (Znth (r) (mm_parents_35) ((-1))))) (PreH50 : ((Znth (r) (mm_parents_35) ((-1))) <= left)) (PreH51 : ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH52 : (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  TT && emp 
|--
  “ (ScanState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 x (old_r + 1 ) next_r ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_26_2_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (next_r: Z) (old_r: Z) (x: Z) (r_2: Z) (result_2: Z) (left_2: Z) (augment_right_2: Z) (top_2: Z) (PreH1 : ((Znth old_r mm_values_39 0) <> x)) (PreH2 : (old_r < right_size_pre)) (PreH3 : (0 <= top_2)) (PreH4 : (top_2 <= left_size_pre)) (PreH5 : ((-1) <= augment_right_2)) (PreH6 : (augment_right_2 < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left_2)) (PreH16 : (left_2 < left_size_pre)) (PreH17 : (0 <= result_2)) (PreH18 : (result_2 <= left_2)) (PreH19 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= r_2)) (PreH21 : (r_2 < right_size_pre)) (PreH22 : (0 <= x)) (PreH23 : (x <= left_2)) (PreH24 : (0 <= old_r)) (PreH25 : (old_r <= right_size_pre)) (PreH26 : ((-1) <= next_r)) (PreH27 : (next_r < right_size_pre)) (PreH28 : (ScanState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 x old_r next_r )) (PreH29 : (0 <= top)) (PreH30 : (top <= left_size_pre)) (PreH31 : ((-1) <= augment_right)) (PreH32 : (augment_right < right_size_pre)) (PreH33 : (0 <= left_size_pre)) (PreH34 : (left_size_pre <= 1000)) (PreH35 : (0 <= right_size_pre)) (PreH36 : (right_size_pre <= 1000)) (PreH37 : (0 <= m_pre)) (PreH38 : (m_pre <= INT_MAX)) (PreH39 : (m_pre = (Zlength (us)))) (PreH40 : (Inputs left_size_pre right_size_pre us vs )) (PreH41 : (0 <= left)) (PreH42 : (left < left_size_pre)) (PreH43 : (0 <= result)) (PreH44 : (result <= left)) (PreH45 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH46 : (0 <= r)) (PreH47 : (r < right_size_pre)) (PreH48 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH49 : (0 <= (Znth (r) (mm_parents_35) ((-1))))) (PreH50 : ((Znth (r) (mm_parents_35) ((-1))) <= left)) (PreH51 : ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH52 : (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  (ScanState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 x (old_r + 1 ) next_r )
.

Definition algoveri_max_matching_entail_wit_27 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (r_2: Z) (parent_right: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (match_r: Z) (adj: Z) (next_r: Z) (old_r: Z) (x: Z) (r: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (old_r >= right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= r)) (PreH20 : (r < right_size_pre)) (PreH21 : (0 <= x)) (PreH22 : (x <= left)) (PreH23 : (0 <= old_r)) (PreH24 : (old_r <= right_size_pre)) (PreH25 : ((-1) <= next_r)) (PreH26 : (next_r < right_size_pre)) (PreH27 : (ScanState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r x old_r next_r )) (PreH28 : (0 <= top_2)) (PreH29 : (top_2 <= left_size_pre)) (PreH30 : ((-1) <= augment_right_2)) (PreH31 : (augment_right_2 < right_size_pre)) (PreH32 : (0 <= left_size_pre)) (PreH33 : (left_size_pre <= 1000)) (PreH34 : (0 <= right_size_pre)) (PreH35 : (right_size_pre <= 1000)) (PreH36 : (0 <= m_pre)) (PreH37 : (m_pre <= INT_MAX)) (PreH38 : (m_pre = (Zlength (us)))) (PreH39 : (Inputs left_size_pre right_size_pre us vs )) (PreH40 : (0 <= left_2)) (PreH41 : (left_2 < left_size_pre)) (PreH42 : (0 <= result_2)) (PreH43 : (result_2 <= left_2)) (PreH44 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH45 : (0 <= r_2)) (PreH46 : (r_2 < right_size_pre)) (PreH47 : (AugmentState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 )) (PreH48 : (0 <= (Znth (r_2) (mm_parents_35) ((-1))))) (PreH49 : ((Znth (r_2) (mm_parents_35) ((-1))) <= left_2)) (PreH50 : ((Znth (r_2) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH51 : (UniqueLeft right_size_pre mm_values_39 (Znth (r_2) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_values_39 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left) ” 
  &&  “ (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r ) ” 
  &&  “ (x = (LastLeft (mm_pending_37))) ” 
  &&  “ (next_r = (BeforeRight (mm_pending_37))) ” 
  &&  “ ((-1) <= next_r) ” 
  &&  “ (next_r < right_size_pre) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_values_39 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (r_2: Z) (next_r: Z) (old_r: Z) (x: Z) (r: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (old_r >= right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= r)) (PreH20 : (r < right_size_pre)) (PreH21 : (0 <= x)) (PreH22 : (x <= left)) (PreH23 : (0 <= old_r)) (PreH24 : (old_r <= right_size_pre)) (PreH25 : ((-1) <= next_r)) (PreH26 : (next_r < right_size_pre)) (PreH27 : (ScanState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r x old_r next_r )) (PreH28 : (0 <= top_2)) (PreH29 : (top_2 <= left_size_pre)) (PreH30 : ((-1) <= augment_right_2)) (PreH31 : (augment_right_2 < right_size_pre)) (PreH32 : (0 <= left_size_pre)) (PreH33 : (left_size_pre <= 1000)) (PreH34 : (0 <= right_size_pre)) (PreH35 : (right_size_pre <= 1000)) (PreH36 : (0 <= m_pre)) (PreH37 : (m_pre <= INT_MAX)) (PreH38 : (m_pre = (Zlength (us)))) (PreH39 : (Inputs left_size_pre right_size_pre us vs )) (PreH40 : (0 <= left_2)) (PreH41 : (left_2 < left_size_pre)) (PreH42 : (0 <= result_2)) (PreH43 : (result_2 <= left_2)) (PreH44 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH45 : (0 <= r_2)) (PreH46 : (r_2 < right_size_pre)) (PreH47 : (AugmentState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 )) (PreH48 : (0 <= (Znth (r_2) (mm_parents_35) ((-1))))) (PreH49 : ((Znth (r_2) (mm_parents_35) ((-1))) <= left_2)) (PreH50 : ((Znth (r_2) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH51 : (UniqueLeft right_size_pre mm_values_39 (Znth (r_2) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  TT && emp 
|--
  “ (next_r = (BeforeRight (mm_pending_37))) ” 
  &&  “ (x = (LastLeft (mm_pending_37))) ” 
  &&  “ (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_27_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (r_2: Z) (next_r: Z) (old_r: Z) (x: Z) (r: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (old_r >= right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= r)) (PreH20 : (r < right_size_pre)) (PreH21 : (0 <= x)) (PreH22 : (x <= left)) (PreH23 : (0 <= old_r)) (PreH24 : (old_r <= right_size_pre)) (PreH25 : ((-1) <= next_r)) (PreH26 : (next_r < right_size_pre)) (PreH27 : (ScanState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r x old_r next_r )) (PreH28 : (0 <= top_2)) (PreH29 : (top_2 <= left_size_pre)) (PreH30 : ((-1) <= augment_right_2)) (PreH31 : (augment_right_2 < right_size_pre)) (PreH32 : (0 <= left_size_pre)) (PreH33 : (left_size_pre <= 1000)) (PreH34 : (0 <= right_size_pre)) (PreH35 : (right_size_pre <= 1000)) (PreH36 : (0 <= m_pre)) (PreH37 : (m_pre <= INT_MAX)) (PreH38 : (m_pre = (Zlength (us)))) (PreH39 : (Inputs left_size_pre right_size_pre us vs )) (PreH40 : (0 <= left_2)) (PreH41 : (left_2 < left_size_pre)) (PreH42 : (0 <= result_2)) (PreH43 : (result_2 <= left_2)) (PreH44 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH45 : (0 <= r_2)) (PreH46 : (r_2 < right_size_pre)) (PreH47 : (AugmentState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 )) (PreH48 : (0 <= (Znth (r_2) (mm_parents_35) ((-1))))) (PreH49 : ((Znth (r_2) (mm_parents_35) ((-1))) <= left_2)) (PreH50 : ((Znth (r_2) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH51 : (UniqueLeft right_size_pre mm_values_39 (Znth (r_2) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  (next_r = (BeforeRight (mm_pending_37)))
.

Definition algoveri_max_matching_entail_wit_27_split_goal_2 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (r_2: Z) (next_r: Z) (old_r: Z) (x: Z) (r: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (old_r >= right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= r)) (PreH20 : (r < right_size_pre)) (PreH21 : (0 <= x)) (PreH22 : (x <= left)) (PreH23 : (0 <= old_r)) (PreH24 : (old_r <= right_size_pre)) (PreH25 : ((-1) <= next_r)) (PreH26 : (next_r < right_size_pre)) (PreH27 : (ScanState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r x old_r next_r )) (PreH28 : (0 <= top_2)) (PreH29 : (top_2 <= left_size_pre)) (PreH30 : ((-1) <= augment_right_2)) (PreH31 : (augment_right_2 < right_size_pre)) (PreH32 : (0 <= left_size_pre)) (PreH33 : (left_size_pre <= 1000)) (PreH34 : (0 <= right_size_pre)) (PreH35 : (right_size_pre <= 1000)) (PreH36 : (0 <= m_pre)) (PreH37 : (m_pre <= INT_MAX)) (PreH38 : (m_pre = (Zlength (us)))) (PreH39 : (Inputs left_size_pre right_size_pre us vs )) (PreH40 : (0 <= left_2)) (PreH41 : (left_2 < left_size_pre)) (PreH42 : (0 <= result_2)) (PreH43 : (result_2 <= left_2)) (PreH44 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH45 : (0 <= r_2)) (PreH46 : (r_2 < right_size_pre)) (PreH47 : (AugmentState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 )) (PreH48 : (0 <= (Znth (r_2) (mm_parents_35) ((-1))))) (PreH49 : ((Znth (r_2) (mm_parents_35) ((-1))) <= left_2)) (PreH50 : ((Znth (r_2) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH51 : (UniqueLeft right_size_pre mm_values_39 (Znth (r_2) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  (x = (LastLeft (mm_pending_37)))
.

Definition algoveri_max_matching_entail_wit_27_split_goal_3 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (r_2: Z) (next_r: Z) (old_r: Z) (x: Z) (r: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (old_r >= right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= r)) (PreH20 : (r < right_size_pre)) (PreH21 : (0 <= x)) (PreH22 : (x <= left)) (PreH23 : (0 <= old_r)) (PreH24 : (old_r <= right_size_pre)) (PreH25 : ((-1) <= next_r)) (PreH26 : (next_r < right_size_pre)) (PreH27 : (ScanState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r x old_r next_r )) (PreH28 : (0 <= top_2)) (PreH29 : (top_2 <= left_size_pre)) (PreH30 : ((-1) <= augment_right_2)) (PreH31 : (augment_right_2 < right_size_pre)) (PreH32 : (0 <= left_size_pre)) (PreH33 : (left_size_pre <= 1000)) (PreH34 : (0 <= right_size_pre)) (PreH35 : (right_size_pre <= 1000)) (PreH36 : (0 <= m_pre)) (PreH37 : (m_pre <= INT_MAX)) (PreH38 : (m_pre = (Zlength (us)))) (PreH39 : (Inputs left_size_pre right_size_pre us vs )) (PreH40 : (0 <= left_2)) (PreH41 : (left_2 < left_size_pre)) (PreH42 : (0 <= result_2)) (PreH43 : (result_2 <= left_2)) (PreH44 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH45 : (0 <= r_2)) (PreH46 : (r_2 < right_size_pre)) (PreH47 : (AugmentState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 )) (PreH48 : (0 <= (Znth (r_2) (mm_parents_35) ((-1))))) (PreH49 : ((Znth (r_2) (mm_parents_35) ((-1))) <= left_2)) (PreH50 : ((Znth (r_2) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH51 : (UniqueLeft right_size_pre mm_values_39 (Znth (r_2) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )
.

Definition algoveri_max_matching_entail_wit_28 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37_2: EdgeList) (mm_done_38_2: EdgeList) (mm_values_39_2: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (r: Z) (x: Z) (next_r: Z) (adj: Z) (match_r: Z) (seen: Z) (stack_left: Z) (stack_next: Z) (parent_right: Z) (PreH1 : (0 <= top_2)) (PreH2 : (top_2 <= left_size_pre)) (PreH3 : ((-1) <= augment_right_2)) (PreH4 : (augment_right_2 < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left_2)) (PreH14 : (left_2 < left_size_pre)) (PreH15 : (0 <= result_2)) (PreH16 : (result_2 <= left_2)) (PreH17 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= r)) (PreH19 : (r < right_size_pre)) (PreH20 : (0 <= x)) (PreH21 : (x <= left_2)) (PreH22 : (AugmentState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37_2 mm_done_38_2 mm_parents_35 mm_values_39_2 r )) (PreH23 : (x = (LastLeft (mm_pending_37_2)))) (PreH24 : (next_r = (BeforeRight (mm_pending_37_2)))) (PreH25 : ((-1) <= next_r)) (PreH26 : (next_r < right_size_pre)) ,
  (IntArray.full match_r right_size_pre (replace_Znth (r) (x) (mm_values_39_2)) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  EX (mm_pending_37: EdgeList)  (mm_done_38: EdgeList)  (mm_values_39: (@list Z))  (result: Z)  (left: Z)  (augment_right: Z)  (top: Z) ,
  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left_2) ” 
  &&  “ (left_2 < left_size_pre) ” 
  &&  “ (0 <= result_2) ” 
  &&  “ (result_2 <= left_2) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ ((-1) <= next_r) ” 
  &&  “ (next_r < right_size_pre) ” 
  &&  “ (AugmentState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 next_r ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (SuccessPath (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_35 augment_right mm_path_36 ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_values_39 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37_2: EdgeList) (mm_done_38_2: EdgeList) (mm_values_39_2: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (r: Z) (x: Z) (next_r: Z) (PreH1 : (0 <= top_2)) (PreH2 : (top_2 <= left_size_pre)) (PreH3 : ((-1) <= augment_right_2)) (PreH4 : (augment_right_2 < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left_2)) (PreH14 : (left_2 < left_size_pre)) (PreH15 : (0 <= result_2)) (PreH16 : (result_2 <= left_2)) (PreH17 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= r)) (PreH19 : (r < right_size_pre)) (PreH20 : (0 <= x)) (PreH21 : (x <= left_2)) (PreH22 : (AugmentState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37_2 mm_done_38_2 mm_parents_35 mm_values_39_2 r )) (PreH23 : (x = (LastLeft (mm_pending_37_2)))) (PreH24 : (next_r = (BeforeRight (mm_pending_37_2)))) (PreH25 : ((-1) <= next_r)) (PreH26 : (next_r < right_size_pre)) ,
  TT && emp 
|--
  EX (mm_pending_37: EdgeList)  (mm_done_38: EdgeList)  (result: Z)  (left: Z)  (augment_right: Z)  (top: Z) ,
  “ (AugmentState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 (replace_Znth (r) ((LastLeft (mm_pending_37_2))) (mm_values_39_2)) (BeforeRight (mm_pending_37_2)) ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (SuccessPath (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_35 augment_right mm_path_36 ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_29 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (mm_path_36: EdgeList) (parent_right: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (match_r: Z) (adj: Z) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (r: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (r < 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : ((-1) <= r)) (PreH20 : (r < right_size_pre)) (PreH21 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH22 : (0 <= top_2)) (PreH23 : (top_2 <= left_size_pre)) (PreH24 : ((-1) <= augment_right_2)) (PreH25 : (augment_right_2 < right_size_pre)) (PreH26 : (0 <= left_size_pre)) (PreH27 : (left_size_pre <= 1000)) (PreH28 : (0 <= right_size_pre)) (PreH29 : (right_size_pre <= 1000)) (PreH30 : (0 <= m_pre)) (PreH31 : (m_pre <= INT_MAX)) (PreH32 : (m_pre = (Zlength (us)))) (PreH33 : (Inputs left_size_pre right_size_pre us vs )) (PreH34 : (0 <= left_2)) (PreH35 : (left_2 < left_size_pre)) (PreH36 : (0 <= result_2)) (PreH37 : (result_2 <= left_2)) (PreH38 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH39 : (0 <= augment_right_2)) (PreH40 : (augment_right_2 < right_size_pre)) (PreH41 : (SuccessPath (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_parents_35 augment_right_2 mm_path_36 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_values_39 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  EX (mm_values_40: (@list Z)) ,
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (r = (-1)) ” 
  &&  “ (OuterState left_size_pre right_size_pre us vs (left + 1 ) (result + 1 ) mm_matrix_7 mm_values_40 ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_values_40 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (r: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (r < 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : ((-1) <= r)) (PreH20 : (r < right_size_pre)) (PreH21 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH22 : (0 <= top_2)) (PreH23 : (top_2 <= left_size_pre)) (PreH24 : ((-1) <= augment_right_2)) (PreH25 : (augment_right_2 < right_size_pre)) (PreH26 : (0 <= left_size_pre)) (PreH27 : (left_size_pre <= 1000)) (PreH28 : (0 <= right_size_pre)) (PreH29 : (right_size_pre <= 1000)) (PreH30 : (0 <= m_pre)) (PreH31 : (m_pre <= INT_MAX)) (PreH32 : (m_pre = (Zlength (us)))) (PreH33 : (Inputs left_size_pre right_size_pre us vs )) (PreH34 : (0 <= left_2)) (PreH35 : (left_2 < left_size_pre)) (PreH36 : (0 <= result_2)) (PreH37 : (result_2 <= left_2)) (PreH38 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH39 : (0 <= augment_right_2)) (PreH40 : (augment_right_2 < right_size_pre)) (PreH41 : (SuccessPath (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_parents_35 augment_right_2 mm_path_36 )) ,
  TT && emp 
|--
  “ (OuterState left_size_pre right_size_pre us vs (left + 1 ) (result + 1 ) mm_matrix_7 mm_values_39 ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_29_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (top_2: Z) (augment_right_2: Z) (left_2: Z) (result_2: Z) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (r: Z) (result: Z) (left: Z) (augment_right: Z) (top: Z) (PreH1 : (r < 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : ((-1) <= r)) (PreH20 : (r < right_size_pre)) (PreH21 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH22 : (0 <= top_2)) (PreH23 : (top_2 <= left_size_pre)) (PreH24 : ((-1) <= augment_right_2)) (PreH25 : (augment_right_2 < right_size_pre)) (PreH26 : (0 <= left_size_pre)) (PreH27 : (left_size_pre <= 1000)) (PreH28 : (0 <= right_size_pre)) (PreH29 : (right_size_pre <= 1000)) (PreH30 : (0 <= m_pre)) (PreH31 : (m_pre <= INT_MAX)) (PreH32 : (m_pre = (Zlength (us)))) (PreH33 : (Inputs left_size_pre right_size_pre us vs )) (PreH34 : (0 <= left_2)) (PreH35 : (left_2 < left_size_pre)) (PreH36 : (0 <= result_2)) (PreH37 : (result_2 <= left_2)) (PreH38 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH39 : (0 <= augment_right_2)) (PreH40 : (augment_right_2 < right_size_pre)) (PreH41 : (SuccessPath (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_parents_35 augment_right_2 mm_path_36 )) ,
  (OuterState left_size_pre right_size_pre us vs (left + 1 ) (result + 1 ) mm_matrix_7 mm_values_39 )
.

Definition algoveri_max_matching_entail_wit_30_1 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_parents_35: (@list Z)) (mm_values_40: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (stack_left: Z) (stack_next: Z) (parent_right: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (r = (-1))) (PreH18 : (OuterState left_size_pre right_size_pre us vs (left + 1 ) (result + 1 ) mm_matrix_7 mm_values_40 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_values_40 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  EX (mm_matrix_41: (@list Z))  (mm_values_42: (@list Z)) ,
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= (result + 1 )) ” 
  &&  “ ((result + 1 ) <= (left + 1 )) ” 
  &&  “ (OuterState left_size_pre right_size_pre us vs (left + 1 ) (result + 1 ) mm_matrix_41 mm_values_42 ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_41 )
  **  (IntArray.full match_r right_size_pre mm_values_42 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.undef_full parent_right right_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_parents_35: (@list Z)) (mm_values_40: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (parent_right: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (r = (-1))) (PreH18 : (OuterState left_size_pre right_size_pre us vs (left + 1 ) (result + 1 ) mm_matrix_7 mm_values_40 )) ,
  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  (IntArray.undef_full parent_right right_size_pre )
).

Definition algoveri_max_matching_entail_wit_30_1_split_goal_spatial := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_parents_35: (@list Z)) (mm_values_40: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (parent_right: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (r = (-1))) (PreH18 : (OuterState left_size_pre right_size_pre us vs (left + 1 ) (result + 1 ) mm_matrix_7 mm_values_40 )) ,
  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  (IntArray.undef_full parent_right right_size_pre )
.

Definition algoveri_max_matching_entail_wit_30_2 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (stack_left: Z) (stack_next: Z) (parent_right: Z) (mm_parents_35: (@list Z)) (PreH1 : (augment_right < 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : ((-1) <= augment_right)) (PreH20 : (augment_right < right_size_pre)) (PreH21 : (SearchExit (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_35 augment_right )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  EX (mm_matrix_41: (@list Z))  (mm_values_42: (@list Z)) ,
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= (left + 1 )) ” 
  &&  “ (OuterState left_size_pre right_size_pre us vs (left + 1 ) result mm_matrix_41 mm_values_42 ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_41 )
  **  (IntArray.full match_r right_size_pre mm_values_42 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.undef_full parent_right right_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top: Z) (augment_right: Z) (left: Z) (result: Z) (parent_right: Z) (mm_parents_35: (@list Z)) (PreH1 : (augment_right < 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : ((-1) <= augment_right)) (PreH20 : (augment_right < right_size_pre)) (PreH21 : (SearchExit (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_35 augment_right )) ,
  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  “ (OuterState left_size_pre right_size_pre us vs (left + 1 ) result mm_matrix_7 mm_base_values_8 ) ”
  &&  (IntArray.undef_full parent_right right_size_pre )
).

Definition algoveri_max_matching_entail_wit_30_2_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top: Z) (augment_right: Z) (left: Z) (result: Z) (parent_right: Z) (mm_parents_35: (@list Z)) (PreH1 : (augment_right < 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : ((-1) <= augment_right)) (PreH20 : (augment_right < right_size_pre)) (PreH21 : (SearchExit (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_35 augment_right )) ,
  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  “ (OuterState left_size_pre right_size_pre us vs (left + 1 ) result mm_matrix_7 mm_base_values_8 ) ”
.

Definition algoveri_max_matching_entail_wit_30_2_split_goal_spatial := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top: Z) (augment_right: Z) (left: Z) (result: Z) (parent_right: Z) (mm_parents_35: (@list Z)) (PreH1 : (augment_right < 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : ((-1) <= augment_right)) (PreH20 : (augment_right < right_size_pre)) (PreH21 : (SearchExit (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_parents_35 augment_right )) ,
  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  (IntArray.undef_full parent_right right_size_pre )
.

Definition algoveri_max_matching_entail_wit_31 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (mm_matrix_41: (@list Z)) (mm_values_42: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= (left + 1 ))) (PreH17 : (OuterState left_size_pre right_size_pre us vs (left + 1 ) result mm_matrix_41 mm_values_42 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_41 )
  **  (IntArray.full match_r right_size_pre mm_values_42 )
|--
  EX (mm_matrix_5: (@list Z))  (mm_values_6: (@list Z))  (mm_matrix_4: (@list Z)) ,
  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= (left + 1 )) ” 
  &&  “ ((left + 1 ) <= left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= (left + 1 )) ” 
  &&  “ (OuterState left_size_pre right_size_pre us vs (left + 1 ) result mm_matrix_5 mm_values_6 ) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_4 ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_5 )
  **  (IntArray.full match_r right_size_pre mm_values_6 )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (mm_matrix_41: (@list Z)) (mm_values_42: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= (left + 1 ))) (PreH17 : (OuterState left_size_pre right_size_pre us vs (left + 1 ) result mm_matrix_41 mm_values_42 )) ,
  TT && emp 
|--
  EX (mm_matrix_4: (@list Z)) ,
  “ (0 <= (left + 1 )) ” 
  &&  “ ((left + 1 ) <= left_size_pre) ” 
  &&  “ (BuildState left_size_pre right_size_pre us vs (Zlength (us)) mm_matrix_4 ) ”
  &&  emp
).

Definition algoveri_max_matching_entail_wit_32 := 
(
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_4: (@list Z)) (match_r: Z) (adj: Z) (mm_matrix_5: (@list Z)) (mm_values_6: (@list Z)) (result: Z) (left: Z) (PreH1 : (left >= left_size_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= left)) (PreH11 : (left <= left_size_pre)) (PreH12 : (0 <= result)) (PreH13 : (result <= left)) (PreH14 : (OuterState left_size_pre right_size_pre us vs left result mm_matrix_5 mm_values_6 )) (PreH15 : (0 <= left_size_pre)) (PreH16 : (left_size_pre <= 1000)) (PreH17 : (0 <= right_size_pre)) (PreH18 : (right_size_pre <= 1000)) (PreH19 : (0 <= m_pre)) (PreH20 : (m_pre <= INT_MAX)) (PreH21 : (m_pre = (Zlength (us)))) (PreH22 : (Inputs left_size_pre right_size_pre us vs )) (PreH23 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_4 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_5 )
  **  (IntArray.full match_r right_size_pre mm_values_6 )
|--
  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (Answer left_size_pre right_size_pre us vs result ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.undef_full adj (left_size_pre * right_size_pre ) )
  **  (IntArray.undef_full match_r right_size_pre )
) \/
(
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_4: (@list Z)) (match_r: Z) (adj: Z) (mm_matrix_5: (@list Z)) (mm_values_6: (@list Z)) (result: Z) (left: Z) (PreH1 : (left >= left_size_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= left)) (PreH11 : (left <= left_size_pre)) (PreH12 : (0 <= result)) (PreH13 : (result <= left)) (PreH14 : (OuterState left_size_pre right_size_pre us vs left result mm_matrix_5 mm_values_6 )) (PreH15 : (0 <= left_size_pre)) (PreH16 : (left_size_pre <= 1000)) (PreH17 : (0 <= right_size_pre)) (PreH18 : (right_size_pre <= 1000)) (PreH19 : (0 <= m_pre)) (PreH20 : (m_pre <= INT_MAX)) (PreH21 : (m_pre = (Zlength (us)))) (PreH22 : (Inputs left_size_pre right_size_pre us vs )) (PreH23 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_4 )) ,
  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_5 )
  **  (IntArray.full match_r right_size_pre mm_values_6 )
|--
  “ (Answer left_size_pre right_size_pre us vs result ) ”
  &&  (IntArray.undef_full adj (left_size_pre * right_size_pre ) )
  **  (IntArray.undef_full match_r right_size_pre )
).

Definition algoveri_max_matching_entail_wit_32_split_goal_1 := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_4: (@list Z)) (match_r: Z) (adj: Z) (mm_matrix_5: (@list Z)) (mm_values_6: (@list Z)) (result: Z) (left: Z) (PreH1 : (left >= left_size_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= left)) (PreH11 : (left <= left_size_pre)) (PreH12 : (0 <= result)) (PreH13 : (result <= left)) (PreH14 : (OuterState left_size_pre right_size_pre us vs left result mm_matrix_5 mm_values_6 )) (PreH15 : (0 <= left_size_pre)) (PreH16 : (left_size_pre <= 1000)) (PreH17 : (0 <= right_size_pre)) (PreH18 : (right_size_pre <= 1000)) (PreH19 : (0 <= m_pre)) (PreH20 : (m_pre <= INT_MAX)) (PreH21 : (m_pre = (Zlength (us)))) (PreH22 : (Inputs left_size_pre right_size_pre us vs )) (PreH23 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_4 )) ,
  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_5 )
  **  (IntArray.full match_r right_size_pre mm_values_6 )
|--
  “ (Answer left_size_pre right_size_pre us vs result ) ”
.

Definition algoveri_max_matching_entail_wit_32_split_goal_spatial := 
forall (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_4: (@list Z)) (match_r: Z) (adj: Z) (mm_matrix_5: (@list Z)) (mm_values_6: (@list Z)) (result: Z) (left: Z) (PreH1 : (left >= left_size_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= left)) (PreH11 : (left <= left_size_pre)) (PreH12 : (0 <= result)) (PreH13 : (result <= left)) (PreH14 : (OuterState left_size_pre right_size_pre us vs left result mm_matrix_5 mm_values_6 )) (PreH15 : (0 <= left_size_pre)) (PreH16 : (left_size_pre <= 1000)) (PreH17 : (0 <= right_size_pre)) (PreH18 : (right_size_pre <= 1000)) (PreH19 : (0 <= m_pre)) (PreH20 : (m_pre <= INT_MAX)) (PreH21 : (m_pre = (Zlength (us)))) (PreH22 : (Inputs left_size_pre right_size_pre us vs )) (PreH23 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_4 )) ,
  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_5 )
  **  (IntArray.full match_r right_size_pre mm_values_6 )
|--
  (IntArray.undef_full adj (left_size_pre * right_size_pre ) )
  **  (IntArray.undef_full match_r right_size_pre )
.

Definition algoveri_max_matching_return_wit_1 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (result: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (Answer left_size_pre right_size_pre us vs result )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
|--
  “ (Answer left_size_pre right_size_pre us vs result ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
.

Definition algoveri_max_matching_partial_solve_wit_1_pure := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) ,
  ((( &( "adj" ) )) # Ptr  |->_)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
|--
  “ (0 <= (left_size_pre * right_size_pre )) ” 
  &&  “ ((left_size_pre * right_size_pre ) <= INT_MAX) ” 
  &&  “ (sizeof(INT) = sizeof(INT)) ”
.

Definition algoveri_max_matching_partial_solve_wit_1_aux := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
|--
  “ (0 <= (left_size_pre * right_size_pre )) ” 
  &&  “ ((left_size_pre * right_size_pre ) <= INT_MAX) ” 
  &&  “ (sizeof(INT) = sizeof(INT)) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
.

Definition algoveri_max_matching_partial_solve_wit_1 := algoveri_max_matching_partial_solve_wit_1_pure -> algoveri_max_matching_partial_solve_wit_1_aux.

Definition algoveri_max_matching_partial_solve_wit_2_pure := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (retval: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) ,
  ((( &( "match_r" ) )) # Ptr  |->_)
  **  (IntArray.full retval (left_size_pre * right_size_pre ) (Zeros ((left_size_pre * right_size_pre ))) )
  **  ((( &( "adj" ) )) # Ptr  |-> retval)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
|--
  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= INT_MAX) ” 
  &&  “ ((right_size_pre * sizeof(INT) ) = (right_size_pre * sizeof(INT) )) ”
.

Definition algoveri_max_matching_partial_solve_wit_2_aux := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (retval: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) ,
  (IntArray.full retval (left_size_pre * right_size_pre ) (Zeros ((left_size_pre * right_size_pre ))) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
|--
  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= INT_MAX) ” 
  &&  “ ((right_size_pre * sizeof(INT) ) = (right_size_pre * sizeof(INT) )) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ”
  &&  (IntArray.full retval (left_size_pre * right_size_pre ) (Zeros ((left_size_pre * right_size_pre ))) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
.

Definition algoveri_max_matching_partial_solve_wit_2 := algoveri_max_matching_partial_solve_wit_2_pure -> algoveri_max_matching_partial_solve_wit_2_aux.

Definition algoveri_max_matching_partial_solve_wit_3 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_1: (@list Z)) (i: Z) (adj: Z) (match_r: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i < m_pre)) (PreH11 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 )) (PreH12 : (0 <= (Znth (i) (us) (0)))) (PreH13 : ((Znth (i) (us) (0)) < left_size_pre)) (PreH14 : (0 <= (Znth (i) (vs) (0)))) (PreH15 : ((Znth (i) (vs) (0)) < right_size_pre)) (PreH16 : (0 <= (((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ))) (PreH17 : ((((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ) < (left_size_pre * right_size_pre ))) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_1 )
  **  (IntArray.undef_full match_r right_size_pre )
|--
  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < m_pre) ” 
  &&  “ (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 ) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < left_size_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (vs) (0)) < right_size_pre) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ) < (left_size_pre * right_size_pre )) ”
  &&  (((u_pre + (i * sizeof(INT)))) # Int  |-> (Znth i us 0))
  **  (IntArray.missing_i u_pre i 0 m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_1 )
  **  (IntArray.undef_full match_r right_size_pre )
.

Definition algoveri_max_matching_partial_solve_wit_4 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_1: (@list Z)) (i: Z) (adj: Z) (match_r: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i < m_pre)) (PreH11 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 )) (PreH12 : (0 <= (Znth (i) (us) (0)))) (PreH13 : ((Znth (i) (us) (0)) < left_size_pre)) (PreH14 : (0 <= (Znth (i) (vs) (0)))) (PreH15 : ((Znth (i) (vs) (0)) < right_size_pre)) (PreH16 : (0 <= (((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ))) (PreH17 : ((((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ) < (left_size_pre * right_size_pre ))) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_1 )
  **  (IntArray.undef_full match_r right_size_pre )
|--
  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < m_pre) ” 
  &&  “ (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 ) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < left_size_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (vs) (0)) < right_size_pre) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ) < (left_size_pre * right_size_pre )) ”
  &&  (((v_pre + (i * sizeof(INT)))) # Int  |-> (Znth i vs 0))
  **  (IntArray.missing_i v_pre i 0 m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_1 )
  **  (IntArray.undef_full match_r right_size_pre )
.

Definition algoveri_max_matching_partial_solve_wit_5 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_1: (@list Z)) (i: Z) (adj: Z) (match_r: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i < m_pre)) (PreH11 : (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 )) (PreH12 : (0 <= (Znth (i) (us) (0)))) (PreH13 : ((Znth (i) (us) (0)) < left_size_pre)) (PreH14 : (0 <= (Znth (i) (vs) (0)))) (PreH15 : ((Znth (i) (vs) (0)) < right_size_pre)) (PreH16 : (0 <= (((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ))) (PreH17 : ((((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ) < (left_size_pre * right_size_pre ))) ,
  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_1 )
  **  (IntArray.undef_full match_r right_size_pre )
|--
  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < m_pre) ” 
  &&  “ (BuildState left_size_pre right_size_pre us vs i mm_matrix_1 ) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < left_size_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (vs) (0)) < right_size_pre) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((((Znth (i) (us) (0)) * right_size_pre ) + (Znth (i) (vs) (0)) ) < (left_size_pre * right_size_pre )) ”
  &&  (((adj + ((((Znth i us 0) * right_size_pre ) + (Znth i vs 0) ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i adj (((Znth i us 0) * right_size_pre ) + (Znth i vs 0) ) 0 (left_size_pre * right_size_pre ) mm_matrix_1 )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.undef_full match_r right_size_pre )
.

Definition algoveri_max_matching_partial_solve_wit_6 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_2: (@list Z)) (match_r: Z) (adj: Z) (mm_matrix_3: (@list Z)) (r: Z) (PreH1 : (r < right_size_pre)) (PreH2 : (0 <= left_size_pre)) (PreH3 : (left_size_pre <= 1000)) (PreH4 : (0 <= right_size_pre)) (PreH5 : (right_size_pre <= 1000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs left_size_pre right_size_pre us vs )) (PreH10 : (0 <= r)) (PreH11 : (r <= right_size_pre)) (PreH12 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_3 )) (PreH13 : (0 <= left_size_pre)) (PreH14 : (left_size_pre <= 1000)) (PreH15 : (0 <= right_size_pre)) (PreH16 : (right_size_pre <= 1000)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs left_size_pre right_size_pre us vs )) (PreH21 : (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_2 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_3 )
  **  (IntArray.full match_r r (Unseen (r)) )
  **  (IntArray.undef_seg match_r r right_size_pre )
|--
  “ (r < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r <= right_size_pre) ” 
  &&  “ (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_3 ) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (BuildState left_size_pre right_size_pre us vs m_pre mm_matrix_2 ) ”
  &&  (((match_r + (r * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg match_r (r + 1 ) right_size_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_3 )
  **  (IntArray.full match_r r (Unseen (r)) )
.

Definition algoveri_max_matching_partial_solve_wit_7_pure := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (adj: Z) (match_r: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= left)) (PreH10 : (left < left_size_pre)) (PreH11 : (0 <= result)) (PreH12 : (result <= left)) (PreH13 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  ((( &( "seen" ) )) # Ptr  |->_)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
|--
  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= INT_MAX) ” 
  &&  “ (sizeof(INT) = sizeof(INT)) ”
.

Definition algoveri_max_matching_partial_solve_wit_7_aux := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (adj: Z) (match_r: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= left)) (PreH10 : (left < left_size_pre)) (PreH11 : (0 <= result)) (PreH12 : (result <= left)) (PreH13 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
|--
  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= INT_MAX) ” 
  &&  “ (sizeof(INT) = sizeof(INT)) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
.

Definition algoveri_max_matching_partial_solve_wit_7 := algoveri_max_matching_partial_solve_wit_7_pure -> algoveri_max_matching_partial_solve_wit_7_aux.

Definition algoveri_max_matching_partial_solve_wit_8_pure := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (adj: Z) (match_r: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (retval: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= left)) (PreH10 : (left < left_size_pre)) (PreH11 : (0 <= result)) (PreH12 : (result <= left)) (PreH13 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  ((( &( "stack_left" ) )) # Ptr  |->_)
  **  (IntArray.full retval right_size_pre (Zeros (right_size_pre)) )
  **  ((( &( "seen" ) )) # Ptr  |-> retval)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
|--
  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= INT_MAX) ” 
  &&  “ ((left_size_pre * sizeof(INT) ) = (left_size_pre * sizeof(INT) )) ”
.

Definition algoveri_max_matching_partial_solve_wit_8_aux := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (adj: Z) (match_r: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (retval: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= left)) (PreH10 : (left < left_size_pre)) (PreH11 : (0 <= result)) (PreH12 : (result <= left)) (PreH13 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  (IntArray.full retval right_size_pre (Zeros (right_size_pre)) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
|--
  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= INT_MAX) ” 
  &&  “ ((left_size_pre * sizeof(INT) ) = (left_size_pre * sizeof(INT) )) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ”
  &&  (IntArray.full retval right_size_pre (Zeros (right_size_pre)) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
.

Definition algoveri_max_matching_partial_solve_wit_8 := algoveri_max_matching_partial_solve_wit_8_pure -> algoveri_max_matching_partial_solve_wit_8_aux.

Definition algoveri_max_matching_partial_solve_wit_9_pure := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (adj: Z) (match_r: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (retval: Z) (retval_2: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= left)) (PreH10 : (left < left_size_pre)) (PreH11 : (0 <= result)) (PreH12 : (result <= left)) (PreH13 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  ((( &( "stack_next" ) )) # Ptr  |->_)
  **  (IntArray.undef_full retval_2 left_size_pre )
  **  ((( &( "stack_left" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval right_size_pre (Zeros (right_size_pre)) )
  **  ((( &( "seen" ) )) # Ptr  |-> retval)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
|--
  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= INT_MAX) ” 
  &&  “ ((left_size_pre * sizeof(INT) ) = (left_size_pre * sizeof(INT) )) ”
.

Definition algoveri_max_matching_partial_solve_wit_9_aux := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (adj: Z) (match_r: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (retval: Z) (retval_2: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= left)) (PreH10 : (left < left_size_pre)) (PreH11 : (0 <= result)) (PreH12 : (result <= left)) (PreH13 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  (IntArray.undef_full retval_2 left_size_pre )
  **  (IntArray.full retval right_size_pre (Zeros (right_size_pre)) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
|--
  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= INT_MAX) ” 
  &&  “ ((left_size_pre * sizeof(INT) ) = (left_size_pre * sizeof(INT) )) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ”
  &&  (IntArray.undef_full retval_2 left_size_pre )
  **  (IntArray.full retval right_size_pre (Zeros (right_size_pre)) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
.

Definition algoveri_max_matching_partial_solve_wit_9 := algoveri_max_matching_partial_solve_wit_9_pure -> algoveri_max_matching_partial_solve_wit_9_aux.

Definition algoveri_max_matching_partial_solve_wit_10_pure := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (adj: Z) (match_r: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= left)) (PreH10 : (left < left_size_pre)) (PreH11 : (0 <= result)) (PreH12 : (result <= left)) (PreH13 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  ((( &( "parent_right" ) )) # Ptr  |->_)
  **  (IntArray.undef_full retval_3 left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 left_size_pre )
  **  ((( &( "stack_left" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval right_size_pre (Zeros (right_size_pre)) )
  **  ((( &( "seen" ) )) # Ptr  |-> retval)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
|--
  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= INT_MAX) ” 
  &&  “ ((right_size_pre * sizeof(INT) ) = (right_size_pre * sizeof(INT) )) ”
.

Definition algoveri_max_matching_partial_solve_wit_10_aux := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (adj: Z) (match_r: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (0 <= left)) (PreH10 : (left < left_size_pre)) (PreH11 : (0 <= result)) (PreH12 : (result <= left)) (PreH13 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  (IntArray.undef_full retval_3 left_size_pre )
  **  (IntArray.undef_full retval_2 left_size_pre )
  **  (IntArray.full retval right_size_pre (Zeros (right_size_pre)) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
|--
  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= INT_MAX) ” 
  &&  “ ((right_size_pre * sizeof(INT) ) = (right_size_pre * sizeof(INT) )) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ”
  &&  (IntArray.undef_full retval_3 left_size_pre )
  **  (IntArray.undef_full retval_2 left_size_pre )
  **  (IntArray.full retval right_size_pre (Zeros (right_size_pre)) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
.

Definition algoveri_max_matching_partial_solve_wit_10 := algoveri_max_matching_partial_solve_wit_10_pure -> algoveri_max_matching_partial_solve_wit_10_aux.

Definition algoveri_max_matching_partial_solve_wit_11 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (left: Z) (result: Z) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (parent_right: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (match_r: Z) (adj: Z) (i: Z) (result_2: Z) (left_2: Z) (augment_right: Z) (top: Z) (PreH1 : (i < right_size_pre)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left_2)) (PreH15 : (left_2 < left_size_pre)) (PreH16 : (0 <= result_2)) (PreH17 : (result_2 <= left_2)) (PreH18 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (top = 0)) (PreH20 : (augment_right = (-1))) (PreH21 : (0 <= i)) (PreH22 : (i <= right_size_pre)) (PreH23 : (0 <= left_size_pre)) (PreH24 : (left_size_pre <= 1000)) (PreH25 : (0 <= right_size_pre)) (PreH26 : (right_size_pre <= 1000)) (PreH27 : (0 <= m_pre)) (PreH28 : (m_pre <= INT_MAX)) (PreH29 : (m_pre = (Zlength (us)))) (PreH30 : (Inputs left_size_pre right_size_pre us vs )) (PreH31 : (0 <= left)) (PreH32 : (left < left_size_pre)) (PreH33 : (0 <= result)) (PreH34 : (result <= left)) (PreH35 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre (Zeros (right_size_pre)) )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right i (Unseen (i)) )
  **  (IntArray.undef_seg parent_right i right_size_pre )
|--
  “ (i < right_size_pre) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left_2) ” 
  &&  “ (left_2 < left_size_pre) ” 
  &&  “ (0 <= result_2) ” 
  &&  “ (result_2 <= left_2) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (top = 0) ” 
  &&  “ (augment_right = (-1)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ”
  &&  (((parent_right + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg parent_right (i + 1 ) right_size_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre (Zeros (right_size_pre)) )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right i (Unseen (i)) )
.

Definition algoveri_max_matching_partial_solve_wit_12 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (top = 0)) (PreH19 : (augment_right = (-1))) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre (Zeros (right_size_pre)) )
  **  (IntArray.full parent_right right_size_pre (Unseen (right_size_pre)) )
  **  (IntArray.full stack_left 0 EmptyInts )
  **  (IntArray.undef_seg stack_left 0 left_size_pre )
  **  (IntArray.full stack_next 0 EmptyInts )
  **  (IntArray.undef_seg stack_next 0 left_size_pre )
|--
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (top = 0) ” 
  &&  “ (augment_right = (-1)) ”
  &&  (((stack_left + (top * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i stack_left top 0 left_size_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre (Zeros (right_size_pre)) )
  **  (IntArray.full parent_right right_size_pre (Unseen (right_size_pre)) )
  **  (IntArray.full stack_left 0 EmptyInts )
  **  (IntArray.full stack_next 0 EmptyInts )
  **  (IntArray.undef_seg stack_next 0 left_size_pre )
.

Definition algoveri_max_matching_partial_solve_wit_13 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (top = 0)) (PreH19 : (augment_right = (-1))) ,
  (IntArray.full stack_left (0 + 1 ) (app (EmptyInts) ((cons (left) ((@nil Z))))) )
  **  (IntArray.undef_seg stack_left (0 + 1 ) left_size_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre (Zeros (right_size_pre)) )
  **  (IntArray.full parent_right right_size_pre (Unseen (right_size_pre)) )
  **  (IntArray.full stack_next 0 EmptyInts )
  **  (IntArray.undef_seg stack_next 0 left_size_pre )
|--
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (top = 0) ” 
  &&  “ (augment_right = (-1)) ”
  &&  (((stack_next + (top * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i stack_next top 0 left_size_pre )
  **  (IntArray.full stack_left (0 + 1 ) (app (EmptyInts) ((cons (left) ((@nil Z))))) )
  **  (IntArray.undef_seg stack_left (0 + 1 ) left_size_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre (Zeros (right_size_pre)) )
  **  (IntArray.full parent_right right_size_pre (Unseen (right_size_pre)) )
  **  (IntArray.full stack_next 0 EmptyInts )
.

Definition algoveri_max_matching_partial_solve_wit_14 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top)) (PreH19 : (top <= left_size_pre)) (PreH20 : ((-1) <= augment_right)) (PreH21 : (augment_right < right_size_pre)) (PreH22 : (0 < top)) (PreH23 : (augment_right = (-1))) (PreH24 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH25 : (0 <= (Znth ((top - 1 )) (mm_stack_12) (0)))) (PreH26 : ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left)) (PreH27 : (0 <= (Znth ((top - 1 )) (mm_steps_13) (0)))) (PreH28 : ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre)) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  (IntArray.full parent_right right_size_pre mm_parents_11 )
  **  (IntArray.full stack_left top mm_stack_12 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_13 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 < top) ” 
  &&  “ (augment_right = (-1)) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right ) ” 
  &&  “ (0 <= (Znth ((top - 1 )) (mm_stack_12) (0))) ” 
  &&  “ ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left) ” 
  &&  “ (0 <= (Znth ((top - 1 )) (mm_steps_13) (0))) ” 
  &&  “ ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre) ”
  &&  (((stack_left + ((top - 1 ) * sizeof(INT)))) # Int  |-> (Znth (top - 1 ) mm_stack_12 0))
  **  (IntArray.missing_i stack_left (top - 1 ) 0 top mm_stack_12 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  (IntArray.full parent_right right_size_pre mm_parents_11 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_13 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
.

Definition algoveri_max_matching_partial_solve_wit_15 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top)) (PreH19 : (top <= left_size_pre)) (PreH20 : ((-1) <= augment_right)) (PreH21 : (augment_right < right_size_pre)) (PreH22 : (0 < top)) (PreH23 : (augment_right = (-1))) (PreH24 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH25 : (0 <= (Znth ((top - 1 )) (mm_stack_12) (0)))) (PreH26 : ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left)) (PreH27 : (0 <= (Znth ((top - 1 )) (mm_steps_13) (0)))) (PreH28 : ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre)) ,
  (IntArray.full stack_left top mm_stack_12 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  (IntArray.full parent_right right_size_pre mm_parents_11 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_13 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 < top) ” 
  &&  “ (augment_right = (-1)) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right ) ” 
  &&  “ (0 <= (Znth ((top - 1 )) (mm_stack_12) (0))) ” 
  &&  “ ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left) ” 
  &&  “ (0 <= (Znth ((top - 1 )) (mm_steps_13) (0))) ” 
  &&  “ ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre) ”
  &&  (((stack_next + ((top - 1 ) * sizeof(INT)))) # Int  |-> (Znth (top - 1 ) mm_steps_13 0))
  **  (IntArray.missing_i stack_next (top - 1 ) 0 top mm_steps_13 )
  **  (IntArray.full stack_left top mm_stack_12 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_10 )
  **  (IntArray.full parent_right right_size_pre mm_parents_11 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.undef_seg stack_next top left_size_pre )
.

Definition algoveri_max_matching_partial_solve_wit_16 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (stack_next: Z) (stack_left: Z) (parent_right: Z) (seen: Z) (match_r: Z) (adj: Z) (r: Z) (advanced: Z) (x: Z) (result_2: Z) (left_2: Z) (augment_right_2: Z) (top_2: Z) (mm_seen_values_15: (@list Z)) (mm_parents_16: (@list Z)) (mm_stack_17: (@list Z)) (mm_steps_18: (@list Z)) (mm_finished_19: (@list Z)) (PreH1 : (r < right_size_pre)) (PreH2 : (0 <= top_2)) (PreH3 : (top_2 <= left_size_pre)) (PreH4 : ((-1) <= augment_right_2)) (PreH5 : (augment_right_2 < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left_2)) (PreH15 : (left_2 < left_size_pre)) (PreH16 : (0 <= result_2)) (PreH17 : (result_2 <= left_2)) (PreH18 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top_2)) (PreH20 : (top_2 <= left_size_pre)) (PreH21 : ((-1) <= augment_right_2)) (PreH22 : (augment_right_2 < right_size_pre)) (PreH23 : (0 < top_2)) (PreH24 : (0 <= x)) (PreH25 : (x <= left_2)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right_2 = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r <= right_size_pre)) (PreH30 : (RowState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_15 mm_parents_16 mm_stack_17 mm_steps_18 mm_finished_19 x r )) (PreH31 : (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH32 : (StackSize mm_stack_12 top_2 )) (PreH33 : (0 <= top)) (PreH34 : (top <= left_size_pre)) (PreH35 : ((-1) <= augment_right)) (PreH36 : (augment_right < right_size_pre)) (PreH37 : (0 <= left_size_pre)) (PreH38 : (left_size_pre <= 1000)) (PreH39 : (0 <= right_size_pre)) (PreH40 : (right_size_pre <= 1000)) (PreH41 : (0 <= m_pre)) (PreH42 : (m_pre <= INT_MAX)) (PreH43 : (m_pre = (Zlength (us)))) (PreH44 : (Inputs left_size_pre right_size_pre us vs )) (PreH45 : (0 <= left)) (PreH46 : (left < left_size_pre)) (PreH47 : (0 <= result)) (PreH48 : (result <= left)) (PreH49 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH50 : (0 <= top)) (PreH51 : (top <= left_size_pre)) (PreH52 : ((-1) <= augment_right)) (PreH53 : (augment_right < right_size_pre)) (PreH54 : (0 < top)) (PreH55 : (augment_right = (-1))) (PreH56 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right )) (PreH57 : (0 <= (Znth ((top - 1 )) (mm_stack_12) (0)))) (PreH58 : ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left)) (PreH59 : (0 <= (Znth ((top - 1 )) (mm_steps_13) (0)))) (PreH60 : ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre)) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_15 )
  **  (IntArray.full parent_right right_size_pre mm_parents_16 )
  **  (IntArray.full stack_left top_2 mm_stack_17 )
  **  (IntArray.undef_seg stack_left top_2 left_size_pre )
  **  (IntArray.full stack_next top_2 mm_steps_18 )
  **  (IntArray.undef_seg stack_next top_2 left_size_pre )
|--
  “ (r < right_size_pre) ” 
  &&  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left_2) ” 
  &&  “ (left_2 < left_size_pre) ” 
  &&  “ (0 <= result_2) ” 
  &&  “ (result_2 <= left_2) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (0 < top_2) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left_2) ” 
  &&  “ (advanced = 0) ” 
  &&  “ (augment_right_2 = (-1)) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r <= right_size_pre) ” 
  &&  “ (RowState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_15 mm_parents_16 mm_stack_17 mm_steps_18 mm_finished_19 x r ) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) ) ” 
  &&  “ (StackSize mm_stack_12 top_2 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 < top) ” 
  &&  “ (augment_right = (-1)) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right ) ” 
  &&  “ (0 <= (Znth ((top - 1 )) (mm_stack_12) (0))) ” 
  &&  “ ((Znth ((top - 1 )) (mm_stack_12) (0)) <= left) ” 
  &&  “ (0 <= (Znth ((top - 1 )) (mm_steps_13) (0))) ” 
  &&  “ ((Znth ((top - 1 )) (mm_steps_13) (0)) <= right_size_pre) ”
  &&  (((stack_next + ((top_2 - 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_next (top_2 - 1 ) 0 top_2 mm_steps_18 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_15 )
  **  (IntArray.full parent_right right_size_pre mm_parents_16 )
  **  (IntArray.full stack_left top_2 mm_stack_17 )
  **  (IntArray.undef_seg stack_left top_2 left_size_pre )
  **  (IntArray.undef_seg stack_next top_2 left_size_pre )
.

Definition algoveri_max_matching_partial_solve_wit_17 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_20: (@list Z)) (mm_parents_21: (@list Z)) (mm_stack_22: (@list Z)) (mm_steps_23: (@list Z)) (mm_finished_24: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top)) (PreH19 : (top <= left_size_pre)) (PreH20 : ((-1) <= augment_right)) (PreH21 : (augment_right < right_size_pre)) (PreH22 : (0 < top)) (PreH23 : (0 <= x)) (PreH24 : (x <= left)) (PreH25 : (advanced = 0)) (PreH26 : (augment_right = (-1))) (PreH27 : (0 <= r)) (PreH28 : (r < right_size_pre)) (PreH29 : (0 <= ((x * right_size_pre ) + r ))) (PreH30 : (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre ))) (PreH31 : (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r )) (PreH32 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH33 : (StackSize mm_stack_12 top )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_20 )
  **  (IntArray.full parent_right right_size_pre mm_parents_21 )
  **  (IntArray.full stack_left top mm_stack_22 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_23 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 < top) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left) ” 
  &&  “ (advanced = 0) ” 
  &&  “ (augment_right = (-1)) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (0 <= ((x * right_size_pre ) + r )) ” 
  &&  “ (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre )) ” 
  &&  “ (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r ) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) ) ” 
  &&  “ (StackSize mm_stack_12 top ) ”
  &&  (((adj + (((x * right_size_pre ) + r ) * sizeof(INT)))) # Int  |-> (Znth ((x * right_size_pre ) + r ) mm_matrix_7 0))
  **  (IntArray.missing_i adj ((x * right_size_pre ) + r ) 0 (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_20 )
  **  (IntArray.full parent_right right_size_pre mm_parents_21 )
  **  (IntArray.full stack_left top mm_stack_22 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_23 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
.

Definition algoveri_max_matching_partial_solve_wit_18 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_20: (@list Z)) (mm_parents_21: (@list Z)) (mm_stack_22: (@list Z)) (mm_steps_23: (@list Z)) (mm_finished_24: (@list Z)) (PreH1 : ((Znth ((x * right_size_pre ) + r ) mm_matrix_7 0) <> 0)) (PreH2 : (0 <= top)) (PreH3 : (top <= left_size_pre)) (PreH4 : ((-1) <= augment_right)) (PreH5 : (augment_right < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left)) (PreH15 : (left < left_size_pre)) (PreH16 : (0 <= result)) (PreH17 : (result <= left)) (PreH18 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= top)) (PreH20 : (top <= left_size_pre)) (PreH21 : ((-1) <= augment_right)) (PreH22 : (augment_right < right_size_pre)) (PreH23 : (0 < top)) (PreH24 : (0 <= x)) (PreH25 : (x <= left)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r < right_size_pre)) (PreH30 : (0 <= ((x * right_size_pre ) + r ))) (PreH31 : (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre ))) (PreH32 : (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r )) (PreH33 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH34 : (StackSize mm_stack_12 top )) ,
  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_20 )
  **  (IntArray.full parent_right right_size_pre mm_parents_21 )
  **  (IntArray.full stack_left top mm_stack_22 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_23 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ ((Znth ((x * right_size_pre ) + r ) mm_matrix_7 0) <> 0) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 < top) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left) ” 
  &&  “ (advanced = 0) ” 
  &&  “ (augment_right = (-1)) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (0 <= ((x * right_size_pre ) + r )) ” 
  &&  “ (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre )) ” 
  &&  “ (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r ) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) ) ” 
  &&  “ (StackSize mm_stack_12 top ) ”
  &&  (((seen + (r * sizeof(INT)))) # Int  |-> (Znth r mm_seen_values_20 0))
  **  (IntArray.missing_i seen r 0 right_size_pre mm_seen_values_20 )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full parent_right right_size_pre mm_parents_21 )
  **  (IntArray.full stack_left top mm_stack_22 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_23 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
.

Definition algoveri_max_matching_partial_solve_wit_19 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_20: (@list Z)) (mm_parents_21: (@list Z)) (mm_stack_22: (@list Z)) (mm_steps_23: (@list Z)) (mm_finished_24: (@list Z)) (PreH1 : ((Znth r mm_seen_values_20 0) = 0)) (PreH2 : ((Znth ((x * right_size_pre ) + r ) mm_matrix_7 0) <> 0)) (PreH3 : (0 <= top)) (PreH4 : (top <= left_size_pre)) (PreH5 : ((-1) <= augment_right)) (PreH6 : (augment_right < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left)) (PreH16 : (left < left_size_pre)) (PreH17 : (0 <= result)) (PreH18 : (result <= left)) (PreH19 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top)) (PreH21 : (top <= left_size_pre)) (PreH22 : ((-1) <= augment_right)) (PreH23 : (augment_right < right_size_pre)) (PreH24 : (0 < top)) (PreH25 : (0 <= x)) (PreH26 : (x <= left)) (PreH27 : (advanced = 0)) (PreH28 : (augment_right = (-1))) (PreH29 : (0 <= r)) (PreH30 : (r < right_size_pre)) (PreH31 : (0 <= ((x * right_size_pre ) + r ))) (PreH32 : (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre ))) (PreH33 : (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r )) (PreH34 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH35 : (StackSize mm_stack_12 top )) ,
  (IntArray.full seen right_size_pre mm_seen_values_20 )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full parent_right right_size_pre mm_parents_21 )
  **  (IntArray.full stack_left top mm_stack_22 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_23 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ ((Znth r mm_seen_values_20 0) = 0) ” 
  &&  “ ((Znth ((x * right_size_pre ) + r ) mm_matrix_7 0) <> 0) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 < top) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left) ” 
  &&  “ (advanced = 0) ” 
  &&  “ (augment_right = (-1)) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (0 <= ((x * right_size_pre ) + r )) ” 
  &&  “ (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre )) ” 
  &&  “ (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r ) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) ) ” 
  &&  “ (StackSize mm_stack_12 top ) ”
  &&  (((seen + (r * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i seen r 0 right_size_pre mm_seen_values_20 )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full parent_right right_size_pre mm_parents_21 )
  **  (IntArray.full stack_left top mm_stack_22 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_23 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
.

Definition algoveri_max_matching_partial_solve_wit_20 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_20: (@list Z)) (mm_parents_21: (@list Z)) (mm_stack_22: (@list Z)) (mm_steps_23: (@list Z)) (mm_finished_24: (@list Z)) (PreH1 : ((Znth r mm_seen_values_20 0) = 0)) (PreH2 : ((Znth ((x * right_size_pre ) + r ) mm_matrix_7 0) <> 0)) (PreH3 : (0 <= top)) (PreH4 : (top <= left_size_pre)) (PreH5 : ((-1) <= augment_right)) (PreH6 : (augment_right < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left)) (PreH16 : (left < left_size_pre)) (PreH17 : (0 <= result)) (PreH18 : (result <= left)) (PreH19 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top)) (PreH21 : (top <= left_size_pre)) (PreH22 : ((-1) <= augment_right)) (PreH23 : (augment_right < right_size_pre)) (PreH24 : (0 < top)) (PreH25 : (0 <= x)) (PreH26 : (x <= left)) (PreH27 : (advanced = 0)) (PreH28 : (augment_right = (-1))) (PreH29 : (0 <= r)) (PreH30 : (r < right_size_pre)) (PreH31 : (0 <= ((x * right_size_pre ) + r ))) (PreH32 : (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre ))) (PreH33 : (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r )) (PreH34 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH35 : (StackSize mm_stack_12 top )) ,
  (IntArray.full seen right_size_pre (replace_Znth (r) (1) (mm_seen_values_20)) )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full parent_right right_size_pre mm_parents_21 )
  **  (IntArray.full stack_left top mm_stack_22 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_23 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ ((Znth r mm_seen_values_20 0) = 0) ” 
  &&  “ ((Znth ((x * right_size_pre ) + r ) mm_matrix_7 0) <> 0) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 < top) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left) ” 
  &&  “ (advanced = 0) ” 
  &&  “ (augment_right = (-1)) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (0 <= ((x * right_size_pre ) + r )) ” 
  &&  “ (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre )) ” 
  &&  “ (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r ) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) ) ” 
  &&  “ (StackSize mm_stack_12 top ) ”
  &&  (((parent_right + (r * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i parent_right r 0 right_size_pre mm_parents_21 )
  **  (IntArray.full seen right_size_pre (replace_Znth (r) (1) (mm_seen_values_20)) )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full stack_left top mm_stack_22 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_23 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
.

Definition algoveri_max_matching_partial_solve_wit_21 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_20: (@list Z)) (mm_parents_21: (@list Z)) (mm_stack_22: (@list Z)) (mm_steps_23: (@list Z)) (mm_finished_24: (@list Z)) (PreH1 : ((Znth r mm_seen_values_20 0) = 0)) (PreH2 : ((Znth ((x * right_size_pre ) + r ) mm_matrix_7 0) <> 0)) (PreH3 : (0 <= top)) (PreH4 : (top <= left_size_pre)) (PreH5 : ((-1) <= augment_right)) (PreH6 : (augment_right < right_size_pre)) (PreH7 : (0 <= left_size_pre)) (PreH8 : (left_size_pre <= 1000)) (PreH9 : (0 <= right_size_pre)) (PreH10 : (right_size_pre <= 1000)) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= INT_MAX)) (PreH13 : (m_pre = (Zlength (us)))) (PreH14 : (Inputs left_size_pre right_size_pre us vs )) (PreH15 : (0 <= left)) (PreH16 : (left < left_size_pre)) (PreH17 : (0 <= result)) (PreH18 : (result <= left)) (PreH19 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH20 : (0 <= top)) (PreH21 : (top <= left_size_pre)) (PreH22 : ((-1) <= augment_right)) (PreH23 : (augment_right < right_size_pre)) (PreH24 : (0 < top)) (PreH25 : (0 <= x)) (PreH26 : (x <= left)) (PreH27 : (advanced = 0)) (PreH28 : (augment_right = (-1))) (PreH29 : (0 <= r)) (PreH30 : (r < right_size_pre)) (PreH31 : (0 <= ((x * right_size_pre ) + r ))) (PreH32 : (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre ))) (PreH33 : (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r )) (PreH34 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH35 : (StackSize mm_stack_12 top )) ,
  (IntArray.full parent_right right_size_pre (replace_Znth (r) (x) (mm_parents_21)) )
  **  (IntArray.full seen right_size_pre (replace_Znth (r) (1) (mm_seen_values_20)) )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full stack_left top mm_stack_22 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_23 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ ((Znth r mm_seen_values_20 0) = 0) ” 
  &&  “ ((Znth ((x * right_size_pre ) + r ) mm_matrix_7 0) <> 0) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 < top) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left) ” 
  &&  “ (advanced = 0) ” 
  &&  “ (augment_right = (-1)) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (0 <= ((x * right_size_pre ) + r )) ” 
  &&  “ (((x * right_size_pre ) + r ) < (left_size_pre * right_size_pre )) ” 
  &&  “ (RowOpen (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_20 mm_parents_21 mm_stack_22 mm_steps_23 mm_finished_24 x r ) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) ) ” 
  &&  “ (StackSize mm_stack_12 top ) ”
  &&  (((match_r + (r * sizeof(INT)))) # Int  |-> (Znth r mm_base_values_8 0))
  **  (IntArray.missing_i match_r r 0 right_size_pre mm_base_values_8 )
  **  (IntArray.full parent_right right_size_pre (replace_Znth (r) (x) (mm_parents_21)) )
  **  (IntArray.full seen right_size_pre (replace_Znth (r) (1) (mm_seen_values_20)) )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full stack_left top mm_stack_22 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_23 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
.

Definition algoveri_max_matching_partial_solve_wit_22 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_25: (@list Z)) (mm_parents_26: (@list Z)) (mm_stack_27: (@list Z)) (mm_steps_28: (@list Z)) (mm_finished_29: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top)) (PreH19 : (top <= left_size_pre)) (PreH20 : ((-1) <= augment_right)) (PreH21 : (augment_right < right_size_pre)) (PreH22 : (0 < top)) (PreH23 : (top < left_size_pre)) (PreH24 : (0 <= x)) (PreH25 : (x <= left)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r < right_size_pre)) (PreH30 : (0 <= (Znth (r) (mm_base_values_8) (0)))) (PreH31 : ((Znth (r) (mm_base_values_8) (0)) < left)) (PreH32 : (PushReady (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_25 mm_parents_26 mm_stack_27 mm_steps_28 mm_finished_29 x r )) (PreH33 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH34 : (StackSize mm_stack_12 top )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full seen right_size_pre mm_seen_values_25 )
  **  (IntArray.full parent_right right_size_pre mm_parents_26 )
  **  (IntArray.full stack_left top mm_stack_27 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_28 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 < top) ” 
  &&  “ (top < left_size_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left) ” 
  &&  “ (advanced = 0) ” 
  &&  “ (augment_right = (-1)) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (0 <= (Znth (r) (mm_base_values_8) (0))) ” 
  &&  “ ((Znth (r) (mm_base_values_8) (0)) < left) ” 
  &&  “ (PushReady (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_25 mm_parents_26 mm_stack_27 mm_steps_28 mm_finished_29 x r ) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) ) ” 
  &&  “ (StackSize mm_stack_12 top ) ”
  &&  (((match_r + (r * sizeof(INT)))) # Int  |-> (Znth r mm_base_values_8 0))
  **  (IntArray.missing_i match_r r 0 right_size_pre mm_base_values_8 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full seen right_size_pre mm_seen_values_25 )
  **  (IntArray.full parent_right right_size_pre mm_parents_26 )
  **  (IntArray.full stack_left top mm_stack_27 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_28 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
.

Definition algoveri_max_matching_partial_solve_wit_23 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_25: (@list Z)) (mm_parents_26: (@list Z)) (mm_stack_27: (@list Z)) (mm_steps_28: (@list Z)) (mm_finished_29: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top)) (PreH19 : (top <= left_size_pre)) (PreH20 : ((-1) <= augment_right)) (PreH21 : (augment_right < right_size_pre)) (PreH22 : (0 < top)) (PreH23 : (top < left_size_pre)) (PreH24 : (0 <= x)) (PreH25 : (x <= left)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r < right_size_pre)) (PreH30 : (0 <= (Znth (r) (mm_base_values_8) (0)))) (PreH31 : ((Znth (r) (mm_base_values_8) (0)) < left)) (PreH32 : (PushReady (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_25 mm_parents_26 mm_stack_27 mm_steps_28 mm_finished_29 x r )) (PreH33 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH34 : (StackSize mm_stack_12 top )) ,
  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full seen right_size_pre mm_seen_values_25 )
  **  (IntArray.full parent_right right_size_pre mm_parents_26 )
  **  (IntArray.full stack_left top mm_stack_27 )
  **  (IntArray.undef_seg stack_left top left_size_pre )
  **  (IntArray.full stack_next top mm_steps_28 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 < top) ” 
  &&  “ (top < left_size_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left) ” 
  &&  “ (advanced = 0) ” 
  &&  “ (augment_right = (-1)) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (0 <= (Znth (r) (mm_base_values_8) (0))) ” 
  &&  “ ((Znth (r) (mm_base_values_8) (0)) < left) ” 
  &&  “ (PushReady (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_25 mm_parents_26 mm_stack_27 mm_steps_28 mm_finished_29 x r ) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) ) ” 
  &&  “ (StackSize mm_stack_12 top ) ”
  &&  (((stack_left + (top * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg stack_left (top + 1 ) left_size_pre )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full seen right_size_pre mm_seen_values_25 )
  **  (IntArray.full parent_right right_size_pre mm_parents_26 )
  **  (IntArray.full stack_left top mm_stack_27 )
  **  (IntArray.full stack_next top mm_steps_28 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
.

Definition algoveri_max_matching_partial_solve_wit_24 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_seen_values_10: (@list Z)) (mm_parents_11: (@list Z)) (mm_stack_12: (@list Z)) (mm_steps_13: (@list Z)) (mm_finished_14: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (x: Z) (advanced: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (parent_right: Z) (stack_left: Z) (stack_next: Z) (mm_seen_values_25: (@list Z)) (mm_parents_26: (@list Z)) (mm_stack_27: (@list Z)) (mm_steps_28: (@list Z)) (mm_finished_29: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= top)) (PreH19 : (top <= left_size_pre)) (PreH20 : ((-1) <= augment_right)) (PreH21 : (augment_right < right_size_pre)) (PreH22 : (0 < top)) (PreH23 : (top < left_size_pre)) (PreH24 : (0 <= x)) (PreH25 : (x <= left)) (PreH26 : (advanced = 0)) (PreH27 : (augment_right = (-1))) (PreH28 : (0 <= r)) (PreH29 : (r < right_size_pre)) (PreH30 : (0 <= (Znth (r) (mm_base_values_8) (0)))) (PreH31 : ((Znth (r) (mm_base_values_8) (0)) < left)) (PreH32 : (PushReady (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_25 mm_parents_26 mm_stack_27 mm_steps_28 mm_finished_29 x r )) (PreH33 : (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) )) (PreH34 : (StackSize mm_stack_12 top )) ,
  (IntArray.full stack_left (top + 1 ) (app (mm_stack_27) ((cons ((Znth r mm_base_values_8 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg stack_left (top + 1 ) left_size_pre )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full seen right_size_pre mm_seen_values_25 )
  **  (IntArray.full parent_right right_size_pre mm_parents_26 )
  **  (IntArray.full stack_next top mm_steps_28 )
  **  (IntArray.undef_seg stack_next top left_size_pre )
|--
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 < top) ” 
  &&  “ (top < left_size_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left) ” 
  &&  “ (advanced = 0) ” 
  &&  “ (augment_right = (-1)) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (0 <= (Znth (r) (mm_base_values_8) (0))) ” 
  &&  “ ((Znth (r) (mm_base_values_8) (0)) < left) ” 
  &&  “ (PushReady (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_25 mm_parents_26 mm_stack_27 mm_steps_28 mm_finished_29 x r ) ” 
  &&  “ (SearchState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 (-1) ) ” 
  &&  “ (StackSize mm_stack_12 top ) ”
  &&  (((stack_next + (top * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg stack_next (top + 1 ) left_size_pre )
  **  (IntArray.full stack_left (top + 1 ) (app (mm_stack_27) ((cons ((Znth r mm_base_values_8 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg stack_left (top + 1 ) left_size_pre )
  **  (IntArray.full match_r right_size_pre mm_base_values_8 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full seen right_size_pre mm_seen_values_25 )
  **  (IntArray.full parent_right right_size_pre mm_parents_26 )
  **  (IntArray.full stack_next top mm_steps_28 )
.

Definition algoveri_max_matching_partial_solve_wit_25 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (adj: Z) (match_r: Z) (seen: Z) (stack_left: Z) (stack_next: Z) (parent_right: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= r)) (PreH19 : (r < right_size_pre)) (PreH20 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH21 : (0 <= (Znth (r) (mm_parents_35) ((-1))))) (PreH22 : ((Znth (r) (mm_parents_35) ((-1))) <= left)) (PreH23 : ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH24 : (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_values_39 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r ) ” 
  &&  “ (0 <= (Znth (r) (mm_parents_35) ((-1)))) ” 
  &&  “ ((Znth (r) (mm_parents_35) ((-1))) <= left) ” 
  &&  “ ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37))) ” 
  &&  “ (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) ) ”
  &&  (((parent_right + (r * sizeof(INT)))) # Int  |-> (Znth r mm_parents_35 0))
  **  (IntArray.missing_i parent_right r 0 right_size_pre mm_parents_35 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_values_39 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
.

Definition algoveri_max_matching_partial_solve_wit_26 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (parent_right: Z) (stack_next: Z) (stack_left: Z) (seen: Z) (match_r: Z) (adj: Z) (next_r: Z) (old_r: Z) (x: Z) (r_2: Z) (result_2: Z) (left_2: Z) (augment_right_2: Z) (top_2: Z) (PreH1 : (old_r < right_size_pre)) (PreH2 : (0 <= top_2)) (PreH3 : (top_2 <= left_size_pre)) (PreH4 : ((-1) <= augment_right_2)) (PreH5 : (augment_right_2 < right_size_pre)) (PreH6 : (0 <= left_size_pre)) (PreH7 : (left_size_pre <= 1000)) (PreH8 : (0 <= right_size_pre)) (PreH9 : (right_size_pre <= 1000)) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= INT_MAX)) (PreH12 : (m_pre = (Zlength (us)))) (PreH13 : (Inputs left_size_pre right_size_pre us vs )) (PreH14 : (0 <= left_2)) (PreH15 : (left_2 < left_size_pre)) (PreH16 : (0 <= result_2)) (PreH17 : (result_2 <= left_2)) (PreH18 : (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH19 : (0 <= r_2)) (PreH20 : (r_2 < right_size_pre)) (PreH21 : (0 <= x)) (PreH22 : (x <= left_2)) (PreH23 : (0 <= old_r)) (PreH24 : (old_r <= right_size_pre)) (PreH25 : ((-1) <= next_r)) (PreH26 : (next_r < right_size_pre)) (PreH27 : (ScanState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 x old_r next_r )) (PreH28 : (0 <= top)) (PreH29 : (top <= left_size_pre)) (PreH30 : ((-1) <= augment_right)) (PreH31 : (augment_right < right_size_pre)) (PreH32 : (0 <= left_size_pre)) (PreH33 : (left_size_pre <= 1000)) (PreH34 : (0 <= right_size_pre)) (PreH35 : (right_size_pre <= 1000)) (PreH36 : (0 <= m_pre)) (PreH37 : (m_pre <= INT_MAX)) (PreH38 : (m_pre = (Zlength (us)))) (PreH39 : (Inputs left_size_pre right_size_pre us vs )) (PreH40 : (0 <= left)) (PreH41 : (left < left_size_pre)) (PreH42 : (0 <= result)) (PreH43 : (result <= left)) (PreH44 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH45 : (0 <= r)) (PreH46 : (r < right_size_pre)) (PreH47 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH48 : (0 <= (Znth (r) (mm_parents_35) ((-1))))) (PreH49 : ((Znth (r) (mm_parents_35) ((-1))) <= left)) (PreH50 : ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37)))) (PreH51 : (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_values_39 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  “ (old_r < right_size_pre) ” 
  &&  “ (0 <= top_2) ” 
  &&  “ (top_2 <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right_2) ” 
  &&  “ (augment_right_2 < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left_2) ” 
  &&  “ (left_2 < left_size_pre) ” 
  &&  “ (0 <= result_2) ” 
  &&  “ (result_2 <= left_2) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left_2 result_2 mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= r_2) ” 
  &&  “ (r_2 < right_size_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left_2) ” 
  &&  “ (0 <= old_r) ” 
  &&  “ (old_r <= right_size_pre) ” 
  &&  “ ((-1) <= next_r) ” 
  &&  “ (next_r < right_size_pre) ” 
  &&  “ (ScanState (GraphEdges (us) (vs)) left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r_2 x old_r next_r ) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r ) ” 
  &&  “ (0 <= (Znth (r) (mm_parents_35) ((-1)))) ” 
  &&  “ ((Znth (r) (mm_parents_35) ((-1))) <= left) ” 
  &&  “ ((Znth (r) (mm_parents_35) ((-1))) = (LastLeft (mm_pending_37))) ” 
  &&  “ (UniqueLeft right_size_pre mm_values_39 (Znth (r) (mm_parents_35) ((-1))) (BeforeRight (mm_pending_37)) ) ”
  &&  (((match_r + (old_r * sizeof(INT)))) # Int  |-> (Znth old_r mm_values_39 0))
  **  (IntArray.missing_i match_r old_r 0 right_size_pre mm_values_39 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
.

Definition algoveri_max_matching_partial_solve_wit_27 := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (mm_matrix_7: (@list Z)) (mm_base_values_8: (@list Z)) (mm_old_9: EdgeList) (mm_parents_35: (@list Z)) (mm_path_36: EdgeList) (mm_pending_37: EdgeList) (mm_done_38: EdgeList) (mm_values_39: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (r: Z) (x: Z) (next_r: Z) (adj: Z) (match_r: Z) (seen: Z) (stack_left: Z) (stack_next: Z) (parent_right: Z) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= left)) (PreH17 : (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 )) (PreH18 : (0 <= r)) (PreH19 : (r < right_size_pre)) (PreH20 : (0 <= x)) (PreH21 : (x <= left)) (PreH22 : (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r )) (PreH23 : (x = (LastLeft (mm_pending_37)))) (PreH24 : (next_r = (BeforeRight (mm_pending_37)))) (PreH25 : ((-1) <= next_r)) (PreH26 : (next_r < right_size_pre)) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.full match_r right_size_pre mm_values_39 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
|--
  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= left) ” 
  &&  “ (OldState left_size_pre right_size_pre us vs left result mm_matrix_7 mm_base_values_8 mm_old_9 ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < right_size_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= left) ” 
  &&  “ (AugmentState (GraphEdges (us) (vs)) left right_size_pre mm_old_9 mm_path_36 mm_pending_37 mm_done_38 mm_parents_35 mm_values_39 r ) ” 
  &&  “ (x = (LastLeft (mm_pending_37))) ” 
  &&  “ (next_r = (BeforeRight (mm_pending_37))) ” 
  &&  “ ((-1) <= next_r) ” 
  &&  “ (next_r < right_size_pre) ”
  &&  (((match_r + (r * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i match_r r 0 right_size_pre mm_values_39 )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_7 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full parent_right right_size_pre mm_parents_35 )
.

Definition algoveri_max_matching_partial_solve_wit_28_pure := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (stack_left: Z) (stack_next: Z) (parent_right: Z) (mm_matrix_41: (@list Z)) (mm_values_42: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= (left + 1 ))) (PreH17 : (OuterState left_size_pre right_size_pre us vs (left + 1 ) result mm_matrix_41 mm_values_42 )) ,
  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_41 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_values_42 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  (IntArray.undef_full seen right_size_pre )
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.undef_full stack_left left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.undef_full stack_next left_size_pre )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.undef_full parent_right right_size_pre )
|--
  “ (0 <= right_size_pre) ”
.

Definition algoveri_max_matching_partial_solve_wit_28_aux := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (stack_left: Z) (stack_next: Z) (parent_right: Z) (mm_matrix_41: (@list Z)) (mm_values_42: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= (left + 1 ))) (PreH17 : (OuterState left_size_pre right_size_pre us vs (left + 1 ) result mm_matrix_41 mm_values_42 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_41 )
  **  (IntArray.full match_r right_size_pre mm_values_42 )
  **  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.undef_full parent_right right_size_pre )
|--
  “ (0 <= right_size_pre) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= (left + 1 )) ” 
  &&  “ (OuterState left_size_pre right_size_pre us vs (left + 1 ) result mm_matrix_41 mm_values_42 ) ”
  &&  (IntArray.undef_full seen right_size_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_41 )
  **  (IntArray.full match_r right_size_pre mm_values_42 )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.undef_full parent_right right_size_pre )
.

Definition algoveri_max_matching_partial_solve_wit_28 := algoveri_max_matching_partial_solve_wit_28_pure -> algoveri_max_matching_partial_solve_wit_28_aux.

Definition algoveri_max_matching_partial_solve_wit_29_pure := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (stack_left: Z) (stack_next: Z) (parent_right: Z) (mm_matrix_41: (@list Z)) (mm_values_42: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= (left + 1 ))) (PreH17 : (OuterState left_size_pre right_size_pre us vs (left + 1 ) result mm_matrix_41 mm_values_42 )) ,
  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_41 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_values_42 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  (IntArray.undef_full stack_left left_size_pre )
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.undef_full stack_next left_size_pre )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.undef_full parent_right right_size_pre )
|--
  “ (0 <= left_size_pre) ”
.

Definition algoveri_max_matching_partial_solve_wit_29_aux := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (stack_left: Z) (stack_next: Z) (parent_right: Z) (mm_matrix_41: (@list Z)) (mm_values_42: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= (left + 1 ))) (PreH17 : (OuterState left_size_pre right_size_pre us vs (left + 1 ) result mm_matrix_41 mm_values_42 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_41 )
  **  (IntArray.full match_r right_size_pre mm_values_42 )
  **  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.undef_full parent_right right_size_pre )
|--
  “ (0 <= left_size_pre) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= (left + 1 )) ” 
  &&  “ (OuterState left_size_pre right_size_pre us vs (left + 1 ) result mm_matrix_41 mm_values_42 ) ”
  &&  (IntArray.undef_full stack_left left_size_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_41 )
  **  (IntArray.full match_r right_size_pre mm_values_42 )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.undef_full parent_right right_size_pre )
.

Definition algoveri_max_matching_partial_solve_wit_29 := algoveri_max_matching_partial_solve_wit_29_pure -> algoveri_max_matching_partial_solve_wit_29_aux.

Definition algoveri_max_matching_partial_solve_wit_30_pure := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (stack_left: Z) (stack_next: Z) (parent_right: Z) (mm_matrix_41: (@list Z)) (mm_values_42: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= (left + 1 ))) (PreH17 : (OuterState left_size_pre right_size_pre us vs (left + 1 ) result mm_matrix_41 mm_values_42 )) ,
  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_41 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_values_42 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  (IntArray.undef_full stack_next left_size_pre )
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.undef_full parent_right right_size_pre )
|--
  “ (0 <= left_size_pre) ”
.

Definition algoveri_max_matching_partial_solve_wit_30_aux := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (stack_next: Z) (parent_right: Z) (mm_matrix_41: (@list Z)) (mm_values_42: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= (left + 1 ))) (PreH17 : (OuterState left_size_pre right_size_pre us vs (left + 1 ) result mm_matrix_41 mm_values_42 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_41 )
  **  (IntArray.full match_r right_size_pre mm_values_42 )
  **  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.undef_full parent_right right_size_pre )
|--
  “ (0 <= left_size_pre) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= (left + 1 )) ” 
  &&  “ (OuterState left_size_pre right_size_pre us vs (left + 1 ) result mm_matrix_41 mm_values_42 ) ”
  &&  (IntArray.undef_full stack_next left_size_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_41 )
  **  (IntArray.full match_r right_size_pre mm_values_42 )
  **  (IntArray.undef_full parent_right right_size_pre )
.

Definition algoveri_max_matching_partial_solve_wit_30 := algoveri_max_matching_partial_solve_wit_30_pure -> algoveri_max_matching_partial_solve_wit_30_aux.

Definition algoveri_max_matching_partial_solve_wit_31_pure := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (seen: Z) (stack_left: Z) (stack_next: Z) (parent_right: Z) (mm_matrix_41: (@list Z)) (mm_values_42: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= (left + 1 ))) (PreH17 : (OuterState left_size_pre right_size_pre us vs (left + 1 ) result mm_matrix_41 mm_values_42 )) ,
  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "augment_right" ) )) # Int  |-> augment_right)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_41 )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.full match_r right_size_pre mm_values_42 )
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "stack_left" ) )) # Ptr  |-> stack_left)
  **  ((( &( "stack_next" ) )) # Ptr  |-> stack_next)
  **  ((( &( "parent_right" ) )) # Ptr  |-> parent_right)
  **  (IntArray.undef_full parent_right right_size_pre )
|--
  “ (0 <= right_size_pre) ”
.

Definition algoveri_max_matching_partial_solve_wit_31_aux := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (top: Z) (augment_right: Z) (left: Z) (result: Z) (adj: Z) (match_r: Z) (parent_right: Z) (mm_matrix_41: (@list Z)) (mm_values_42: (@list Z)) (PreH1 : (0 <= top)) (PreH2 : (top <= left_size_pre)) (PreH3 : ((-1) <= augment_right)) (PreH4 : (augment_right < right_size_pre)) (PreH5 : (0 <= left_size_pre)) (PreH6 : (left_size_pre <= 1000)) (PreH7 : (0 <= right_size_pre)) (PreH8 : (right_size_pre <= 1000)) (PreH9 : (0 <= m_pre)) (PreH10 : (m_pre <= INT_MAX)) (PreH11 : (m_pre = (Zlength (us)))) (PreH12 : (Inputs left_size_pre right_size_pre us vs )) (PreH13 : (0 <= left)) (PreH14 : (left < left_size_pre)) (PreH15 : (0 <= result)) (PreH16 : (result <= (left + 1 ))) (PreH17 : (OuterState left_size_pre right_size_pre us vs (left + 1 ) result mm_matrix_41 mm_values_42 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_41 )
  **  (IntArray.full match_r right_size_pre mm_values_42 )
  **  (IntArray.undef_full parent_right right_size_pre )
|--
  “ (0 <= right_size_pre) ” 
  &&  “ (0 <= top) ” 
  &&  “ (top <= left_size_pre) ” 
  &&  “ ((-1) <= augment_right) ” 
  &&  “ (augment_right < right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (0 <= left) ” 
  &&  “ (left < left_size_pre) ” 
  &&  “ (0 <= result) ” 
  &&  “ (result <= (left + 1 )) ” 
  &&  “ (OuterState left_size_pre right_size_pre us vs (left + 1 ) result mm_matrix_41 mm_values_42 ) ”
  &&  (IntArray.undef_full parent_right right_size_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj (left_size_pre * right_size_pre ) mm_matrix_41 )
  **  (IntArray.full match_r right_size_pre mm_values_42 )
.

Definition algoveri_max_matching_partial_solve_wit_31 := algoveri_max_matching_partial_solve_wit_31_pure -> algoveri_max_matching_partial_solve_wit_31_aux.

Definition algoveri_max_matching_partial_solve_wit_32_pure := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (result: Z) (adj: Z) (match_r: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (Answer left_size_pre right_size_pre us vs result )) ,
  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  (IntArray.undef_full adj (left_size_pre * right_size_pre ) )
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.undef_full match_r right_size_pre )
|--
  “ (0 <= (left_size_pre * right_size_pre )) ”
.

Definition algoveri_max_matching_partial_solve_wit_32_aux := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (result: Z) (adj: Z) (match_r: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (Answer left_size_pre right_size_pre us vs result )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.undef_full adj (left_size_pre * right_size_pre ) )
  **  (IntArray.undef_full match_r right_size_pre )
|--
  “ (0 <= (left_size_pre * right_size_pre )) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (Answer left_size_pre right_size_pre us vs result ) ”
  &&  (IntArray.undef_full adj (left_size_pre * right_size_pre ) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.undef_full match_r right_size_pre )
.

Definition algoveri_max_matching_partial_solve_wit_32 := algoveri_max_matching_partial_solve_wit_32_pure -> algoveri_max_matching_partial_solve_wit_32_aux.

Definition algoveri_max_matching_partial_solve_wit_33_pure := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (result: Z) (adj: Z) (match_r: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (Answer left_size_pre right_size_pre us vs result )) ,
  ((( &( "left_size" ) )) # Int  |-> left_size_pre)
  **  ((( &( "right_size" ) )) # Int  |-> right_size_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "adj" ) )) # Ptr  |-> adj)
  **  ((( &( "match_r" ) )) # Ptr  |-> match_r)
  **  (IntArray.undef_full match_r right_size_pre )
|--
  “ (0 <= right_size_pre) ”
.

Definition algoveri_max_matching_partial_solve_wit_33_aux := 
forall (v_pre: Z) (u_pre: Z) (m_pre: Z) (right_size_pre: Z) (left_size_pre: Z) (vs: (@list Z)) (us: (@list Z)) (result: Z) (match_r: Z) (PreH1 : (0 <= left_size_pre)) (PreH2 : (left_size_pre <= 1000)) (PreH3 : (0 <= right_size_pre)) (PreH4 : (right_size_pre <= 1000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs left_size_pre right_size_pre us vs )) (PreH9 : (Answer left_size_pre right_size_pre us vs result )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.undef_full match_r right_size_pre )
|--
  “ (0 <= right_size_pre) ” 
  &&  “ (0 <= left_size_pre) ” 
  &&  “ (left_size_pre <= 1000) ” 
  &&  “ (0 <= right_size_pre) ” 
  &&  “ (right_size_pre <= 1000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs left_size_pre right_size_pre us vs ) ” 
  &&  “ (Answer left_size_pre right_size_pre us vs result ) ”
  &&  (IntArray.undef_full match_r right_size_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
.

Definition algoveri_max_matching_partial_solve_wit_33 := algoveri_max_matching_partial_solve_wit_33_pure -> algoveri_max_matching_partial_solve_wit_33_aux.

Module Type VC_Correct.


Axiom proof_of_algoveri_max_matching_safety_wit_1 : algoveri_max_matching_safety_wit_1.
Axiom proof_of_algoveri_max_matching_safety_wit_2 : algoveri_max_matching_safety_wit_2.
Axiom proof_of_algoveri_max_matching_safety_wit_3 : algoveri_max_matching_safety_wit_3.
Axiom proof_of_algoveri_max_matching_safety_wit_4 : algoveri_max_matching_safety_wit_4.
Axiom proof_of_algoveri_max_matching_safety_wit_5 : algoveri_max_matching_safety_wit_5.
Axiom proof_of_algoveri_max_matching_safety_wit_6 : algoveri_max_matching_safety_wit_6.
Axiom proof_of_algoveri_max_matching_safety_wit_7 : algoveri_max_matching_safety_wit_7.
Axiom proof_of_algoveri_max_matching_safety_wit_8 : algoveri_max_matching_safety_wit_8.
Axiom proof_of_algoveri_max_matching_safety_wit_9 : algoveri_max_matching_safety_wit_9.
Axiom proof_of_algoveri_max_matching_safety_wit_10 : algoveri_max_matching_safety_wit_10.
Axiom proof_of_algoveri_max_matching_safety_wit_11 : algoveri_max_matching_safety_wit_11.
Axiom proof_of_algoveri_max_matching_safety_wit_12 : algoveri_max_matching_safety_wit_12.
Axiom proof_of_algoveri_max_matching_safety_wit_13 : algoveri_max_matching_safety_wit_13.
Axiom proof_of_algoveri_max_matching_safety_wit_14 : algoveri_max_matching_safety_wit_14.
Axiom proof_of_algoveri_max_matching_safety_wit_15 : algoveri_max_matching_safety_wit_15.
Axiom proof_of_algoveri_max_matching_safety_wit_16 : algoveri_max_matching_safety_wit_16.
Axiom proof_of_algoveri_max_matching_safety_wit_17 : algoveri_max_matching_safety_wit_17.
Axiom proof_of_algoveri_max_matching_safety_wit_18 : algoveri_max_matching_safety_wit_18.
Axiom proof_of_algoveri_max_matching_safety_wit_19 : algoveri_max_matching_safety_wit_19.
Axiom proof_of_algoveri_max_matching_safety_wit_20 : algoveri_max_matching_safety_wit_20.
Axiom proof_of_algoveri_max_matching_safety_wit_21 : algoveri_max_matching_safety_wit_21.
Axiom proof_of_algoveri_max_matching_safety_wit_22 : algoveri_max_matching_safety_wit_22.
Axiom proof_of_algoveri_max_matching_safety_wit_23 : algoveri_max_matching_safety_wit_23.
Axiom proof_of_algoveri_max_matching_safety_wit_24 : algoveri_max_matching_safety_wit_24.
Axiom proof_of_algoveri_max_matching_safety_wit_25 : algoveri_max_matching_safety_wit_25.
Axiom proof_of_algoveri_max_matching_safety_wit_26 : algoveri_max_matching_safety_wit_26.
Axiom proof_of_algoveri_max_matching_safety_wit_27 : algoveri_max_matching_safety_wit_27.
Axiom proof_of_algoveri_max_matching_safety_wit_28 : algoveri_max_matching_safety_wit_28.
Axiom proof_of_algoveri_max_matching_safety_wit_29 : algoveri_max_matching_safety_wit_29.
Axiom proof_of_algoveri_max_matching_safety_wit_30 : algoveri_max_matching_safety_wit_30.
Axiom proof_of_algoveri_max_matching_safety_wit_31 : algoveri_max_matching_safety_wit_31.
Axiom proof_of_algoveri_max_matching_safety_wit_32 : algoveri_max_matching_safety_wit_32.
Axiom proof_of_algoveri_max_matching_safety_wit_33 : algoveri_max_matching_safety_wit_33.
Axiom proof_of_algoveri_max_matching_safety_wit_34 : algoveri_max_matching_safety_wit_34.
Axiom proof_of_algoveri_max_matching_safety_wit_35 : algoveri_max_matching_safety_wit_35.
Axiom proof_of_algoveri_max_matching_safety_wit_36 : algoveri_max_matching_safety_wit_36.
Axiom proof_of_algoveri_max_matching_safety_wit_37 : algoveri_max_matching_safety_wit_37.
Axiom proof_of_algoveri_max_matching_safety_wit_38 : algoveri_max_matching_safety_wit_38.
Axiom proof_of_algoveri_max_matching_safety_wit_39 : algoveri_max_matching_safety_wit_39.
Axiom proof_of_algoveri_max_matching_safety_wit_40 : algoveri_max_matching_safety_wit_40.
Axiom proof_of_algoveri_max_matching_safety_wit_41 : algoveri_max_matching_safety_wit_41.
Axiom proof_of_algoveri_max_matching_safety_wit_42 : algoveri_max_matching_safety_wit_42.
Axiom proof_of_algoveri_max_matching_safety_wit_43 : algoveri_max_matching_safety_wit_43.
Axiom proof_of_algoveri_max_matching_safety_wit_44 : algoveri_max_matching_safety_wit_44.
Axiom proof_of_algoveri_max_matching_safety_wit_45 : algoveri_max_matching_safety_wit_45.
Axiom proof_of_algoveri_max_matching_safety_wit_46 : algoveri_max_matching_safety_wit_46.
Axiom proof_of_algoveri_max_matching_safety_wit_47 : algoveri_max_matching_safety_wit_47.
Axiom proof_of_algoveri_max_matching_safety_wit_48 : algoveri_max_matching_safety_wit_48.
Axiom proof_of_algoveri_max_matching_safety_wit_49 : algoveri_max_matching_safety_wit_49.
Axiom proof_of_algoveri_max_matching_safety_wit_50 : algoveri_max_matching_safety_wit_50.
Axiom proof_of_algoveri_max_matching_safety_wit_51 : algoveri_max_matching_safety_wit_51.
Axiom proof_of_algoveri_max_matching_entail_wit_1 : algoveri_max_matching_entail_wit_1.
Axiom proof_of_algoveri_max_matching_entail_wit_2 : algoveri_max_matching_entail_wit_2.
Axiom proof_of_algoveri_max_matching_entail_wit_3 : algoveri_max_matching_entail_wit_3.
Axiom proof_of_algoveri_max_matching_entail_wit_4 : algoveri_max_matching_entail_wit_4.
Axiom proof_of_algoveri_max_matching_entail_wit_5 : algoveri_max_matching_entail_wit_5.
Axiom proof_of_algoveri_max_matching_entail_wit_6 : algoveri_max_matching_entail_wit_6.
Axiom proof_of_algoveri_max_matching_entail_wit_7 : algoveri_max_matching_entail_wit_7.
Axiom proof_of_algoveri_max_matching_entail_wit_8 : algoveri_max_matching_entail_wit_8.
Axiom proof_of_algoveri_max_matching_entail_wit_9 : algoveri_max_matching_entail_wit_9.
Axiom proof_of_algoveri_max_matching_entail_wit_10 : algoveri_max_matching_entail_wit_10.
Axiom proof_of_algoveri_max_matching_entail_wit_11 : algoveri_max_matching_entail_wit_11.
Axiom proof_of_algoveri_max_matching_entail_wit_12 : algoveri_max_matching_entail_wit_12.
Axiom proof_of_algoveri_max_matching_entail_wit_13 : algoveri_max_matching_entail_wit_13.
Axiom proof_of_algoveri_max_matching_entail_wit_14 : algoveri_max_matching_entail_wit_14.
Axiom proof_of_algoveri_max_matching_entail_wit_15 : algoveri_max_matching_entail_wit_15.
Axiom proof_of_algoveri_max_matching_entail_wit_16 : algoveri_max_matching_entail_wit_16.
Axiom proof_of_algoveri_max_matching_entail_wit_17 : algoveri_max_matching_entail_wit_17.
Axiom proof_of_algoveri_max_matching_entail_wit_18_1 : algoveri_max_matching_entail_wit_18_1.
Axiom proof_of_algoveri_max_matching_entail_wit_18_2 : algoveri_max_matching_entail_wit_18_2.
Axiom proof_of_algoveri_max_matching_entail_wit_19_1 : algoveri_max_matching_entail_wit_19_1.
Axiom proof_of_algoveri_max_matching_entail_wit_19_2 : algoveri_max_matching_entail_wit_19_2.
Axiom proof_of_algoveri_max_matching_entail_wit_19_3 : algoveri_max_matching_entail_wit_19_3.
Axiom proof_of_algoveri_max_matching_entail_wit_20_1 : algoveri_max_matching_entail_wit_20_1.
Axiom proof_of_algoveri_max_matching_entail_wit_20_2 : algoveri_max_matching_entail_wit_20_2.
Axiom proof_of_algoveri_max_matching_entail_wit_20_3 : algoveri_max_matching_entail_wit_20_3.
Axiom proof_of_algoveri_max_matching_entail_wit_21_1 : algoveri_max_matching_entail_wit_21_1.
Axiom proof_of_algoveri_max_matching_entail_wit_21_2 : algoveri_max_matching_entail_wit_21_2.
Axiom proof_of_algoveri_max_matching_entail_wit_22 : algoveri_max_matching_entail_wit_22.
Axiom proof_of_algoveri_max_matching_entail_wit_23 : algoveri_max_matching_entail_wit_23.
Axiom proof_of_algoveri_max_matching_entail_wit_24 : algoveri_max_matching_entail_wit_24.
Axiom proof_of_algoveri_max_matching_entail_wit_25 : algoveri_max_matching_entail_wit_25.
Axiom proof_of_algoveri_max_matching_entail_wit_26_1 : algoveri_max_matching_entail_wit_26_1.
Axiom proof_of_algoveri_max_matching_entail_wit_26_2 : algoveri_max_matching_entail_wit_26_2.
Axiom proof_of_algoveri_max_matching_entail_wit_27 : algoveri_max_matching_entail_wit_27.
Axiom proof_of_algoveri_max_matching_entail_wit_28 : algoveri_max_matching_entail_wit_28.
Axiom proof_of_algoveri_max_matching_entail_wit_29 : algoveri_max_matching_entail_wit_29.
Axiom proof_of_algoveri_max_matching_entail_wit_30_1 : algoveri_max_matching_entail_wit_30_1.
Axiom proof_of_algoveri_max_matching_entail_wit_30_2 : algoveri_max_matching_entail_wit_30_2.
Axiom proof_of_algoveri_max_matching_entail_wit_31 : algoveri_max_matching_entail_wit_31.
Axiom proof_of_algoveri_max_matching_entail_wit_32 : algoveri_max_matching_entail_wit_32.
Axiom proof_of_algoveri_max_matching_return_wit_1 : algoveri_max_matching_return_wit_1.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_1_pure : algoveri_max_matching_partial_solve_wit_1_pure.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_1 : algoveri_max_matching_partial_solve_wit_1.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_2_pure : algoveri_max_matching_partial_solve_wit_2_pure.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_2 : algoveri_max_matching_partial_solve_wit_2.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_3 : algoveri_max_matching_partial_solve_wit_3.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_4 : algoveri_max_matching_partial_solve_wit_4.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_5 : algoveri_max_matching_partial_solve_wit_5.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_6 : algoveri_max_matching_partial_solve_wit_6.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_7_pure : algoveri_max_matching_partial_solve_wit_7_pure.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_7 : algoveri_max_matching_partial_solve_wit_7.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_8_pure : algoveri_max_matching_partial_solve_wit_8_pure.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_8 : algoveri_max_matching_partial_solve_wit_8.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_9_pure : algoveri_max_matching_partial_solve_wit_9_pure.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_9 : algoveri_max_matching_partial_solve_wit_9.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_10_pure : algoveri_max_matching_partial_solve_wit_10_pure.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_10 : algoveri_max_matching_partial_solve_wit_10.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_11 : algoveri_max_matching_partial_solve_wit_11.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_12 : algoveri_max_matching_partial_solve_wit_12.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_13 : algoveri_max_matching_partial_solve_wit_13.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_14 : algoveri_max_matching_partial_solve_wit_14.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_15 : algoveri_max_matching_partial_solve_wit_15.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_16 : algoveri_max_matching_partial_solve_wit_16.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_17 : algoveri_max_matching_partial_solve_wit_17.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_18 : algoveri_max_matching_partial_solve_wit_18.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_19 : algoveri_max_matching_partial_solve_wit_19.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_20 : algoveri_max_matching_partial_solve_wit_20.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_21 : algoveri_max_matching_partial_solve_wit_21.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_22 : algoveri_max_matching_partial_solve_wit_22.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_23 : algoveri_max_matching_partial_solve_wit_23.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_24 : algoveri_max_matching_partial_solve_wit_24.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_25 : algoveri_max_matching_partial_solve_wit_25.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_26 : algoveri_max_matching_partial_solve_wit_26.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_27 : algoveri_max_matching_partial_solve_wit_27.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_28_pure : algoveri_max_matching_partial_solve_wit_28_pure.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_28 : algoveri_max_matching_partial_solve_wit_28.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_29_pure : algoveri_max_matching_partial_solve_wit_29_pure.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_29 : algoveri_max_matching_partial_solve_wit_29.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_30_pure : algoveri_max_matching_partial_solve_wit_30_pure.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_30 : algoveri_max_matching_partial_solve_wit_30.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_31_pure : algoveri_max_matching_partial_solve_wit_31_pure.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_31 : algoveri_max_matching_partial_solve_wit_31.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_32_pure : algoveri_max_matching_partial_solve_wit_32_pure.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_32 : algoveri_max_matching_partial_solve_wit_32.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_33_pure : algoveri_max_matching_partial_solve_wit_33_pure.
Axiom proof_of_algoveri_max_matching_partial_solve_wit_33 : algoveri_max_matching_partial_solve_wit_33.

End VC_Correct.
