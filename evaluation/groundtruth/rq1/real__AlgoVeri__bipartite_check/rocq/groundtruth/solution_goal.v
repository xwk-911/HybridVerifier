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
Require Import PVbenchAlgoVeri.AlgoVeri.bipartite_check.rocq.spec_lib.
Local Open Scope sac.

(*----- Function algoveri_bipartite_check -----*)

Definition algoveri_bipartite_check_safety_wit_1 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.undef_full color_pre n_pre )
  **  (IntArray.undef_full adj_pre (n_pre * n_pre ) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_bipartite_check_safety_wit_2 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= i)) (PreH9 : (i <= (n_pre * n_pre ))) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= INT_MAX)) (PreH12 : ((n_pre * n_pre ) <= INT_MAX)) (PreH13 : (0 <= m_pre)) (PreH14 : (m_pre <= INT_MAX)) (PreH15 : (m_pre = (Zlength (us)))) (PreH16 : (Inputs n_pre us vs )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre i (Zeros (i)) )
  **  (IntArray.undef_seg adj_pre i (n_pre * n_pre ) )
  **  (IntArray.undef_full color_pre n_pre )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre * n_pre )) ”
.

Definition algoveri_bipartite_check_safety_wit_3 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (PreH1 : (i < (n_pre * n_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n_pre * n_pre ))) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= INT_MAX)) (PreH13 : ((n_pre * n_pre ) <= INT_MAX)) (PreH14 : (0 <= m_pre)) (PreH15 : (m_pre <= INT_MAX)) (PreH16 : (m_pre = (Zlength (us)))) (PreH17 : (Inputs n_pre us vs )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre i (Zeros (i)) )
  **  (IntArray.undef_seg adj_pre i (n_pre * n_pre ) )
  **  (IntArray.undef_full color_pre n_pre )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_bipartite_check_safety_wit_4 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (PreH1 : (i < (n_pre * n_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n_pre * n_pre ))) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= INT_MAX)) (PreH13 : ((n_pre * n_pre ) <= INT_MAX)) (PreH14 : (0 <= m_pre)) (PreH15 : (m_pre <= INT_MAX)) (PreH16 : (m_pre = (Zlength (us)))) (PreH17 : (Inputs n_pre us vs )) ,
  (IntArray.full adj_pre (i + 1 ) (app ((Zeros (i))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg adj_pre (i + 1 ) (n_pre * n_pre ) )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.undef_full color_pre n_pre )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition algoveri_bipartite_check_safety_wit_5 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (Zeros ((n_pre * n_pre ))) )
  **  (IntArray.undef_full color_pre n_pre )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_bipartite_check_safety_wit_6 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= INT_MAX)) (PreH13 : ((n_pre * n_pre ) <= INT_MAX)) (PreH14 : (0 <= m_pre)) (PreH15 : (m_pre <= INT_MAX)) (PreH16 : (m_pre = (Zlength (us)))) (PreH17 : (Inputs n_pre us vs )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (Zeros ((n_pre * n_pre ))) )
  **  (IntArray.full color_pre i (Unseen (i)) )
  **  (IntArray.undef_seg color_pre i n_pre )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition algoveri_bipartite_check_safety_wit_7 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= INT_MAX)) (PreH13 : ((n_pre * n_pre ) <= INT_MAX)) (PreH14 : (0 <= m_pre)) (PreH15 : (m_pre <= INT_MAX)) (PreH16 : (m_pre = (Zlength (us)))) (PreH17 : (Inputs n_pre us vs )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (Zeros ((n_pre * n_pre ))) )
  **  (IntArray.full color_pre i (Unseen (i)) )
  **  (IntArray.undef_seg color_pre i n_pre )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_bipartite_check_safety_wit_8 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= INT_MAX)) (PreH13 : ((n_pre * n_pre ) <= INT_MAX)) (PreH14 : (0 <= m_pre)) (PreH15 : (m_pre <= INT_MAX)) (PreH16 : (m_pre = (Zlength (us)))) (PreH17 : (Inputs n_pre us vs )) ,
  (IntArray.full color_pre (i + 1 ) (app ((Unseen (i))) ((cons ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg color_pre (i + 1 ) n_pre )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (Zeros ((n_pre * n_pre ))) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition algoveri_bipartite_check_safety_wit_9 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (Zeros ((n_pre * n_pre ))) )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_bipartite_check_safety_wit_10 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= i)) (PreH9 : (i < m_pre)) (PreH10 : (MatrixBuilt n_pre us vs i matrix )) (PreH11 : (0 <= (Znth (i) (us) (0)))) (PreH12 : ((Znth (i) (us) (0)) < n_pre)) (PreH13 : (0 <= (Znth (i) (vs) (0)))) (PreH14 : ((Znth (i) (vs) (0)) < n_pre)) (PreH15 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH16 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH17 : (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ))) (PreH18 : ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre ))) ,
  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ ((((Znth i us 0) * n_pre ) + (Znth i vs 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i us 0) * n_pre ) + (Znth i vs 0) )) ”
.

Definition algoveri_bipartite_check_safety_wit_11 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= i)) (PreH9 : (i < m_pre)) (PreH10 : (MatrixBuilt n_pre us vs i matrix )) (PreH11 : (0 <= (Znth (i) (us) (0)))) (PreH12 : ((Znth (i) (us) (0)) < n_pre)) (PreH13 : (0 <= (Znth (i) (vs) (0)))) (PreH14 : ((Znth (i) (vs) (0)) < n_pre)) (PreH15 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH16 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH17 : (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ))) (PreH18 : ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre ))) ,
  (IntArray.full u_pre m_pre us )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (((Znth i us 0) * n_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i us 0) * n_pre )) ”
.

Definition algoveri_bipartite_check_safety_wit_12 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= i)) (PreH9 : (i < m_pre)) (PreH10 : (MatrixBuilt n_pre us vs i matrix )) (PreH11 : (0 <= (Znth (i) (us) (0)))) (PreH12 : ((Znth (i) (us) (0)) < n_pre)) (PreH13 : (0 <= (Znth (i) (vs) (0)))) (PreH14 : ((Znth (i) (vs) (0)) < n_pre)) (PreH15 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH16 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH17 : (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ))) (PreH18 : ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre ))) ,
  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_bipartite_check_safety_wit_13 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= i)) (PreH9 : (i < m_pre)) (PreH10 : (MatrixBuilt n_pre us vs i matrix )) (PreH11 : (0 <= (Znth (i) (us) (0)))) (PreH12 : ((Znth (i) (us) (0)) < n_pre)) (PreH13 : (0 <= (Znth (i) (vs) (0)))) (PreH14 : ((Znth (i) (vs) (0)) < n_pre)) (PreH15 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH16 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH17 : (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ))) (PreH18 : ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre ))) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full adj_pre (n_pre * n_pre ) (replace_Znth ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) (1) (matrix)) )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ ((((Znth i vs 0) * n_pre ) + (Znth i us 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i vs 0) * n_pre ) + (Znth i us 0) )) ”
.

Definition algoveri_bipartite_check_safety_wit_14 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= i)) (PreH9 : (i < m_pre)) (PreH10 : (MatrixBuilt n_pre us vs i matrix )) (PreH11 : (0 <= (Znth (i) (us) (0)))) (PreH12 : ((Znth (i) (us) (0)) < n_pre)) (PreH13 : (0 <= (Znth (i) (vs) (0)))) (PreH14 : ((Znth (i) (vs) (0)) < n_pre)) (PreH15 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH16 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH17 : (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ))) (PreH18 : ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre ))) ,
  (IntArray.full v_pre m_pre vs )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (replace_Znth ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) (1) (matrix)) )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (((Znth i vs 0) * n_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i vs 0) * n_pre )) ”
.

Definition algoveri_bipartite_check_safety_wit_15 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= i)) (PreH9 : (i < m_pre)) (PreH10 : (MatrixBuilt n_pre us vs i matrix )) (PreH11 : (0 <= (Znth (i) (us) (0)))) (PreH12 : ((Znth (i) (us) (0)) < n_pre)) (PreH13 : (0 <= (Znth (i) (vs) (0)))) (PreH14 : ((Znth (i) (vs) (0)) < n_pre)) (PreH15 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH16 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH17 : (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ))) (PreH18 : ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre ))) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full adj_pre (n_pre * n_pre ) (replace_Znth ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) (1) (matrix)) )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_bipartite_check_safety_wit_16 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= i)) (PreH9 : (i < m_pre)) (PreH10 : (MatrixBuilt n_pre us vs i matrix )) (PreH11 : (0 <= (Znth (i) (us) (0)))) (PreH12 : ((Znth (i) (us) (0)) < n_pre)) (PreH13 : (0 <= (Znth (i) (vs) (0)))) (PreH14 : ((Znth (i) (vs) (0)) < n_pre)) (PreH15 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH16 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH17 : (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ))) (PreH18 : ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre ))) ,
  (IntArray.full adj_pre (n_pre * n_pre ) (replace_Znth ((((Znth i vs 0) * n_pre ) + (Znth i us 0) )) (1) ((replace_Znth ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) (1) (matrix)))) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition algoveri_bipartite_check_safety_wit_17 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (MatrixBuilt n_pre us vs m_pre matrix )) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_bipartite_check_safety_wit_18 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (MatrixBuilt n_pre us vs m_pre matrix )) ,
  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_bipartite_check_safety_wit_19 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (s: Z) (base_ok: Z) (base_colors: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) ,
  (IntArray.full color_pre n_pre base_colors )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ok" ) )) # Int  |-> base_ok)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_bipartite_check_safety_wit_20 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (s: Z) (base_ok: Z) (base_colors: (@list Z)) (PreH1 : ((Znth s base_colors 0) < 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) ,
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  (IntArray.full color_pre n_pre base_colors )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ok" ) )) # Int  |-> base_ok)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_bipartite_check_safety_wit_21 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (s: Z) (base_ok: Z) (base_colors: (@list Z)) (PreH1 : ((Znth s base_colors 0) < 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) ,
  ((( &( "h" ) )) # Int  |->_)
  **  (IntArray.full color_pre n_pre base_colors )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ok" ) )) # Int  |-> base_ok)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_bipartite_check_safety_wit_22 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s: Z) (h: Z) (t: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (h = 0)) (PreH15 : (t = 0)) ,
  (IntArray.full q_pre (0 + 1 ) (app (EmptyInts) ((cons (s) ((@nil Z))))) )
  **  (IntArray.undef_seg q_pre (0 + 1 ) n_pre )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ok" ) )) # Int  |-> base_ok)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre base_colors )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition algoveri_bipartite_check_safety_wit_23 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s: Z) (h: Z) (t: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (h = 0)) (PreH15 : (t = 0)) ,
  (IntArray.full q_pre (0 + 1 ) (app (EmptyInts) ((cons (s) ((@nil Z))))) )
  **  (IntArray.undef_seg q_pre (0 + 1 ) n_pre )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ok" ) )) # Int  |-> base_ok)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> (t + 1 ))
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre base_colors )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_bipartite_check_safety_wit_24 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s: Z) (h_2: Z) (t: Z) (queue: (@list Z)) (colors: (@list Z)) (ok: Z) (t_2: Z) (h: Z) (s_2: Z) (PreH1 : (h < t_2)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s_2)) (PreH10 : (s_2 < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH14 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH15 : (0 <= h)) (PreH16 : (h <= t_2)) (PreH17 : (t_2 <= n_pre)) (PreH18 : (0 <= ok)) (PreH19 : (ok <= 1)) (PreH20 : (LoopState n_pre us vs s_2 base_ok base_colors h ok queue colors matrix )) (PreH21 : (0 <= n_pre)) (PreH22 : (n_pre <= INT_MAX)) (PreH23 : ((n_pre * n_pre ) <= INT_MAX)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre us vs )) (PreH28 : (0 <= s)) (PreH29 : (s < n_pre)) (PreH30 : (0 <= base_ok)) (PreH31 : (base_ok <= 1)) (PreH32 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH33 : ((Znth (s) (base_colors) (0)) < 0)) (PreH34 : (h_2 = 0)) (PreH35 : (t = 0)) ,
  (IntArray.full q_pre t_2 queue )
  **  ((( &( "x" ) )) # Int  |-> (Znth h queue 0))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "s" ) )) # Int  |-> s_2)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t_2)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.undef_seg q_pre t_2 n_pre )
|--
  “ ((h + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition algoveri_bipartite_check_safety_wit_25 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (1 <= h)) (PreH15 : (h <= t)) (PreH16 : (t <= n_pre)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= row_ok)) (PreH20 : (row_ok <= 1)) (PreH21 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) ,
  ((( &( "y" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "ok" ) )) # Int  |-> row_ok)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre row_colors )
  **  (IntArray.full q_pre t row_queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_bipartite_check_safety_wit_26 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (1 <= h)) (PreH15 : (h <= t)) (PreH16 : (t <= n_pre)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= ok)) (PreH20 : (ok <= 1)) (PreH21 : (0 <= row_ok)) (PreH22 : (row_ok <= 1)) (PreH23 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH24 : (0 <= y)) (PreH25 : (y < n_pre)) (PreH26 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH27 : (0 <= ((x * n_pre ) + y ))) (PreH28 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ (((x * n_pre ) + y ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((x * n_pre ) + y )) ”
.

Definition algoveri_bipartite_check_safety_wit_27 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (1 <= h)) (PreH15 : (h <= t)) (PreH16 : (t <= n_pre)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= ok)) (PreH20 : (ok <= 1)) (PreH21 : (0 <= row_ok)) (PreH22 : (row_ok <= 1)) (PreH23 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH24 : (0 <= y)) (PreH25 : (y < n_pre)) (PreH26 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH27 : (0 <= ((x * n_pre ) + y ))) (PreH28 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ ((x * n_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x * n_pre )) ”
.

Definition algoveri_bipartite_check_safety_wit_28 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (1 <= h)) (PreH15 : (h <= t)) (PreH16 : (t <= n_pre)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= ok)) (PreH20 : (ok <= 1)) (PreH21 : (0 <= row_ok)) (PreH22 : (row_ok <= 1)) (PreH23 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH24 : (0 <= y)) (PreH25 : (y < n_pre)) (PreH26 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH27 : (0 <= ((x * n_pre ) + y ))) (PreH28 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : ((Znth ((x * n_pre ) + y ) matrix 0) <> 0)) ,
  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_bipartite_check_safety_wit_29 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (1 <= h)) (PreH15 : (h <= t)) (PreH16 : (t <= n_pre)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= ok)) (PreH20 : (ok <= 1)) (PreH21 : (0 <= row_ok)) (PreH22 : (row_ok <= 1)) (PreH23 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH24 : (0 <= y)) (PreH25 : (y < n_pre)) (PreH26 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH27 : (0 <= ((x * n_pre ) + y ))) (PreH28 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : (x <> y)) (PreH30 : (t < n_pre)) (PreH31 : (0 <= (Znth (x) (colors) (0)))) (PreH32 : ((Znth (x) (colors) (0)) <= 1)) (PreH33 : ((Znth (y) (colors) (0)) < 0)) (PreH34 : ((Znth (((x * n_pre ) + y )) (matrix) (0)) <> 0)) ,
  (IntArray.full color_pre n_pre colors )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ ((1 - (Znth x colors 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (1 - (Znth x colors 0) )) ”
.

Definition algoveri_bipartite_check_safety_wit_30 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (1 <= h)) (PreH15 : (h <= t)) (PreH16 : (t <= n_pre)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= ok)) (PreH20 : (ok <= 1)) (PreH21 : (0 <= row_ok)) (PreH22 : (row_ok <= 1)) (PreH23 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH24 : (0 <= y)) (PreH25 : (y < n_pre)) (PreH26 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH27 : (0 <= ((x * n_pre ) + y ))) (PreH28 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : (x <> y)) (PreH30 : (t < n_pre)) (PreH31 : (0 <= (Znth (x) (colors) (0)))) (PreH32 : ((Znth (x) (colors) (0)) <= 1)) (PreH33 : ((Znth (y) (colors) (0)) < 0)) (PreH34 : ((Znth (((x * n_pre ) + y )) (matrix) (0)) <> 0)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_bipartite_check_safety_wit_31 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (1 <= h)) (PreH15 : (h <= t)) (PreH16 : (t <= n_pre)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= ok)) (PreH20 : (ok <= 1)) (PreH21 : (0 <= row_ok)) (PreH22 : (row_ok <= 1)) (PreH23 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH24 : (0 <= y)) (PreH25 : (y < n_pre)) (PreH26 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH27 : (0 <= ((x * n_pre ) + y ))) (PreH28 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : (x <> y)) (PreH30 : (t < n_pre)) (PreH31 : (0 <= (Znth (x) (colors) (0)))) (PreH32 : ((Znth (x) (colors) (0)) <= 1)) (PreH33 : ((Znth (y) (colors) (0)) < 0)) (PreH34 : ((Znth (((x * n_pre ) + y )) (matrix) (0)) <> 0)) ,
  (IntArray.full q_pre (t + 1 ) (app (queue) ((cons (y) ((@nil Z))))) )
  **  (IntArray.undef_seg q_pre (t + 1 ) n_pre )
  **  (IntArray.full color_pre n_pre (replace_Znth (y) ((1 - (Znth x colors 0) )) (colors)) )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition algoveri_bipartite_check_safety_wit_32 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : ((Znth y colors 0) = (Znth x colors 0))) (PreH2 : ((Znth y colors 0) >= 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : ((n_pre * n_pre ) <= INT_MAX)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs n_pre us vs )) (PreH10 : (0 <= s)) (PreH11 : (s < n_pre)) (PreH12 : (0 <= base_ok)) (PreH13 : (base_ok <= 1)) (PreH14 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH15 : ((Znth (s) (base_colors) (0)) < 0)) (PreH16 : (1 <= h)) (PreH17 : (h <= t)) (PreH18 : (t <= n_pre)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= ok)) (PreH22 : (ok <= 1)) (PreH23 : (0 <= row_ok)) (PreH24 : (row_ok <= 1)) (PreH25 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH26 : (0 <= y)) (PreH27 : (y < n_pre)) (PreH28 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH29 : (0 <= ((x * n_pre ) + y ))) (PreH30 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH31 : ((Znth ((x * n_pre ) + y ) matrix 0) <> 0)) ,
  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_bipartite_check_safety_wit_33 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (1 <= h)) (PreH15 : (h <= t)) (PreH16 : (t <= n_pre)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= ok)) (PreH20 : (ok <= 1)) (PreH21 : (0 <= row_ok)) (PreH22 : (row_ok <= 1)) (PreH23 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH24 : (0 <= y)) (PreH25 : (y < n_pre)) (PreH26 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH27 : (0 <= ((x * n_pre ) + y ))) (PreH28 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : (x <> y)) (PreH30 : (t < n_pre)) (PreH31 : (0 <= (Znth (x) (colors) (0)))) (PreH32 : ((Znth (x) (colors) (0)) <= 1)) (PreH33 : ((Znth (y) (colors) (0)) < 0)) (PreH34 : ((Znth (((x * n_pre ) + y )) (matrix) (0)) <> 0)) ,
  (IntArray.full q_pre (t + 1 ) (app (queue) ((cons (y) ((@nil Z))))) )
  **  (IntArray.undef_seg q_pre (t + 1 ) n_pre )
  **  (IntArray.full color_pre n_pre (replace_Znth (y) ((1 - (Znth x colors 0) )) (colors)) )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> (t + 1 ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
|--
  “ ((y + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition algoveri_bipartite_check_safety_wit_34 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : ((Znth y colors 0) = (Znth x colors 0))) (PreH2 : ((Znth y colors 0) >= 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : ((n_pre * n_pre ) <= INT_MAX)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs n_pre us vs )) (PreH10 : (0 <= s)) (PreH11 : (s < n_pre)) (PreH12 : (0 <= base_ok)) (PreH13 : (base_ok <= 1)) (PreH14 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH15 : ((Znth (s) (base_colors) (0)) < 0)) (PreH16 : (1 <= h)) (PreH17 : (h <= t)) (PreH18 : (t <= n_pre)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= ok)) (PreH22 : (ok <= 1)) (PreH23 : (0 <= row_ok)) (PreH24 : (row_ok <= 1)) (PreH25 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH26 : (0 <= y)) (PreH27 : (y < n_pre)) (PreH28 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH29 : (0 <= ((x * n_pre ) + y ))) (PreH30 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH31 : ((Znth ((x * n_pre ) + y ) matrix 0) <> 0)) ,
  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ ((y + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition algoveri_bipartite_check_safety_wit_35 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : ((Znth y colors 0) <> (Znth x colors 0))) (PreH2 : ((Znth y colors 0) >= 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : ((n_pre * n_pre ) <= INT_MAX)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs n_pre us vs )) (PreH10 : (0 <= s)) (PreH11 : (s < n_pre)) (PreH12 : (0 <= base_ok)) (PreH13 : (base_ok <= 1)) (PreH14 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH15 : ((Znth (s) (base_colors) (0)) < 0)) (PreH16 : (1 <= h)) (PreH17 : (h <= t)) (PreH18 : (t <= n_pre)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= ok)) (PreH22 : (ok <= 1)) (PreH23 : (0 <= row_ok)) (PreH24 : (row_ok <= 1)) (PreH25 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH26 : (0 <= y)) (PreH27 : (y < n_pre)) (PreH28 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH29 : (0 <= ((x * n_pre ) + y ))) (PreH30 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH31 : ((Znth ((x * n_pre ) + y ) matrix 0) <> 0)) ,
  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ ((y + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition algoveri_bipartite_check_safety_wit_36 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (1 <= h)) (PreH15 : (h <= t)) (PreH16 : (t <= n_pre)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= ok)) (PreH20 : (ok <= 1)) (PreH21 : (0 <= row_ok)) (PreH22 : (row_ok <= 1)) (PreH23 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH24 : (0 <= y)) (PreH25 : (y < n_pre)) (PreH26 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH27 : (0 <= ((x * n_pre ) + y ))) (PreH28 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : ((Znth ((x * n_pre ) + y ) matrix 0) = 0)) ,
  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ ((y + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition algoveri_bipartite_check_safety_wit_37 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (done_colors: (@list Z)) (s: Z) (h: Z) (t: Z) (ok: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (0 <= h)) (PreH15 : (h <= t)) (PreH16 : (t <= n_pre)) (PreH17 : (0 <= ok)) (PreH18 : (ok <= 1)) (PreH19 : (OuterState n_pre us vs (s + 1 ) ok done_colors matrix )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre done_colors )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ ((s + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (s + 1 )) ”
.

Definition algoveri_bipartite_check_safety_wit_38 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (s: Z) (base_ok: Z) (base_colors: (@list Z)) (PreH1 : ((Znth s base_colors 0) >= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) ,
  (IntArray.full color_pre n_pre base_colors )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "u" ) )) # Ptr  |-> u_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "color" ) )) # Ptr  |-> color_pre)
  **  ((( &( "adj" ) )) # Ptr  |-> adj_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ok" ) )) # Int  |-> base_ok)
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ ((s + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (s + 1 )) ”
.

Definition algoveri_bipartite_check_entail_wit_1 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.undef_full color_pre n_pre )
  **  (IntArray.undef_full adj_pre (n_pre * n_pre ) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (n_pre * n_pre )) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre 0 (Zeros (0)) )
  **  (IntArray.undef_seg adj_pre 0 (n_pre * n_pre ) )
  **  (IntArray.undef_full color_pre n_pre )
  **  (IntArray.undef_full q_pre n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) ,
  TT && emp 
|--
  “ ((Zeros (0)) = (@nil Z)) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_1_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) ,
  ((Zeros (0)) = (@nil Z))
.

Definition algoveri_bipartite_check_entail_wit_2 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (PreH1 : (i < (n_pre * n_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n_pre * n_pre ))) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= INT_MAX)) (PreH13 : ((n_pre * n_pre ) <= INT_MAX)) (PreH14 : (0 <= m_pre)) (PreH15 : (m_pre <= INT_MAX)) (PreH16 : (m_pre = (Zlength (us)))) (PreH17 : (Inputs n_pre us vs )) ,
  (IntArray.full adj_pre (i + 1 ) (app ((Zeros (i))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg adj_pre (i + 1 ) (n_pre * n_pre ) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.undef_full color_pre n_pre )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre * n_pre )) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (i + 1 ) (Zeros ((i + 1 ))) )
  **  (IntArray.undef_seg adj_pre (i + 1 ) (n_pre * n_pre ) )
  **  (IntArray.undef_full color_pre n_pre )
  **  (IntArray.undef_full q_pre n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (PreH1 : (i < (n_pre * n_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n_pre * n_pre ))) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= INT_MAX)) (PreH13 : ((n_pre * n_pre ) <= INT_MAX)) (PreH14 : (0 <= m_pre)) (PreH15 : (m_pre <= INT_MAX)) (PreH16 : (m_pre = (Zlength (us)))) (PreH17 : (Inputs n_pre us vs )) ,
  TT && emp 
|--
  “ ((app ((Zeros (i))) ((cons (0) ((@nil Z))))) = (Zeros ((i + 1 )))) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_2_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (PreH1 : (i < (n_pre * n_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n_pre * n_pre ))) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= INT_MAX)) (PreH13 : ((n_pre * n_pre ) <= INT_MAX)) (PreH14 : (0 <= m_pre)) (PreH15 : (m_pre <= INT_MAX)) (PreH16 : (m_pre = (Zlength (us)))) (PreH17 : (Inputs n_pre us vs )) ,
  ((app ((Zeros (i))) ((cons (0) ((@nil Z))))) = (Zeros ((i + 1 ))))
.

Definition algoveri_bipartite_check_entail_wit_3 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (PreH1 : (i >= (n_pre * n_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n_pre * n_pre ))) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= INT_MAX)) (PreH13 : ((n_pre * n_pre ) <= INT_MAX)) (PreH14 : (0 <= m_pre)) (PreH15 : (m_pre <= INT_MAX)) (PreH16 : (m_pre = (Zlength (us)))) (PreH17 : (Inputs n_pre us vs )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre i (Zeros (i)) )
  **  (IntArray.undef_seg adj_pre i (n_pre * n_pre ) )
  **  (IntArray.undef_full color_pre n_pre )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (Zeros ((n_pre * n_pre ))) )
  **  (IntArray.undef_full color_pre n_pre )
  **  (IntArray.undef_full q_pre n_pre )
) \/
(
forall (adj_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (PreH1 : (i >= (n_pre * n_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n_pre * n_pre ))) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= INT_MAX)) (PreH13 : ((n_pre * n_pre ) <= INT_MAX)) (PreH14 : (0 <= m_pre)) (PreH15 : (m_pre <= INT_MAX)) (PreH16 : (m_pre = (Zlength (us)))) (PreH17 : (Inputs n_pre us vs )) ,
  (IntArray.full adj_pre i (Zeros (i)) )
|--
  (IntArray.full adj_pre (n_pre * n_pre ) (Zeros ((n_pre * n_pre ))) )
).

Definition algoveri_bipartite_check_entail_wit_3_split_goal_spatial := 
forall (adj_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (PreH1 : (i >= (n_pre * n_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n_pre * n_pre ))) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= INT_MAX)) (PreH13 : ((n_pre * n_pre ) <= INT_MAX)) (PreH14 : (0 <= m_pre)) (PreH15 : (m_pre <= INT_MAX)) (PreH16 : (m_pre = (Zlength (us)))) (PreH17 : (Inputs n_pre us vs )) ,
  (IntArray.full adj_pre i (Zeros (i)) )
|--
  (IntArray.full adj_pre (n_pre * n_pre ) (Zeros ((n_pre * n_pre ))) )
.

Definition algoveri_bipartite_check_entail_wit_4 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (Zeros ((n_pre * n_pre ))) )
  **  (IntArray.undef_full color_pre n_pre )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (Zeros ((n_pre * n_pre ))) )
  **  (IntArray.full color_pre 0 (Unseen (0)) )
  **  (IntArray.undef_seg color_pre 0 n_pre )
  **  (IntArray.undef_full q_pre n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) ,
  TT && emp 
|--
  “ ((Unseen (0)) = (@nil Z)) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_4_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) ,
  ((Unseen (0)) = (@nil Z))
.

Definition algoveri_bipartite_check_entail_wit_5 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= INT_MAX)) (PreH13 : ((n_pre * n_pre ) <= INT_MAX)) (PreH14 : (0 <= m_pre)) (PreH15 : (m_pre <= INT_MAX)) (PreH16 : (m_pre = (Zlength (us)))) (PreH17 : (Inputs n_pre us vs )) ,
  (IntArray.full color_pre (i + 1 ) (app ((Unseen (i))) ((cons ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg color_pre (i + 1 ) n_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (Zeros ((n_pre * n_pre ))) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (Zeros ((n_pre * n_pre ))) )
  **  (IntArray.full color_pre (i + 1 ) (Unseen ((i + 1 ))) )
  **  (IntArray.undef_seg color_pre (i + 1 ) n_pre )
  **  (IntArray.undef_full q_pre n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= INT_MAX)) (PreH13 : ((n_pre * n_pre ) <= INT_MAX)) (PreH14 : (0 <= m_pre)) (PreH15 : (m_pre <= INT_MAX)) (PreH16 : (m_pre = (Zlength (us)))) (PreH17 : (Inputs n_pre us vs )) ,
  TT && emp 
|--
  “ ((app ((Unseen (i))) ((cons ((-1)) ((@nil Z))))) = (Unseen ((i + 1 )))) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_5_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= INT_MAX)) (PreH13 : ((n_pre * n_pre ) <= INT_MAX)) (PreH14 : (0 <= m_pre)) (PreH15 : (m_pre <= INT_MAX)) (PreH16 : (m_pre = (Zlength (us)))) (PreH17 : (Inputs n_pre us vs )) ,
  ((app ((Unseen (i))) ((cons ((-1)) ((@nil Z))))) = (Unseen ((i + 1 ))))
.

Definition algoveri_bipartite_check_entail_wit_6 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= INT_MAX)) (PreH13 : ((n_pre * n_pre ) <= INT_MAX)) (PreH14 : (0 <= m_pre)) (PreH15 : (m_pre <= INT_MAX)) (PreH16 : (m_pre = (Zlength (us)))) (PreH17 : (Inputs n_pre us vs )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (Zeros ((n_pre * n_pre ))) )
  **  (IntArray.full color_pre i (Unseen (i)) )
  **  (IntArray.undef_seg color_pre i n_pre )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (Zeros ((n_pre * n_pre ))) )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
) \/
(
forall (color_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= INT_MAX)) (PreH13 : ((n_pre * n_pre ) <= INT_MAX)) (PreH14 : (0 <= m_pre)) (PreH15 : (m_pre <= INT_MAX)) (PreH16 : (m_pre = (Zlength (us)))) (PreH17 : (Inputs n_pre us vs )) ,
  (IntArray.full color_pre i (Unseen (i)) )
|--
  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
).

Definition algoveri_bipartite_check_entail_wit_6_split_goal_spatial := 
forall (color_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= INT_MAX)) (PreH13 : ((n_pre * n_pre ) <= INT_MAX)) (PreH14 : (0 <= m_pre)) (PreH15 : (m_pre <= INT_MAX)) (PreH16 : (m_pre = (Zlength (us)))) (PreH17 : (Inputs n_pre us vs )) ,
  (IntArray.full color_pre i (Unseen (i)) )
|--
  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
.

Definition algoveri_bipartite_check_entail_wit_7 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (Zeros ((n_pre * n_pre ))) )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  EX (matrix: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (MatrixBuilt n_pre us vs 0 matrix ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) ,
  TT && emp 
|--
  “ (MatrixBuilt n_pre us vs 0 (Zeros ((n_pre * n_pre ))) ) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_7_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) ,
  (MatrixBuilt n_pre us vs 0 (Zeros ((n_pre * n_pre ))) )
.

Definition algoveri_bipartite_check_entail_wit_8 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (matrix: (@list Z)) (PreH1 : (i < m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= m_pre)) (PreH11 : (MatrixBuilt n_pre us vs i matrix )) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= INT_MAX)) (PreH14 : ((n_pre * n_pre ) <= INT_MAX)) (PreH15 : (0 <= m_pre)) (PreH16 : (m_pre <= INT_MAX)) (PreH17 : (m_pre = (Zlength (us)))) (PreH18 : (Inputs n_pre us vs )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < m_pre) ” 
  &&  “ (MatrixBuilt n_pre us vs i matrix ) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (vs) (0)) < n_pre) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre )) ” 
  &&  “ (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) )) ” 
  &&  “ ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre )) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (matrix: (@list Z)) (PreH1 : (i < m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= m_pre)) (PreH11 : (MatrixBuilt n_pre us vs i matrix )) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= INT_MAX)) (PreH14 : ((n_pre * n_pre ) <= INT_MAX)) (PreH15 : (0 <= m_pre)) (PreH16 : (m_pre <= INT_MAX)) (PreH17 : (m_pre = (Zlength (us)))) (PreH18 : (Inputs n_pre us vs )) ,
  TT && emp 
|--
  “ ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre )) ” 
  &&  “ (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) )) ” 
  &&  “ ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre )) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((Znth (i) (vs) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_8_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (matrix: (@list Z)) (PreH1 : (i < m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= m_pre)) (PreH11 : (MatrixBuilt n_pre us vs i matrix )) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= INT_MAX)) (PreH14 : ((n_pre * n_pre ) <= INT_MAX)) (PreH15 : (0 <= m_pre)) (PreH16 : (m_pre <= INT_MAX)) (PreH17 : (m_pre = (Zlength (us)))) (PreH18 : (Inputs n_pre us vs )) ,
  ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre ))
.

Definition algoveri_bipartite_check_entail_wit_8_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (matrix: (@list Z)) (PreH1 : (i < m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= m_pre)) (PreH11 : (MatrixBuilt n_pre us vs i matrix )) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= INT_MAX)) (PreH14 : ((n_pre * n_pre ) <= INT_MAX)) (PreH15 : (0 <= m_pre)) (PreH16 : (m_pre <= INT_MAX)) (PreH17 : (m_pre = (Zlength (us)))) (PreH18 : (Inputs n_pre us vs )) ,
  (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ))
.

Definition algoveri_bipartite_check_entail_wit_8_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (matrix: (@list Z)) (PreH1 : (i < m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= m_pre)) (PreH11 : (MatrixBuilt n_pre us vs i matrix )) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= INT_MAX)) (PreH14 : ((n_pre * n_pre ) <= INT_MAX)) (PreH15 : (0 <= m_pre)) (PreH16 : (m_pre <= INT_MAX)) (PreH17 : (m_pre = (Zlength (us)))) (PreH18 : (Inputs n_pre us vs )) ,
  ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))
.

Definition algoveri_bipartite_check_entail_wit_8_split_goal_4 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (matrix: (@list Z)) (PreH1 : (i < m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= m_pre)) (PreH11 : (MatrixBuilt n_pre us vs i matrix )) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= INT_MAX)) (PreH14 : ((n_pre * n_pre ) <= INT_MAX)) (PreH15 : (0 <= m_pre)) (PreH16 : (m_pre <= INT_MAX)) (PreH17 : (m_pre = (Zlength (us)))) (PreH18 : (Inputs n_pre us vs )) ,
  (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))
.

Definition algoveri_bipartite_check_entail_wit_8_split_goal_5 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (matrix: (@list Z)) (PreH1 : (i < m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= m_pre)) (PreH11 : (MatrixBuilt n_pre us vs i matrix )) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= INT_MAX)) (PreH14 : ((n_pre * n_pre ) <= INT_MAX)) (PreH15 : (0 <= m_pre)) (PreH16 : (m_pre <= INT_MAX)) (PreH17 : (m_pre = (Zlength (us)))) (PreH18 : (Inputs n_pre us vs )) ,
  ((Znth (i) (vs) (0)) < n_pre)
.

Definition algoveri_bipartite_check_entail_wit_8_split_goal_6 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (matrix: (@list Z)) (PreH1 : (i < m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= m_pre)) (PreH11 : (MatrixBuilt n_pre us vs i matrix )) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= INT_MAX)) (PreH14 : ((n_pre * n_pre ) <= INT_MAX)) (PreH15 : (0 <= m_pre)) (PreH16 : (m_pre <= INT_MAX)) (PreH17 : (m_pre = (Zlength (us)))) (PreH18 : (Inputs n_pre us vs )) ,
  (0 <= (Znth (i) (vs) (0)))
.

Definition algoveri_bipartite_check_entail_wit_8_split_goal_7 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (matrix: (@list Z)) (PreH1 : (i < m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= m_pre)) (PreH11 : (MatrixBuilt n_pre us vs i matrix )) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= INT_MAX)) (PreH14 : ((n_pre * n_pre ) <= INT_MAX)) (PreH15 : (0 <= m_pre)) (PreH16 : (m_pre <= INT_MAX)) (PreH17 : (m_pre = (Zlength (us)))) (PreH18 : (Inputs n_pre us vs )) ,
  ((Znth (i) (us) (0)) < n_pre)
.

Definition algoveri_bipartite_check_entail_wit_8_split_goal_8 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (matrix: (@list Z)) (PreH1 : (i < m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= m_pre)) (PreH11 : (MatrixBuilt n_pre us vs i matrix )) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= INT_MAX)) (PreH14 : ((n_pre * n_pre ) <= INT_MAX)) (PreH15 : (0 <= m_pre)) (PreH16 : (m_pre <= INT_MAX)) (PreH17 : (m_pre = (Zlength (us)))) (PreH18 : (Inputs n_pre us vs )) ,
  (0 <= (Znth (i) (us) (0)))
.

Definition algoveri_bipartite_check_entail_wit_9 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= i)) (PreH9 : (i < m_pre)) (PreH10 : (MatrixBuilt n_pre us vs i matrix )) (PreH11 : (0 <= (Znth (i) (us) (0)))) (PreH12 : ((Znth (i) (us) (0)) < n_pre)) (PreH13 : (0 <= (Znth (i) (vs) (0)))) (PreH14 : ((Znth (i) (vs) (0)) < n_pre)) (PreH15 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH16 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH17 : (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ))) (PreH18 : ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre ))) ,
  (IntArray.full adj_pre (n_pre * n_pre ) (replace_Znth ((((Znth i us 0) * n_pre ) + (Znth i vs 0) )) (1) (matrix)) )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < m_pre) ” 
  &&  “ (MatrixBuilt n_pre us vs i matrix ) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (vs) (0)) < n_pre) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre )) ” 
  &&  “ (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) )) ” 
  &&  “ ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre )) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (replace_Znth ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) (1) (matrix)) )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
.

Definition algoveri_bipartite_check_entail_wit_10 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix_2: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= i)) (PreH9 : (i < m_pre)) (PreH10 : (MatrixBuilt n_pre us vs i matrix_2 )) (PreH11 : (0 <= (Znth (i) (us) (0)))) (PreH12 : ((Znth (i) (us) (0)) < n_pre)) (PreH13 : (0 <= (Znth (i) (vs) (0)))) (PreH14 : ((Znth (i) (vs) (0)) < n_pre)) (PreH15 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH16 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH17 : (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ))) (PreH18 : ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre ))) ,
  (IntArray.full adj_pre (n_pre * n_pre ) (replace_Znth ((((Znth i vs 0) * n_pre ) + (Znth i us 0) )) (1) ((replace_Znth ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) (1) (matrix_2)))) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  EX (matrix: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= m_pre) ” 
  &&  “ (MatrixBuilt n_pre us vs (i + 1 ) matrix ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix_2: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= i)) (PreH9 : (i < m_pre)) (PreH10 : (MatrixBuilt n_pre us vs i matrix_2 )) (PreH11 : (0 <= (Znth (i) (us) (0)))) (PreH12 : ((Znth (i) (us) (0)) < n_pre)) (PreH13 : (0 <= (Znth (i) (vs) (0)))) (PreH14 : ((Znth (i) (vs) (0)) < n_pre)) (PreH15 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH16 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH17 : (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ))) (PreH18 : ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre ))) ,
  TT && emp 
|--
  “ (MatrixBuilt n_pre us vs (i + 1 ) (replace_Znth ((((Znth i vs 0) * n_pre ) + (Znth i us 0) )) (1) ((replace_Znth ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) (1) (matrix_2)))) ) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_10_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix_2: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= i)) (PreH9 : (i < m_pre)) (PreH10 : (MatrixBuilt n_pre us vs i matrix_2 )) (PreH11 : (0 <= (Znth (i) (us) (0)))) (PreH12 : ((Znth (i) (us) (0)) < n_pre)) (PreH13 : (0 <= (Znth (i) (vs) (0)))) (PreH14 : ((Znth (i) (vs) (0)) < n_pre)) (PreH15 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH16 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH17 : (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ))) (PreH18 : ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre ))) ,
  (MatrixBuilt n_pre us vs (i + 1 ) (replace_Znth ((((Znth i vs 0) * n_pre ) + (Znth i us 0) )) (1) ((replace_Znth ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) (1) (matrix_2)))) )
.

Definition algoveri_bipartite_check_entail_wit_11 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix_2: (@list Z)) (i: Z) (PreH1 : (i >= m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= m_pre)) (PreH11 : (MatrixBuilt n_pre us vs i matrix_2 )) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= INT_MAX)) (PreH14 : ((n_pre * n_pre ) <= INT_MAX)) (PreH15 : (0 <= m_pre)) (PreH16 : (m_pre <= INT_MAX)) (PreH17 : (m_pre = (Zlength (us)))) (PreH18 : (Inputs n_pre us vs )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix_2 )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  EX (matrix: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (MatrixBuilt n_pre us vs m_pre matrix ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix_2: (@list Z)) (i: Z) (PreH1 : (i >= m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= m_pre)) (PreH11 : (MatrixBuilt n_pre us vs i matrix_2 )) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= INT_MAX)) (PreH14 : ((n_pre * n_pre ) <= INT_MAX)) (PreH15 : (0 <= m_pre)) (PreH16 : (m_pre <= INT_MAX)) (PreH17 : (m_pre = (Zlength (us)))) (PreH18 : (Inputs n_pre us vs )) ,
  TT && emp 
|--
  “ (MatrixBuilt n_pre us vs m_pre matrix_2 ) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_11_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix_2: (@list Z)) (i: Z) (PreH1 : (i >= m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= m_pre)) (PreH11 : (MatrixBuilt n_pre us vs i matrix_2 )) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= INT_MAX)) (PreH14 : ((n_pre * n_pre ) <= INT_MAX)) (PreH15 : (0 <= m_pre)) (PreH16 : (m_pre <= INT_MAX)) (PreH17 : (m_pre = (Zlength (us)))) (PreH18 : (Inputs n_pre us vs )) ,
  (MatrixBuilt n_pre us vs m_pre matrix_2 )
.

Definition algoveri_bipartite_check_entail_wit_12 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (MatrixBuilt n_pre us vs m_pre matrix )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  EX (colors: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (OuterState n_pre us vs 0 1 colors matrix ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (MatrixBuilt n_pre us vs m_pre matrix ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.undef_full q_pre n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (MatrixBuilt n_pre us vs m_pre matrix )) ,
  TT && emp 
|--
  “ (OuterState n_pre us vs 0 1 (Unseen (n_pre)) matrix ) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_12_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (MatrixBuilt n_pre us vs m_pre matrix )) ,
  (OuterState n_pre us vs 0 1 (Unseen (n_pre)) matrix )
.

Definition algoveri_bipartite_check_entail_wit_13 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (colors: (@list Z)) (ok: Z) (s: Z) (PreH1 : (s < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s <= n_pre)) (PreH11 : (0 <= ok)) (PreH12 : (ok <= 1)) (PreH13 : (OuterState n_pre us vs s ok colors matrix )) (PreH14 : (0 <= n_pre)) (PreH15 : (n_pre <= INT_MAX)) (PreH16 : ((n_pre * n_pre ) <= INT_MAX)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs n_pre us vs )) (PreH21 : (MatrixBuilt n_pre us vs m_pre matrix )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.undef_full q_pre n_pre )
|--
  EX (base_colors: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s ok base_colors matrix ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre base_colors )
  **  (IntArray.undef_full q_pre n_pre )
.

Definition algoveri_bipartite_check_entail_wit_14 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (s: Z) (base_ok: Z) (base_colors: (@list Z)) (PreH1 : ((Znth s base_colors 0) < 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) ,
  (IntArray.full color_pre n_pre base_colors )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre base_colors )
  **  (IntArray.full q_pre 0 EmptyInts )
  **  (IntArray.undef_seg q_pre 0 n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (s: Z) (base_ok: Z) (base_colors: (@list Z)) (PreH1 : ((Znth s base_colors 0) < 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) ,
  TT && emp 
|--
  “ (EmptyInts = (@nil Z)) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_14_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (s: Z) (base_ok: Z) (base_colors: (@list Z)) (PreH1 : ((Znth s base_colors 0) < 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) ,
  (EmptyInts = (@nil Z))
.

Definition algoveri_bipartite_check_entail_wit_15 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s: Z) (h: Z) (t: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (h = 0)) (PreH15 : (t = 0)) ,
  (IntArray.full color_pre n_pre (replace_Znth (s) (0) (base_colors)) )
  **  (IntArray.full q_pre (0 + 1 ) (app (EmptyInts) ((cons (s) ((@nil Z))))) )
  **  (IntArray.undef_seg q_pre (0 + 1 ) n_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
|--
  EX (queue: (@list Z))  (colors: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (LoopState n_pre us vs s base_ok base_colors h base_ok queue colors matrix ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (h = 0) ” 
  &&  “ (t = 0) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full q_pre (t + 1 ) queue )
  **  (IntArray.undef_seg q_pre (t + 1 ) n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s: Z) (h: Z) (t: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (h = 0)) (PreH15 : (t = 0)) ,
  TT && emp 
|--
  “ (LoopState n_pre us vs s base_ok base_colors 0 base_ok (app (EmptyInts) ((cons (s) ((@nil Z))))) (replace_Znth (s) (0) (base_colors)) matrix ) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_15_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s: Z) (h: Z) (t: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (h = 0)) (PreH15 : (t = 0)) ,
  (LoopState n_pre us vs s base_ok base_colors 0 base_ok (app (EmptyInts) ((cons (s) ((@nil Z))))) (replace_Znth (s) (0) (base_colors)) matrix )
.

Definition algoveri_bipartite_check_entail_wit_16 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s_2: Z) (h_2: Z) (t_2: Z) (queue: (@list Z)) (colors: (@list Z)) (ok: Z) (t: Z) (h: Z) (s: Z) (PreH1 : (h < t)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH14 : ((Znth (s) (base_colors) (0)) < 0)) (PreH15 : (0 <= h)) (PreH16 : (h <= t)) (PreH17 : (t <= n_pre)) (PreH18 : (0 <= ok)) (PreH19 : (ok <= 1)) (PreH20 : (LoopState n_pre us vs s base_ok base_colors h ok queue colors matrix )) (PreH21 : (0 <= n_pre)) (PreH22 : (n_pre <= INT_MAX)) (PreH23 : ((n_pre * n_pre ) <= INT_MAX)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre us vs )) (PreH28 : (0 <= s_2)) (PreH29 : (s_2 < n_pre)) (PreH30 : (0 <= base_ok)) (PreH31 : (base_ok <= 1)) (PreH32 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH33 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH34 : (h_2 = 0)) (PreH35 : (t_2 = 0)) ,
  (IntArray.full q_pre t queue )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  EX (row_queue: (@list Z))  (row_colors: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= (h + 1 )) ” 
  &&  “ ((h + 1 ) <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= (Znth h queue 0)) ” 
  &&  “ ((Znth h queue 0) < n_pre) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors (h + 1 ) (Znth h queue 0) 0 ok row_queue row_colors matrix ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre row_colors )
  **  (IntArray.full q_pre t row_queue )
  **  (IntArray.undef_seg q_pre t n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s_2: Z) (h_2: Z) (t_2: Z) (queue: (@list Z)) (colors: (@list Z)) (ok: Z) (t: Z) (h: Z) (s: Z) (PreH1 : (h < t)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH14 : ((Znth (s) (base_colors) (0)) < 0)) (PreH15 : (0 <= h)) (PreH16 : (h <= t)) (PreH17 : (t <= n_pre)) (PreH18 : (0 <= ok)) (PreH19 : (ok <= 1)) (PreH20 : (LoopState n_pre us vs s base_ok base_colors h ok queue colors matrix )) (PreH21 : (0 <= n_pre)) (PreH22 : (n_pre <= INT_MAX)) (PreH23 : ((n_pre * n_pre ) <= INT_MAX)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre us vs )) (PreH28 : (0 <= s_2)) (PreH29 : (s_2 < n_pre)) (PreH30 : (0 <= base_ok)) (PreH31 : (base_ok <= 1)) (PreH32 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH33 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH34 : (h_2 = 0)) (PreH35 : (t_2 = 0)) ,
  TT && emp 
|--
  “ (RowState n_pre us vs s base_ok base_colors (h + 1 ) (Znth h queue 0) 0 ok queue colors matrix ) ” 
  &&  “ ((Znth h queue 0) < n_pre) ” 
  &&  “ (0 <= (Znth h queue 0)) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_16_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s_2: Z) (h_2: Z) (t_2: Z) (queue: (@list Z)) (colors: (@list Z)) (ok: Z) (t: Z) (h: Z) (s: Z) (PreH1 : (h < t)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH14 : ((Znth (s) (base_colors) (0)) < 0)) (PreH15 : (0 <= h)) (PreH16 : (h <= t)) (PreH17 : (t <= n_pre)) (PreH18 : (0 <= ok)) (PreH19 : (ok <= 1)) (PreH20 : (LoopState n_pre us vs s base_ok base_colors h ok queue colors matrix )) (PreH21 : (0 <= n_pre)) (PreH22 : (n_pre <= INT_MAX)) (PreH23 : ((n_pre * n_pre ) <= INT_MAX)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre us vs )) (PreH28 : (0 <= s_2)) (PreH29 : (s_2 < n_pre)) (PreH30 : (0 <= base_ok)) (PreH31 : (base_ok <= 1)) (PreH32 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH33 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH34 : (h_2 = 0)) (PreH35 : (t_2 = 0)) ,
  (RowState n_pre us vs s base_ok base_colors (h + 1 ) (Znth h queue 0) 0 ok queue colors matrix )
.

Definition algoveri_bipartite_check_entail_wit_16_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s_2: Z) (h_2: Z) (t_2: Z) (queue: (@list Z)) (colors: (@list Z)) (ok: Z) (t: Z) (h: Z) (s: Z) (PreH1 : (h < t)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH14 : ((Znth (s) (base_colors) (0)) < 0)) (PreH15 : (0 <= h)) (PreH16 : (h <= t)) (PreH17 : (t <= n_pre)) (PreH18 : (0 <= ok)) (PreH19 : (ok <= 1)) (PreH20 : (LoopState n_pre us vs s base_ok base_colors h ok queue colors matrix )) (PreH21 : (0 <= n_pre)) (PreH22 : (n_pre <= INT_MAX)) (PreH23 : ((n_pre * n_pre ) <= INT_MAX)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre us vs )) (PreH28 : (0 <= s_2)) (PreH29 : (s_2 < n_pre)) (PreH30 : (0 <= base_ok)) (PreH31 : (base_ok <= 1)) (PreH32 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH33 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH34 : (h_2 = 0)) (PreH35 : (t_2 = 0)) ,
  ((Znth h queue 0) < n_pre)
.

Definition algoveri_bipartite_check_entail_wit_16_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s_2: Z) (h_2: Z) (t_2: Z) (queue: (@list Z)) (colors: (@list Z)) (ok: Z) (t: Z) (h: Z) (s: Z) (PreH1 : (h < t)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH14 : ((Znth (s) (base_colors) (0)) < 0)) (PreH15 : (0 <= h)) (PreH16 : (h <= t)) (PreH17 : (t <= n_pre)) (PreH18 : (0 <= ok)) (PreH19 : (ok <= 1)) (PreH20 : (LoopState n_pre us vs s base_ok base_colors h ok queue colors matrix )) (PreH21 : (0 <= n_pre)) (PreH22 : (n_pre <= INT_MAX)) (PreH23 : ((n_pre * n_pre ) <= INT_MAX)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre us vs )) (PreH28 : (0 <= s_2)) (PreH29 : (s_2 < n_pre)) (PreH30 : (0 <= base_ok)) (PreH31 : (base_ok <= 1)) (PreH32 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH33 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH34 : (h_2 = 0)) (PreH35 : (t_2 = 0)) ,
  (0 <= (Znth h queue 0))
.

Definition algoveri_bipartite_check_entail_wit_17 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (1 <= h)) (PreH15 : (h <= t)) (PreH16 : (t <= n_pre)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= row_ok)) (PreH20 : (row_ok <= 1)) (PreH21 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre row_colors )
  **  (IntArray.full q_pre t row_queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  EX (queue: (@list Z))  (colors: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h) ” 
  &&  “ (h <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= row_ok) ” 
  &&  “ (row_ok <= 1) ” 
  &&  “ (0 <= row_ok) ” 
  &&  “ (row_ok <= 1) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x 0 row_ok queue colors matrix ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h) ” 
  &&  “ (h <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= row_ok) ” 
  &&  “ (row_ok <= 1) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
.

Definition algoveri_bipartite_check_entail_wit_18 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s_2: Z) (h_2: Z) (t_2: Z) (x_2: Z) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (y: Z) (ok: Z) (x: Z) (t: Z) (h: Z) (s: Z) (queue: (@list Z)) (colors: (@list Z)) (PreH1 : (y < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH14 : ((Znth (s) (base_colors) (0)) < 0)) (PreH15 : (1 <= h)) (PreH16 : (h <= t)) (PreH17 : (t <= n_pre)) (PreH18 : (0 <= x)) (PreH19 : (x < n_pre)) (PreH20 : (0 <= ok)) (PreH21 : (ok <= 1)) (PreH22 : (0 <= row_ok)) (PreH23 : (row_ok <= 1)) (PreH24 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH25 : (0 <= y)) (PreH26 : (y <= n_pre)) (PreH27 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH28 : (0 <= n_pre)) (PreH29 : (n_pre <= INT_MAX)) (PreH30 : ((n_pre * n_pre ) <= INT_MAX)) (PreH31 : (0 <= m_pre)) (PreH32 : (m_pre <= INT_MAX)) (PreH33 : (m_pre = (Zlength (us)))) (PreH34 : (Inputs n_pre us vs )) (PreH35 : (0 <= s_2)) (PreH36 : (s_2 < n_pre)) (PreH37 : (0 <= base_ok)) (PreH38 : (base_ok <= 1)) (PreH39 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH40 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH41 : (1 <= h_2)) (PreH42 : (h_2 <= t_2)) (PreH43 : (t_2 <= n_pre)) (PreH44 : (0 <= x_2)) (PreH45 : (x_2 < n_pre)) (PreH46 : (0 <= row_ok)) (PreH47 : (row_ok <= 1)) (PreH48 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 0 row_ok row_queue row_colors matrix )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h) ” 
  &&  “ (h <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= row_ok) ” 
  &&  “ (row_ok <= 1) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix ) ” 
  &&  “ (0 <= ((x * n_pre ) + y )) ” 
  &&  “ (((x * n_pre ) + y ) < (n_pre * n_pre )) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s_2: Z) (h_2: Z) (t_2: Z) (x_2: Z) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (y: Z) (ok: Z) (x: Z) (t: Z) (h: Z) (s: Z) (queue: (@list Z)) (colors: (@list Z)) (PreH1 : (y < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH14 : ((Znth (s) (base_colors) (0)) < 0)) (PreH15 : (1 <= h)) (PreH16 : (h <= t)) (PreH17 : (t <= n_pre)) (PreH18 : (0 <= x)) (PreH19 : (x < n_pre)) (PreH20 : (0 <= ok)) (PreH21 : (ok <= 1)) (PreH22 : (0 <= row_ok)) (PreH23 : (row_ok <= 1)) (PreH24 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH25 : (0 <= y)) (PreH26 : (y <= n_pre)) (PreH27 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH28 : (0 <= n_pre)) (PreH29 : (n_pre <= INT_MAX)) (PreH30 : ((n_pre * n_pre ) <= INT_MAX)) (PreH31 : (0 <= m_pre)) (PreH32 : (m_pre <= INT_MAX)) (PreH33 : (m_pre = (Zlength (us)))) (PreH34 : (Inputs n_pre us vs )) (PreH35 : (0 <= s_2)) (PreH36 : (s_2 < n_pre)) (PreH37 : (0 <= base_ok)) (PreH38 : (base_ok <= 1)) (PreH39 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH40 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH41 : (1 <= h_2)) (PreH42 : (h_2 <= t_2)) (PreH43 : (t_2 <= n_pre)) (PreH44 : (0 <= x_2)) (PreH45 : (x_2 < n_pre)) (PreH46 : (0 <= row_ok)) (PreH47 : (row_ok <= 1)) (PreH48 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 0 row_ok row_queue row_colors matrix )) ,
  TT && emp 
|--
  “ (((x * n_pre ) + y ) < (n_pre * n_pre )) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_18_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s_2: Z) (h_2: Z) (t_2: Z) (x_2: Z) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (y: Z) (ok: Z) (x: Z) (t: Z) (h: Z) (s: Z) (queue: (@list Z)) (colors: (@list Z)) (PreH1 : (y < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH14 : ((Znth (s) (base_colors) (0)) < 0)) (PreH15 : (1 <= h)) (PreH16 : (h <= t)) (PreH17 : (t <= n_pre)) (PreH18 : (0 <= x)) (PreH19 : (x < n_pre)) (PreH20 : (0 <= ok)) (PreH21 : (ok <= 1)) (PreH22 : (0 <= row_ok)) (PreH23 : (row_ok <= 1)) (PreH24 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH25 : (0 <= y)) (PreH26 : (y <= n_pre)) (PreH27 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH28 : (0 <= n_pre)) (PreH29 : (n_pre <= INT_MAX)) (PreH30 : ((n_pre * n_pre ) <= INT_MAX)) (PreH31 : (0 <= m_pre)) (PreH32 : (m_pre <= INT_MAX)) (PreH33 : (m_pre = (Zlength (us)))) (PreH34 : (Inputs n_pre us vs )) (PreH35 : (0 <= s_2)) (PreH36 : (s_2 < n_pre)) (PreH37 : (0 <= base_ok)) (PreH38 : (base_ok <= 1)) (PreH39 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH40 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH41 : (1 <= h_2)) (PreH42 : (h_2 <= t_2)) (PreH43 : (t_2 <= n_pre)) (PreH44 : (0 <= x_2)) (PreH45 : (x_2 < n_pre)) (PreH46 : (0 <= row_ok)) (PreH47 : (row_ok <= 1)) (PreH48 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 0 row_ok row_queue row_colors matrix )) ,
  (((x * n_pre ) + y ) < (n_pre * n_pre ))
.

Definition algoveri_bipartite_check_entail_wit_19 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : ((Znth y colors 0) < 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH14 : ((Znth (s) (base_colors) (0)) < 0)) (PreH15 : (1 <= h)) (PreH16 : (h <= t)) (PreH17 : (t <= n_pre)) (PreH18 : (0 <= x)) (PreH19 : (x < n_pre)) (PreH20 : (0 <= ok)) (PreH21 : (ok <= 1)) (PreH22 : (0 <= row_ok)) (PreH23 : (row_ok <= 1)) (PreH24 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH28 : (0 <= ((x * n_pre ) + y ))) (PreH29 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH30 : ((Znth ((x * n_pre ) + y ) matrix 0) <> 0)) ,
  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h) ” 
  &&  “ (h <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= row_ok) ” 
  &&  “ (row_ok <= 1) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix ) ” 
  &&  “ (0 <= ((x * n_pre ) + y )) ” 
  &&  “ (((x * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ (x <> y) ” 
  &&  “ (t < n_pre) ” 
  &&  “ (0 <= (Znth (x) (colors) (0))) ” 
  &&  “ ((Znth (x) (colors) (0)) <= 1) ” 
  &&  “ ((Znth (y) (colors) (0)) < 0) ” 
  &&  “ ((Znth (((x * n_pre ) + y )) (matrix) (0)) <> 0) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : ((Znth y colors 0) < 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH14 : ((Znth (s) (base_colors) (0)) < 0)) (PreH15 : (1 <= h)) (PreH16 : (h <= t)) (PreH17 : (t <= n_pre)) (PreH18 : (0 <= x)) (PreH19 : (x < n_pre)) (PreH20 : (0 <= ok)) (PreH21 : (ok <= 1)) (PreH22 : (0 <= row_ok)) (PreH23 : (row_ok <= 1)) (PreH24 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH28 : (0 <= ((x * n_pre ) + y ))) (PreH29 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH30 : ((Znth ((x * n_pre ) + y ) matrix 0) <> 0)) ,
  TT && emp 
|--
  “ ((Znth (x) (colors) (0)) <= 1) ” 
  &&  “ (0 <= (Znth (x) (colors) (0))) ” 
  &&  “ (t < n_pre) ” 
  &&  “ (x <> y) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_19_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : ((Znth y colors 0) < 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH14 : ((Znth (s) (base_colors) (0)) < 0)) (PreH15 : (1 <= h)) (PreH16 : (h <= t)) (PreH17 : (t <= n_pre)) (PreH18 : (0 <= x)) (PreH19 : (x < n_pre)) (PreH20 : (0 <= ok)) (PreH21 : (ok <= 1)) (PreH22 : (0 <= row_ok)) (PreH23 : (row_ok <= 1)) (PreH24 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH28 : (0 <= ((x * n_pre ) + y ))) (PreH29 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH30 : ((Znth ((x * n_pre ) + y ) matrix 0) <> 0)) ,
  ((Znth (x) (colors) (0)) <= 1)
.

Definition algoveri_bipartite_check_entail_wit_19_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : ((Znth y colors 0) < 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH14 : ((Znth (s) (base_colors) (0)) < 0)) (PreH15 : (1 <= h)) (PreH16 : (h <= t)) (PreH17 : (t <= n_pre)) (PreH18 : (0 <= x)) (PreH19 : (x < n_pre)) (PreH20 : (0 <= ok)) (PreH21 : (ok <= 1)) (PreH22 : (0 <= row_ok)) (PreH23 : (row_ok <= 1)) (PreH24 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH28 : (0 <= ((x * n_pre ) + y ))) (PreH29 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH30 : ((Znth ((x * n_pre ) + y ) matrix 0) <> 0)) ,
  (0 <= (Znth (x) (colors) (0)))
.

Definition algoveri_bipartite_check_entail_wit_19_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : ((Znth y colors 0) < 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH14 : ((Znth (s) (base_colors) (0)) < 0)) (PreH15 : (1 <= h)) (PreH16 : (h <= t)) (PreH17 : (t <= n_pre)) (PreH18 : (0 <= x)) (PreH19 : (x < n_pre)) (PreH20 : (0 <= ok)) (PreH21 : (ok <= 1)) (PreH22 : (0 <= row_ok)) (PreH23 : (row_ok <= 1)) (PreH24 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH28 : (0 <= ((x * n_pre ) + y ))) (PreH29 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH30 : ((Znth ((x * n_pre ) + y ) matrix 0) <> 0)) ,
  (t < n_pre)
.

Definition algoveri_bipartite_check_entail_wit_19_split_goal_4 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : ((Znth y colors 0) < 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH14 : ((Znth (s) (base_colors) (0)) < 0)) (PreH15 : (1 <= h)) (PreH16 : (h <= t)) (PreH17 : (t <= n_pre)) (PreH18 : (0 <= x)) (PreH19 : (x < n_pre)) (PreH20 : (0 <= ok)) (PreH21 : (ok <= 1)) (PreH22 : (0 <= row_ok)) (PreH23 : (row_ok <= 1)) (PreH24 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH28 : (0 <= ((x * n_pre ) + y ))) (PreH29 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH30 : ((Znth ((x * n_pre ) + y ) matrix 0) <> 0)) ,
  (x <> y)
.

Definition algoveri_bipartite_check_entail_wit_20_1 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue_2: (@list Z)) (colors_2: (@list Z)) (s_2: Z) (h_2: Z) (t_2: Z) (x_2: Z) (ok: Z) (y: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s_2)) (PreH9 : (s_2 < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH13 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH14 : (1 <= h_2)) (PreH15 : (h_2 <= t_2)) (PreH16 : (t_2 <= n_pre)) (PreH17 : (0 <= x_2)) (PreH18 : (x_2 < n_pre)) (PreH19 : (0 <= ok)) (PreH20 : (ok <= 1)) (PreH21 : (0 <= row_ok)) (PreH22 : (row_ok <= 1)) (PreH23 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 0 row_ok row_queue row_colors matrix )) (PreH24 : (0 <= y)) (PreH25 : (y < n_pre)) (PreH26 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 y ok queue_2 colors_2 matrix )) (PreH27 : (0 <= ((x_2 * n_pre ) + y ))) (PreH28 : (((x_2 * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : (x_2 <> y)) (PreH30 : (t_2 < n_pre)) (PreH31 : (0 <= (Znth (x_2) (colors_2) (0)))) (PreH32 : ((Znth (x_2) (colors_2) (0)) <= 1)) (PreH33 : ((Znth (y) (colors_2) (0)) < 0)) (PreH34 : ((Znth (((x_2 * n_pre ) + y )) (matrix) (0)) <> 0)) ,
  (IntArray.full q_pre (t_2 + 1 ) (app (queue_2) ((cons (y) ((@nil Z))))) )
  **  (IntArray.undef_seg q_pre (t_2 + 1 ) n_pre )
  **  (IntArray.full color_pre n_pre (replace_Znth (y) ((1 - (Znth x_2 colors_2 0) )) (colors_2)) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
|--
  EX (queue: (@list Z))  (colors: (@list Z))  (x: Z)  (t: Z)  (h: Z)  (s: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s_2) ” 
  &&  “ (s_2 < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s_2 base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s_2) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h_2) ” 
  &&  “ (h_2 <= (t_2 + 1 )) ” 
  &&  “ ((t_2 + 1 ) <= n_pre) ” 
  &&  “ (0 <= x_2) ” 
  &&  “ (x_2 < n_pre) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= row_ok) ” 
  &&  “ (row_ok <= 1) ” 
  &&  “ (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 0 row_ok row_queue row_colors matrix ) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) <= n_pre) ” 
  &&  “ (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 (y + 1 ) ok queue colors matrix ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h) ” 
  &&  “ (h <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= row_ok) ” 
  &&  “ (row_ok <= 1) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full q_pre (t_2 + 1 ) queue )
  **  (IntArray.undef_seg q_pre (t_2 + 1 ) n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue_2: (@list Z)) (colors_2: (@list Z)) (s_2: Z) (h_2: Z) (t_2: Z) (x_2: Z) (ok: Z) (y: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s_2)) (PreH9 : (s_2 < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH13 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH14 : (1 <= h_2)) (PreH15 : (h_2 <= t_2)) (PreH16 : (t_2 <= n_pre)) (PreH17 : (0 <= x_2)) (PreH18 : (x_2 < n_pre)) (PreH19 : (0 <= ok)) (PreH20 : (ok <= 1)) (PreH21 : (0 <= row_ok)) (PreH22 : (row_ok <= 1)) (PreH23 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 0 row_ok row_queue row_colors matrix )) (PreH24 : (0 <= y)) (PreH25 : (y < n_pre)) (PreH26 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 y ok queue_2 colors_2 matrix )) (PreH27 : (0 <= ((x_2 * n_pre ) + y ))) (PreH28 : (((x_2 * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : (x_2 <> y)) (PreH30 : (t_2 < n_pre)) (PreH31 : (0 <= (Znth (x_2) (colors_2) (0)))) (PreH32 : ((Znth (x_2) (colors_2) (0)) <= 1)) (PreH33 : ((Znth (y) (colors_2) (0)) < 0)) (PreH34 : ((Znth (((x_2 * n_pre ) + y )) (matrix) (0)) <> 0)) ,
  TT && emp 
|--
  EX (x: Z)  (t: Z)  (h: Z)  (s: Z) ,
  “ (h_2 <= (t_2 + 1 )) ” 
  &&  “ ((t_2 + 1 ) <= n_pre) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) <= n_pre) ” 
  &&  “ (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 (y + 1 ) ok (app (queue_2) ((cons (y) ((@nil Z))))) (replace_Znth (y) ((1 - (Znth x_2 colors_2 0) )) (colors_2)) matrix ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h) ” 
  &&  “ (h <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix ) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_20_2 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue_2: (@list Z)) (colors_2: (@list Z)) (s_2: Z) (h_2: Z) (t_2: Z) (x_2: Z) (ok: Z) (y: Z) (PreH1 : ((Znth y colors_2 0) = (Znth x_2 colors_2 0))) (PreH2 : ((Znth y colors_2 0) >= 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : ((n_pre * n_pre ) <= INT_MAX)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs n_pre us vs )) (PreH10 : (0 <= s_2)) (PreH11 : (s_2 < n_pre)) (PreH12 : (0 <= base_ok)) (PreH13 : (base_ok <= 1)) (PreH14 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH15 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH16 : (1 <= h_2)) (PreH17 : (h_2 <= t_2)) (PreH18 : (t_2 <= n_pre)) (PreH19 : (0 <= x_2)) (PreH20 : (x_2 < n_pre)) (PreH21 : (0 <= ok)) (PreH22 : (ok <= 1)) (PreH23 : (0 <= row_ok)) (PreH24 : (row_ok <= 1)) (PreH25 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 0 row_ok row_queue row_colors matrix )) (PreH26 : (0 <= y)) (PreH27 : (y < n_pre)) (PreH28 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 y ok queue_2 colors_2 matrix )) (PreH29 : (0 <= ((x_2 * n_pre ) + y ))) (PreH30 : (((x_2 * n_pre ) + y ) < (n_pre * n_pre ))) (PreH31 : ((Znth ((x_2 * n_pre ) + y ) matrix 0) <> 0)) ,
  (IntArray.full color_pre n_pre colors_2 )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full q_pre t_2 queue_2 )
  **  (IntArray.undef_seg q_pre t_2 n_pre )
|--
  EX (queue: (@list Z))  (colors: (@list Z))  (x: Z)  (t: Z)  (h: Z)  (s: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s_2) ” 
  &&  “ (s_2 < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s_2 base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s_2) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h_2) ” 
  &&  “ (h_2 <= t_2) ” 
  &&  “ (t_2 <= n_pre) ” 
  &&  “ (0 <= x_2) ” 
  &&  “ (x_2 < n_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= row_ok) ” 
  &&  “ (row_ok <= 1) ” 
  &&  “ (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 0 row_ok row_queue row_colors matrix ) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) <= n_pre) ” 
  &&  “ (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 (y + 1 ) 0 queue colors matrix ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h) ” 
  &&  “ (h <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= row_ok) ” 
  &&  “ (row_ok <= 1) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full q_pre t_2 queue )
  **  (IntArray.undef_seg q_pre t_2 n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue_2: (@list Z)) (colors_2: (@list Z)) (s_2: Z) (h_2: Z) (t_2: Z) (x_2: Z) (ok: Z) (y: Z) (PreH1 : ((Znth y colors_2 0) = (Znth x_2 colors_2 0))) (PreH2 : ((Znth y colors_2 0) >= 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : ((n_pre * n_pre ) <= INT_MAX)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs n_pre us vs )) (PreH10 : (0 <= s_2)) (PreH11 : (s_2 < n_pre)) (PreH12 : (0 <= base_ok)) (PreH13 : (base_ok <= 1)) (PreH14 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH15 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH16 : (1 <= h_2)) (PreH17 : (h_2 <= t_2)) (PreH18 : (t_2 <= n_pre)) (PreH19 : (0 <= x_2)) (PreH20 : (x_2 < n_pre)) (PreH21 : (0 <= ok)) (PreH22 : (ok <= 1)) (PreH23 : (0 <= row_ok)) (PreH24 : (row_ok <= 1)) (PreH25 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 0 row_ok row_queue row_colors matrix )) (PreH26 : (0 <= y)) (PreH27 : (y < n_pre)) (PreH28 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 y ok queue_2 colors_2 matrix )) (PreH29 : (0 <= ((x_2 * n_pre ) + y ))) (PreH30 : (((x_2 * n_pre ) + y ) < (n_pre * n_pre ))) (PreH31 : ((Znth ((x_2 * n_pre ) + y ) matrix 0) <> 0)) ,
  TT && emp 
|--
  EX (x: Z)  (t: Z)  (h: Z)  (s: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) <= n_pre) ” 
  &&  “ (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 (y + 1 ) 0 queue_2 colors_2 matrix ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h) ” 
  &&  “ (h <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix ) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_20_3 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue_2: (@list Z)) (colors_2: (@list Z)) (s_2: Z) (h_2: Z) (t_2: Z) (x_2: Z) (ok: Z) (y: Z) (PreH1 : ((Znth y colors_2 0) <> (Znth x_2 colors_2 0))) (PreH2 : ((Znth y colors_2 0) >= 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : ((n_pre * n_pre ) <= INT_MAX)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs n_pre us vs )) (PreH10 : (0 <= s_2)) (PreH11 : (s_2 < n_pre)) (PreH12 : (0 <= base_ok)) (PreH13 : (base_ok <= 1)) (PreH14 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH15 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH16 : (1 <= h_2)) (PreH17 : (h_2 <= t_2)) (PreH18 : (t_2 <= n_pre)) (PreH19 : (0 <= x_2)) (PreH20 : (x_2 < n_pre)) (PreH21 : (0 <= ok)) (PreH22 : (ok <= 1)) (PreH23 : (0 <= row_ok)) (PreH24 : (row_ok <= 1)) (PreH25 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 0 row_ok row_queue row_colors matrix )) (PreH26 : (0 <= y)) (PreH27 : (y < n_pre)) (PreH28 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 y ok queue_2 colors_2 matrix )) (PreH29 : (0 <= ((x_2 * n_pre ) + y ))) (PreH30 : (((x_2 * n_pre ) + y ) < (n_pre * n_pre ))) (PreH31 : ((Znth ((x_2 * n_pre ) + y ) matrix 0) <> 0)) ,
  (IntArray.full color_pre n_pre colors_2 )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full q_pre t_2 queue_2 )
  **  (IntArray.undef_seg q_pre t_2 n_pre )
|--
  EX (queue: (@list Z))  (colors: (@list Z))  (x: Z)  (t: Z)  (h: Z)  (s: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s_2) ” 
  &&  “ (s_2 < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s_2 base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s_2) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h_2) ” 
  &&  “ (h_2 <= t_2) ” 
  &&  “ (t_2 <= n_pre) ” 
  &&  “ (0 <= x_2) ” 
  &&  “ (x_2 < n_pre) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= row_ok) ” 
  &&  “ (row_ok <= 1) ” 
  &&  “ (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 0 row_ok row_queue row_colors matrix ) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) <= n_pre) ” 
  &&  “ (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 (y + 1 ) ok queue colors matrix ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h) ” 
  &&  “ (h <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= row_ok) ” 
  &&  “ (row_ok <= 1) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full q_pre t_2 queue )
  **  (IntArray.undef_seg q_pre t_2 n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue_2: (@list Z)) (colors_2: (@list Z)) (s_2: Z) (h_2: Z) (t_2: Z) (x_2: Z) (ok: Z) (y: Z) (PreH1 : ((Znth y colors_2 0) <> (Znth x_2 colors_2 0))) (PreH2 : ((Znth y colors_2 0) >= 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : ((n_pre * n_pre ) <= INT_MAX)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= INT_MAX)) (PreH8 : (m_pre = (Zlength (us)))) (PreH9 : (Inputs n_pre us vs )) (PreH10 : (0 <= s_2)) (PreH11 : (s_2 < n_pre)) (PreH12 : (0 <= base_ok)) (PreH13 : (base_ok <= 1)) (PreH14 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH15 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH16 : (1 <= h_2)) (PreH17 : (h_2 <= t_2)) (PreH18 : (t_2 <= n_pre)) (PreH19 : (0 <= x_2)) (PreH20 : (x_2 < n_pre)) (PreH21 : (0 <= ok)) (PreH22 : (ok <= 1)) (PreH23 : (0 <= row_ok)) (PreH24 : (row_ok <= 1)) (PreH25 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 0 row_ok row_queue row_colors matrix )) (PreH26 : (0 <= y)) (PreH27 : (y < n_pre)) (PreH28 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 y ok queue_2 colors_2 matrix )) (PreH29 : (0 <= ((x_2 * n_pre ) + y ))) (PreH30 : (((x_2 * n_pre ) + y ) < (n_pre * n_pre ))) (PreH31 : ((Znth ((x_2 * n_pre ) + y ) matrix 0) <> 0)) ,
  TT && emp 
|--
  EX (x: Z)  (t: Z)  (h: Z)  (s: Z) ,
  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) <= n_pre) ” 
  &&  “ (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 (y + 1 ) ok queue_2 colors_2 matrix ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h) ” 
  &&  “ (h <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix ) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_20_4 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue_2: (@list Z)) (colors_2: (@list Z)) (s_2: Z) (h_2: Z) (t_2: Z) (x_2: Z) (ok: Z) (y: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s_2)) (PreH9 : (s_2 < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH13 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH14 : (1 <= h_2)) (PreH15 : (h_2 <= t_2)) (PreH16 : (t_2 <= n_pre)) (PreH17 : (0 <= x_2)) (PreH18 : (x_2 < n_pre)) (PreH19 : (0 <= ok)) (PreH20 : (ok <= 1)) (PreH21 : (0 <= row_ok)) (PreH22 : (row_ok <= 1)) (PreH23 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 0 row_ok row_queue row_colors matrix )) (PreH24 : (0 <= y)) (PreH25 : (y < n_pre)) (PreH26 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 y ok queue_2 colors_2 matrix )) (PreH27 : (0 <= ((x_2 * n_pre ) + y ))) (PreH28 : (((x_2 * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : ((Znth ((x_2 * n_pre ) + y ) matrix 0) = 0)) ,
  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full color_pre n_pre colors_2 )
  **  (IntArray.full q_pre t_2 queue_2 )
  **  (IntArray.undef_seg q_pre t_2 n_pre )
|--
  EX (queue: (@list Z))  (colors: (@list Z))  (x: Z)  (t: Z)  (h: Z)  (s: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s_2) ” 
  &&  “ (s_2 < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s_2 base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s_2) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h_2) ” 
  &&  “ (h_2 <= t_2) ” 
  &&  “ (t_2 <= n_pre) ” 
  &&  “ (0 <= x_2) ” 
  &&  “ (x_2 < n_pre) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= row_ok) ” 
  &&  “ (row_ok <= 1) ” 
  &&  “ (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 0 row_ok row_queue row_colors matrix ) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) <= n_pre) ” 
  &&  “ (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 (y + 1 ) ok queue colors matrix ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h) ” 
  &&  “ (h <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= row_ok) ” 
  &&  “ (row_ok <= 1) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full q_pre t_2 queue )
  **  (IntArray.undef_seg q_pre t_2 n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue_2: (@list Z)) (colors_2: (@list Z)) (s_2: Z) (h_2: Z) (t_2: Z) (x_2: Z) (ok: Z) (y: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s_2)) (PreH9 : (s_2 < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH13 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH14 : (1 <= h_2)) (PreH15 : (h_2 <= t_2)) (PreH16 : (t_2 <= n_pre)) (PreH17 : (0 <= x_2)) (PreH18 : (x_2 < n_pre)) (PreH19 : (0 <= ok)) (PreH20 : (ok <= 1)) (PreH21 : (0 <= row_ok)) (PreH22 : (row_ok <= 1)) (PreH23 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 0 row_ok row_queue row_colors matrix )) (PreH24 : (0 <= y)) (PreH25 : (y < n_pre)) (PreH26 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 y ok queue_2 colors_2 matrix )) (PreH27 : (0 <= ((x_2 * n_pre ) + y ))) (PreH28 : (((x_2 * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : ((Znth ((x_2 * n_pre ) + y ) matrix 0) = 0)) ,
  TT && emp 
|--
  EX (x: Z)  (t: Z)  (h: Z)  (s: Z) ,
  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) <= n_pre) ” 
  &&  “ (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 (y + 1 ) ok queue_2 colors_2 matrix ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h) ” 
  &&  “ (h <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix ) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_21 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s_3: Z) (h_3: Z) (t_3: Z) (x: Z) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue_2: (@list Z)) (colors_2: (@list Z)) (y: Z) (ok: Z) (x_2: Z) (t_2: Z) (h_2: Z) (s_2: Z) (PreH1 : (y >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s_2)) (PreH10 : (s_2 < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH14 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH15 : (1 <= h_2)) (PreH16 : (h_2 <= t_2)) (PreH17 : (t_2 <= n_pre)) (PreH18 : (0 <= x_2)) (PreH19 : (x_2 < n_pre)) (PreH20 : (0 <= ok)) (PreH21 : (ok <= 1)) (PreH22 : (0 <= row_ok)) (PreH23 : (row_ok <= 1)) (PreH24 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 0 row_ok row_queue row_colors matrix )) (PreH25 : (0 <= y)) (PreH26 : (y <= n_pre)) (PreH27 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 y ok queue_2 colors_2 matrix )) (PreH28 : (0 <= n_pre)) (PreH29 : (n_pre <= INT_MAX)) (PreH30 : ((n_pre * n_pre ) <= INT_MAX)) (PreH31 : (0 <= m_pre)) (PreH32 : (m_pre <= INT_MAX)) (PreH33 : (m_pre = (Zlength (us)))) (PreH34 : (Inputs n_pre us vs )) (PreH35 : (0 <= s_3)) (PreH36 : (s_3 < n_pre)) (PreH37 : (0 <= base_ok)) (PreH38 : (base_ok <= 1)) (PreH39 : (OuterState n_pre us vs s_3 base_ok base_colors matrix )) (PreH40 : ((Znth (s_3) (base_colors) (0)) < 0)) (PreH41 : (1 <= h_3)) (PreH42 : (h_3 <= t_3)) (PreH43 : (t_3 <= n_pre)) (PreH44 : (0 <= x)) (PreH45 : (x < n_pre)) (PreH46 : (0 <= row_ok)) (PreH47 : (row_ok <= 1)) (PreH48 : (RowState n_pre us vs s_3 base_ok base_colors h_3 x 0 row_ok row_queue row_colors matrix )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors_2 )
  **  (IntArray.full q_pre t_2 queue_2 )
  **  (IntArray.undef_seg q_pre t_2 n_pre )
|--
  EX (queue: (@list Z))  (colors: (@list Z))  (s: Z)  (h: Z)  (t: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s_2) ” 
  &&  “ (s_2 < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s_2 base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s_2) (base_colors) (0)) < 0) ” 
  &&  “ (0 <= h_2) ” 
  &&  “ (h_2 <= t_2) ” 
  &&  “ (t_2 <= n_pre) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (LoopState n_pre us vs s_2 base_ok base_colors h_2 ok queue colors matrix ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (h = 0) ” 
  &&  “ (t = 0) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full q_pre t_2 queue )
  **  (IntArray.undef_seg q_pre t_2 n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s_3: Z) (h_3: Z) (t_3: Z) (x: Z) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue_2: (@list Z)) (colors_2: (@list Z)) (y: Z) (ok: Z) (x_2: Z) (t_2: Z) (h_2: Z) (s_2: Z) (PreH1 : (y >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s_2)) (PreH10 : (s_2 < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH14 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH15 : (1 <= h_2)) (PreH16 : (h_2 <= t_2)) (PreH17 : (t_2 <= n_pre)) (PreH18 : (0 <= x_2)) (PreH19 : (x_2 < n_pre)) (PreH20 : (0 <= ok)) (PreH21 : (ok <= 1)) (PreH22 : (0 <= row_ok)) (PreH23 : (row_ok <= 1)) (PreH24 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 0 row_ok row_queue row_colors matrix )) (PreH25 : (0 <= y)) (PreH26 : (y <= n_pre)) (PreH27 : (RowState n_pre us vs s_2 base_ok base_colors h_2 x_2 y ok queue_2 colors_2 matrix )) (PreH28 : (0 <= n_pre)) (PreH29 : (n_pre <= INT_MAX)) (PreH30 : ((n_pre * n_pre ) <= INT_MAX)) (PreH31 : (0 <= m_pre)) (PreH32 : (m_pre <= INT_MAX)) (PreH33 : (m_pre = (Zlength (us)))) (PreH34 : (Inputs n_pre us vs )) (PreH35 : (0 <= s_3)) (PreH36 : (s_3 < n_pre)) (PreH37 : (0 <= base_ok)) (PreH38 : (base_ok <= 1)) (PreH39 : (OuterState n_pre us vs s_3 base_ok base_colors matrix )) (PreH40 : ((Znth (s_3) (base_colors) (0)) < 0)) (PreH41 : (1 <= h_3)) (PreH42 : (h_3 <= t_3)) (PreH43 : (t_3 <= n_pre)) (PreH44 : (0 <= x)) (PreH45 : (x < n_pre)) (PreH46 : (0 <= row_ok)) (PreH47 : (row_ok <= 1)) (PreH48 : (RowState n_pre us vs s_3 base_ok base_colors h_3 x 0 row_ok row_queue row_colors matrix )) ,
  TT && emp 
|--
  EX (s: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= (Zlength (us))) ” 
  &&  “ ((Zlength (us)) <= INT_MAX) ” 
  &&  “ ((Zlength (us)) = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (0 <= h_2) ” 
  &&  “ (LoopState n_pre us vs s_2 base_ok base_colors h_2 ok queue_2 colors_2 matrix ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= (Zlength (us))) ” 
  &&  “ ((Zlength (us)) <= INT_MAX) ” 
  &&  “ ((Zlength (us)) = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_22 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s_2: Z) (h_2: Z) (t_2: Z) (queue: (@list Z)) (colors: (@list Z)) (ok: Z) (t: Z) (h: Z) (s: Z) (PreH1 : (h >= t)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH14 : ((Znth (s) (base_colors) (0)) < 0)) (PreH15 : (0 <= h)) (PreH16 : (h <= t)) (PreH17 : (t <= n_pre)) (PreH18 : (0 <= ok)) (PreH19 : (ok <= 1)) (PreH20 : (LoopState n_pre us vs s base_ok base_colors h ok queue colors matrix )) (PreH21 : (0 <= n_pre)) (PreH22 : (n_pre <= INT_MAX)) (PreH23 : ((n_pre * n_pre ) <= INT_MAX)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre us vs )) (PreH28 : (0 <= s_2)) (PreH29 : (s_2 < n_pre)) (PreH30 : (0 <= base_ok)) (PreH31 : (base_ok <= 1)) (PreH32 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH33 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH34 : (h_2 = 0)) (PreH35 : (t_2 = 0)) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  EX (done_colors: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (OuterState n_pre us vs (s + 1 ) ok done_colors matrix ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre done_colors )
  **  (IntArray.undef_full q_pre n_pre )
) \/
(
forall (q_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s_2: Z) (h_2: Z) (t_2: Z) (queue: (@list Z)) (colors: (@list Z)) (ok: Z) (t: Z) (h: Z) (s: Z) (PreH1 : (h >= t)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH14 : ((Znth (s) (base_colors) (0)) < 0)) (PreH15 : (0 <= h)) (PreH16 : (h <= t)) (PreH17 : (t <= n_pre)) (PreH18 : (0 <= ok)) (PreH19 : (ok <= 1)) (PreH20 : (LoopState n_pre us vs s base_ok base_colors h ok queue colors matrix )) (PreH21 : (0 <= n_pre)) (PreH22 : (n_pre <= INT_MAX)) (PreH23 : ((n_pre * n_pre ) <= INT_MAX)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre us vs )) (PreH28 : (0 <= s_2)) (PreH29 : (s_2 < n_pre)) (PreH30 : (0 <= base_ok)) (PreH31 : (base_ok <= 1)) (PreH32 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH33 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH34 : (h_2 = 0)) (PreH35 : (t_2 = 0)) ,
  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ (OuterState n_pre us vs (s + 1 ) ok colors matrix ) ”
  &&  (IntArray.undef_full q_pre n_pre )
).

Definition algoveri_bipartite_check_entail_wit_22_split_goal_1 := 
forall (q_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s_2: Z) (h_2: Z) (t_2: Z) (queue: (@list Z)) (colors: (@list Z)) (ok: Z) (t: Z) (h: Z) (s: Z) (PreH1 : (h >= t)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH14 : ((Znth (s) (base_colors) (0)) < 0)) (PreH15 : (0 <= h)) (PreH16 : (h <= t)) (PreH17 : (t <= n_pre)) (PreH18 : (0 <= ok)) (PreH19 : (ok <= 1)) (PreH20 : (LoopState n_pre us vs s base_ok base_colors h ok queue colors matrix )) (PreH21 : (0 <= n_pre)) (PreH22 : (n_pre <= INT_MAX)) (PreH23 : ((n_pre * n_pre ) <= INT_MAX)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre us vs )) (PreH28 : (0 <= s_2)) (PreH29 : (s_2 < n_pre)) (PreH30 : (0 <= base_ok)) (PreH31 : (base_ok <= 1)) (PreH32 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH33 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH34 : (h_2 = 0)) (PreH35 : (t_2 = 0)) ,
  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ (OuterState n_pre us vs (s + 1 ) ok colors matrix ) ”
.

Definition algoveri_bipartite_check_entail_wit_22_split_goal_spatial := 
forall (q_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s_2: Z) (h_2: Z) (t_2: Z) (queue: (@list Z)) (colors: (@list Z)) (ok: Z) (t: Z) (h: Z) (s: Z) (PreH1 : (h >= t)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH14 : ((Znth (s) (base_colors) (0)) < 0)) (PreH15 : (0 <= h)) (PreH16 : (h <= t)) (PreH17 : (t <= n_pre)) (PreH18 : (0 <= ok)) (PreH19 : (ok <= 1)) (PreH20 : (LoopState n_pre us vs s base_ok base_colors h ok queue colors matrix )) (PreH21 : (0 <= n_pre)) (PreH22 : (n_pre <= INT_MAX)) (PreH23 : ((n_pre * n_pre ) <= INT_MAX)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre us vs )) (PreH28 : (0 <= s_2)) (PreH29 : (s_2 < n_pre)) (PreH30 : (0 <= base_ok)) (PreH31 : (base_ok <= 1)) (PreH32 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH33 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH34 : (h_2 = 0)) (PreH35 : (t_2 = 0)) ,
  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  (IntArray.undef_full q_pre n_pre )
.

Definition algoveri_bipartite_check_entail_wit_23_1 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (done_colors: (@list Z)) (s: Z) (h: Z) (t: Z) (ok: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (0 <= h)) (PreH15 : (h <= t)) (PreH16 : (t <= n_pre)) (PreH17 : (0 <= ok)) (PreH18 : (ok <= 1)) (PreH19 : (OuterState n_pre us vs (s + 1 ) ok done_colors matrix )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre done_colors )
  **  (IntArray.undef_full q_pre n_pre )
|--
  EX (colors: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= (s + 1 )) ” 
  &&  “ ((s + 1 ) <= n_pre) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (OuterState n_pre us vs (s + 1 ) ok colors matrix ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (MatrixBuilt n_pre us vs m_pre matrix ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.undef_full q_pre n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (done_colors: (@list Z)) (s: Z) (h: Z) (t: Z) (ok: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (0 <= h)) (PreH15 : (h <= t)) (PreH16 : (t <= n_pre)) (PreH17 : (0 <= ok)) (PreH18 : (ok <= 1)) (PreH19 : (OuterState n_pre us vs (s + 1 ) ok done_colors matrix )) ,
  TT && emp 
|--
  “ (MatrixBuilt n_pre us vs m_pre matrix ) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_23_1_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (done_colors: (@list Z)) (s: Z) (h: Z) (t: Z) (ok: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (0 <= h)) (PreH15 : (h <= t)) (PreH16 : (t <= n_pre)) (PreH17 : (0 <= ok)) (PreH18 : (ok <= 1)) (PreH19 : (OuterState n_pre us vs (s + 1 ) ok done_colors matrix )) ,
  (MatrixBuilt n_pre us vs m_pre matrix )
.

Definition algoveri_bipartite_check_entail_wit_23_2 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (s: Z) (base_ok: Z) (base_colors: (@list Z)) (PreH1 : ((Znth s base_colors 0) >= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) ,
  (IntArray.full color_pre n_pre base_colors )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.undef_full q_pre n_pre )
|--
  EX (colors: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= (s + 1 )) ” 
  &&  “ ((s + 1 ) <= n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs (s + 1 ) base_ok colors matrix ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (MatrixBuilt n_pre us vs m_pre matrix ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.undef_full q_pre n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (s: Z) (base_ok: Z) (base_colors: (@list Z)) (PreH1 : ((Znth s base_colors 0) >= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) ,
  TT && emp 
|--
  “ (MatrixBuilt n_pre us vs m_pre matrix ) ” 
  &&  “ (OuterState n_pre us vs (s + 1 ) base_ok base_colors matrix ) ”
  &&  emp
).

Definition algoveri_bipartite_check_entail_wit_23_2_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (s: Z) (base_ok: Z) (base_colors: (@list Z)) (PreH1 : ((Znth s base_colors 0) >= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) ,
  (MatrixBuilt n_pre us vs m_pre matrix )
.

Definition algoveri_bipartite_check_entail_wit_23_2_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (s: Z) (base_ok: Z) (base_colors: (@list Z)) (PreH1 : ((Znth s base_colors 0) >= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) ,
  (OuterState n_pre us vs (s + 1 ) base_ok base_colors matrix )
.

Definition algoveri_bipartite_check_return_wit_1 := 
(
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix_2: (@list Z)) (colors_2: (@list Z)) (ok: Z) (s: Z) (PreH1 : (s >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s <= n_pre)) (PreH11 : (0 <= ok)) (PreH12 : (ok <= 1)) (PreH13 : (OuterState n_pre us vs s ok colors_2 matrix_2 )) (PreH14 : (0 <= n_pre)) (PreH15 : (n_pre <= INT_MAX)) (PreH16 : ((n_pre * n_pre ) <= INT_MAX)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs n_pre us vs )) (PreH21 : (MatrixBuilt n_pre us vs m_pre matrix_2 )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix_2 )
  **  (IntArray.full color_pre n_pre colors_2 )
  **  (IntArray.undef_full q_pre n_pre )
|--
  EX (matrix: (@list Z))  (colors: (@list Z)) ,
  “ (BipartiteAnswer n_pre us vs colors ok ) ”
  &&  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.undef_full q_pre n_pre )
) \/
(
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix_2: (@list Z)) (colors_2: (@list Z)) (ok: Z) (s: Z) (PreH1 : (s >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s <= n_pre)) (PreH11 : (0 <= ok)) (PreH12 : (ok <= 1)) (PreH13 : (OuterState n_pre us vs s ok colors_2 matrix_2 )) (PreH14 : (0 <= n_pre)) (PreH15 : (n_pre <= INT_MAX)) (PreH16 : ((n_pre * n_pre ) <= INT_MAX)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs n_pre us vs )) (PreH21 : (MatrixBuilt n_pre us vs m_pre matrix_2 )) ,
  TT && emp 
|--
  “ (BipartiteAnswer n_pre us vs colors_2 ok ) ”
  &&  emp
).

Definition algoveri_bipartite_check_return_wit_1_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix_2: (@list Z)) (colors_2: (@list Z)) (ok: Z) (s: Z) (PreH1 : (s >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s <= n_pre)) (PreH11 : (0 <= ok)) (PreH12 : (ok <= 1)) (PreH13 : (OuterState n_pre us vs s ok colors_2 matrix_2 )) (PreH14 : (0 <= n_pre)) (PreH15 : (n_pre <= INT_MAX)) (PreH16 : ((n_pre * n_pre ) <= INT_MAX)) (PreH17 : (0 <= m_pre)) (PreH18 : (m_pre <= INT_MAX)) (PreH19 : (m_pre = (Zlength (us)))) (PreH20 : (Inputs n_pre us vs )) (PreH21 : (MatrixBuilt n_pre us vs m_pre matrix_2 )) ,
  (BipartiteAnswer n_pre us vs colors_2 ok )
.

Definition algoveri_bipartite_check_partial_solve_wit_1 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (PreH1 : (i < (n_pre * n_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n_pre * n_pre ))) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= INT_MAX)) (PreH13 : ((n_pre * n_pre ) <= INT_MAX)) (PreH14 : (0 <= m_pre)) (PreH15 : (m_pre <= INT_MAX)) (PreH16 : (m_pre = (Zlength (us)))) (PreH17 : (Inputs n_pre us vs )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre i (Zeros (i)) )
  **  (IntArray.undef_seg adj_pre i (n_pre * n_pre ) )
  **  (IntArray.undef_full color_pre n_pre )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (i < (n_pre * n_pre )) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n_pre * n_pre )) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ”
  &&  (((adj_pre + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg adj_pre (i + 1 ) (n_pre * n_pre ) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre i (Zeros (i)) )
  **  (IntArray.undef_full color_pre n_pre )
  **  (IntArray.undef_full q_pre n_pre )
.

Definition algoveri_bipartite_check_partial_solve_wit_2 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= INT_MAX)) (PreH13 : ((n_pre * n_pre ) <= INT_MAX)) (PreH14 : (0 <= m_pre)) (PreH15 : (m_pre <= INT_MAX)) (PreH16 : (m_pre = (Zlength (us)))) (PreH17 : (Inputs n_pre us vs )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (Zeros ((n_pre * n_pre ))) )
  **  (IntArray.full color_pre i (Unseen (i)) )
  **  (IntArray.undef_seg color_pre i n_pre )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ”
  &&  (((color_pre + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg color_pre (i + 1 ) n_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (Zeros ((n_pre * n_pre ))) )
  **  (IntArray.full color_pre i (Unseen (i)) )
  **  (IntArray.undef_full q_pre n_pre )
.

Definition algoveri_bipartite_check_partial_solve_wit_3 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= i)) (PreH9 : (i < m_pre)) (PreH10 : (MatrixBuilt n_pre us vs i matrix )) (PreH11 : (0 <= (Znth (i) (us) (0)))) (PreH12 : ((Znth (i) (us) (0)) < n_pre)) (PreH13 : (0 <= (Znth (i) (vs) (0)))) (PreH14 : ((Znth (i) (vs) (0)) < n_pre)) (PreH15 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH16 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH17 : (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ))) (PreH18 : ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre ))) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < m_pre) ” 
  &&  “ (MatrixBuilt n_pre us vs i matrix ) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (vs) (0)) < n_pre) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre )) ” 
  &&  “ (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) )) ” 
  &&  “ ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre )) ”
  &&  (((u_pre + (i * sizeof(INT)))) # Int  |-> (Znth i us 0))
  **  (IntArray.missing_i u_pre i 0 m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
.

Definition algoveri_bipartite_check_partial_solve_wit_4 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= i)) (PreH9 : (i < m_pre)) (PreH10 : (MatrixBuilt n_pre us vs i matrix )) (PreH11 : (0 <= (Znth (i) (us) (0)))) (PreH12 : ((Znth (i) (us) (0)) < n_pre)) (PreH13 : (0 <= (Znth (i) (vs) (0)))) (PreH14 : ((Znth (i) (vs) (0)) < n_pre)) (PreH15 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH16 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH17 : (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ))) (PreH18 : ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre ))) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < m_pre) ” 
  &&  “ (MatrixBuilt n_pre us vs i matrix ) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (vs) (0)) < n_pre) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre )) ” 
  &&  “ (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) )) ” 
  &&  “ ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre )) ”
  &&  (((v_pre + (i * sizeof(INT)))) # Int  |-> (Znth i vs 0))
  **  (IntArray.missing_i v_pre i 0 m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
.

Definition algoveri_bipartite_check_partial_solve_wit_5 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= i)) (PreH9 : (i < m_pre)) (PreH10 : (MatrixBuilt n_pre us vs i matrix )) (PreH11 : (0 <= (Znth (i) (us) (0)))) (PreH12 : ((Znth (i) (us) (0)) < n_pre)) (PreH13 : (0 <= (Znth (i) (vs) (0)))) (PreH14 : ((Znth (i) (vs) (0)) < n_pre)) (PreH15 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH16 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH17 : (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ))) (PreH18 : ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre ))) ,
  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < m_pre) ” 
  &&  “ (MatrixBuilt n_pre us vs i matrix ) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (vs) (0)) < n_pre) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre )) ” 
  &&  “ (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) )) ” 
  &&  “ ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre )) ”
  &&  (((adj_pre + ((((Znth i us 0) * n_pre ) + (Znth i vs 0) ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i adj_pre (((Znth i us 0) * n_pre ) + (Znth i vs 0) ) 0 (n_pre * n_pre ) matrix )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
.

Definition algoveri_bipartite_check_partial_solve_wit_6 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= i)) (PreH9 : (i < m_pre)) (PreH10 : (MatrixBuilt n_pre us vs i matrix )) (PreH11 : (0 <= (Znth (i) (us) (0)))) (PreH12 : ((Znth (i) (us) (0)) < n_pre)) (PreH13 : (0 <= (Znth (i) (vs) (0)))) (PreH14 : ((Znth (i) (vs) (0)) < n_pre)) (PreH15 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH16 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH17 : (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ))) (PreH18 : ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre ))) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (replace_Znth ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) (1) (matrix)) )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < m_pre) ” 
  &&  “ (MatrixBuilt n_pre us vs i matrix ) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (vs) (0)) < n_pre) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre )) ” 
  &&  “ (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) )) ” 
  &&  “ ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre )) ”
  &&  (((v_pre + (i * sizeof(INT)))) # Int  |-> (Znth i vs 0))
  **  (IntArray.missing_i v_pre i 0 m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (replace_Znth ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) (1) (matrix)) )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
.

Definition algoveri_bipartite_check_partial_solve_wit_7 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= i)) (PreH9 : (i < m_pre)) (PreH10 : (MatrixBuilt n_pre us vs i matrix )) (PreH11 : (0 <= (Znth (i) (us) (0)))) (PreH12 : ((Znth (i) (us) (0)) < n_pre)) (PreH13 : (0 <= (Znth (i) (vs) (0)))) (PreH14 : ((Znth (i) (vs) (0)) < n_pre)) (PreH15 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH16 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH17 : (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ))) (PreH18 : ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre ))) ,
  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (replace_Znth ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) (1) (matrix)) )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < m_pre) ” 
  &&  “ (MatrixBuilt n_pre us vs i matrix ) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (vs) (0)) < n_pre) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre )) ” 
  &&  “ (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) )) ” 
  &&  “ ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre )) ”
  &&  (((u_pre + (i * sizeof(INT)))) # Int  |-> (Znth i us 0))
  **  (IntArray.missing_i u_pre i 0 m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (replace_Znth ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) (1) (matrix)) )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
.

Definition algoveri_bipartite_check_partial_solve_wit_8 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= i)) (PreH9 : (i < m_pre)) (PreH10 : (MatrixBuilt n_pre us vs i matrix )) (PreH11 : (0 <= (Znth (i) (us) (0)))) (PreH12 : ((Znth (i) (us) (0)) < n_pre)) (PreH13 : (0 <= (Znth (i) (vs) (0)))) (PreH14 : ((Znth (i) (vs) (0)) < n_pre)) (PreH15 : (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ))) (PreH16 : ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre ))) (PreH17 : (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ))) (PreH18 : ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre ))) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) (replace_Znth ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) (1) (matrix)) )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < m_pre) ” 
  &&  “ (MatrixBuilt n_pre us vs i matrix ) ” 
  &&  “ (0 <= (Znth (i) (us) (0))) ” 
  &&  “ ((Znth (i) (us) (0)) < n_pre) ” 
  &&  “ (0 <= (Znth (i) (vs) (0))) ” 
  &&  “ ((Znth (i) (vs) (0)) < n_pre) ” 
  &&  “ (0 <= (((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) ” 
  &&  “ ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) ) < (n_pre * n_pre )) ” 
  &&  “ (0 <= (((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) )) ” 
  &&  “ ((((Znth (i) (vs) (0)) * n_pre ) + (Znth (i) (us) (0)) ) < (n_pre * n_pre )) ”
  &&  (((adj_pre + ((((Znth i vs 0) * n_pre ) + (Znth i us 0) ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i adj_pre (((Znth i vs 0) * n_pre ) + (Znth i us 0) ) 0 (n_pre * n_pre ) (replace_Znth ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) (1) (matrix)) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full color_pre n_pre (Unseen (n_pre)) )
  **  (IntArray.undef_full q_pre n_pre )
.

Definition algoveri_bipartite_check_partial_solve_wit_9 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (s: Z) (base_ok: Z) (base_colors: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre base_colors )
  **  (IntArray.undef_full q_pre n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ”
  &&  (((color_pre + (s * sizeof(INT)))) # Int  |-> (Znth s base_colors 0))
  **  (IntArray.missing_i color_pre s 0 n_pre base_colors )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.undef_full q_pre n_pre )
.

Definition algoveri_bipartite_check_partial_solve_wit_10 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s: Z) (h: Z) (t: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (h = 0)) (PreH15 : (t = 0)) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre base_colors )
  **  (IntArray.full q_pre 0 EmptyInts )
  **  (IntArray.undef_seg q_pre 0 n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (h = 0) ” 
  &&  “ (t = 0) ”
  &&  (((q_pre + (t * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i q_pre t 0 n_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre base_colors )
  **  (IntArray.full q_pre 0 EmptyInts )
.

Definition algoveri_bipartite_check_partial_solve_wit_11 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s: Z) (h: Z) (t: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (h = 0)) (PreH15 : (t = 0)) ,
  (IntArray.full q_pre (0 + 1 ) (app (EmptyInts) ((cons (s) ((@nil Z))))) )
  **  (IntArray.undef_seg q_pre (0 + 1 ) n_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre base_colors )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (h = 0) ” 
  &&  “ (t = 0) ”
  &&  (((color_pre + (s * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i color_pre s 0 n_pre base_colors )
  **  (IntArray.full q_pre (0 + 1 ) (app (EmptyInts) ((cons (s) ((@nil Z))))) )
  **  (IntArray.undef_seg q_pre (0 + 1 ) n_pre )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
.

Definition algoveri_bipartite_check_partial_solve_wit_12 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (s: Z) (h: Z) (t: Z) (queue: (@list Z)) (colors: (@list Z)) (ok: Z) (t_2: Z) (h_2: Z) (s_2: Z) (PreH1 : (h_2 < t_2)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s_2)) (PreH10 : (s_2 < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s_2 base_ok base_colors matrix )) (PreH14 : ((Znth (s_2) (base_colors) (0)) < 0)) (PreH15 : (0 <= h_2)) (PreH16 : (h_2 <= t_2)) (PreH17 : (t_2 <= n_pre)) (PreH18 : (0 <= ok)) (PreH19 : (ok <= 1)) (PreH20 : (LoopState n_pre us vs s_2 base_ok base_colors h_2 ok queue colors matrix )) (PreH21 : (0 <= n_pre)) (PreH22 : (n_pre <= INT_MAX)) (PreH23 : ((n_pre * n_pre ) <= INT_MAX)) (PreH24 : (0 <= m_pre)) (PreH25 : (m_pre <= INT_MAX)) (PreH26 : (m_pre = (Zlength (us)))) (PreH27 : (Inputs n_pre us vs )) (PreH28 : (0 <= s)) (PreH29 : (s < n_pre)) (PreH30 : (0 <= base_ok)) (PreH31 : (base_ok <= 1)) (PreH32 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH33 : ((Znth (s) (base_colors) (0)) < 0)) (PreH34 : (h = 0)) (PreH35 : (t = 0)) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full q_pre t_2 queue )
  **  (IntArray.undef_seg q_pre t_2 n_pre )
|--
  “ (h_2 < t_2) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s_2) ” 
  &&  “ (s_2 < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s_2 base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s_2) (base_colors) (0)) < 0) ” 
  &&  “ (0 <= h_2) ” 
  &&  “ (h_2 <= t_2) ” 
  &&  “ (t_2 <= n_pre) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (LoopState n_pre us vs s_2 base_ok base_colors h_2 ok queue colors matrix ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (h = 0) ” 
  &&  “ (t = 0) ”
  &&  (((q_pre + (h_2 * sizeof(INT)))) # Int  |-> (Znth h_2 queue 0))
  **  (IntArray.missing_i q_pre h_2 0 t_2 queue )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.undef_seg q_pre t_2 n_pre )
.

Definition algoveri_bipartite_check_partial_solve_wit_13 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (1 <= h)) (PreH15 : (h <= t)) (PreH16 : (t <= n_pre)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= ok)) (PreH20 : (ok <= 1)) (PreH21 : (0 <= row_ok)) (PreH22 : (row_ok <= 1)) (PreH23 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH24 : (0 <= y)) (PreH25 : (y < n_pre)) (PreH26 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH27 : (0 <= ((x * n_pre ) + y ))) (PreH28 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h) ” 
  &&  “ (h <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= row_ok) ” 
  &&  “ (row_ok <= 1) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix ) ” 
  &&  “ (0 <= ((x * n_pre ) + y )) ” 
  &&  “ (((x * n_pre ) + y ) < (n_pre * n_pre )) ”
  &&  (((adj_pre + (((x * n_pre ) + y ) * sizeof(INT)))) # Int  |-> (Znth ((x * n_pre ) + y ) matrix 0))
  **  (IntArray.missing_i adj_pre ((x * n_pre ) + y ) 0 (n_pre * n_pre ) matrix )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
.

Definition algoveri_bipartite_check_partial_solve_wit_14 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (1 <= h)) (PreH15 : (h <= t)) (PreH16 : (t <= n_pre)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= ok)) (PreH20 : (ok <= 1)) (PreH21 : (0 <= row_ok)) (PreH22 : (row_ok <= 1)) (PreH23 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH24 : (0 <= y)) (PreH25 : (y < n_pre)) (PreH26 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH27 : (0 <= ((x * n_pre ) + y ))) (PreH28 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : ((Znth ((x * n_pre ) + y ) matrix 0) <> 0)) ,
  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h) ” 
  &&  “ (h <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= row_ok) ” 
  &&  “ (row_ok <= 1) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix ) ” 
  &&  “ (0 <= ((x * n_pre ) + y )) ” 
  &&  “ (((x * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ ((Znth ((x * n_pre ) + y ) matrix 0) <> 0) ”
  &&  (((color_pre + (y * sizeof(INT)))) # Int  |-> (Znth y colors 0))
  **  (IntArray.missing_i color_pre y 0 n_pre colors )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
.

Definition algoveri_bipartite_check_partial_solve_wit_15 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (1 <= h)) (PreH15 : (h <= t)) (PreH16 : (t <= n_pre)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= ok)) (PreH20 : (ok <= 1)) (PreH21 : (0 <= row_ok)) (PreH22 : (row_ok <= 1)) (PreH23 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH24 : (0 <= y)) (PreH25 : (y < n_pre)) (PreH26 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH27 : (0 <= ((x * n_pre ) + y ))) (PreH28 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : (x <> y)) (PreH30 : (t < n_pre)) (PreH31 : (0 <= (Znth (x) (colors) (0)))) (PreH32 : ((Znth (x) (colors) (0)) <= 1)) (PreH33 : ((Znth (y) (colors) (0)) < 0)) (PreH34 : ((Znth (((x * n_pre ) + y )) (matrix) (0)) <> 0)) ,
  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h) ” 
  &&  “ (h <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= row_ok) ” 
  &&  “ (row_ok <= 1) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix ) ” 
  &&  “ (0 <= ((x * n_pre ) + y )) ” 
  &&  “ (((x * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ (x <> y) ” 
  &&  “ (t < n_pre) ” 
  &&  “ (0 <= (Znth (x) (colors) (0))) ” 
  &&  “ ((Znth (x) (colors) (0)) <= 1) ” 
  &&  “ ((Znth (y) (colors) (0)) < 0) ” 
  &&  “ ((Znth (((x * n_pre ) + y )) (matrix) (0)) <> 0) ”
  &&  (((color_pre + (x * sizeof(INT)))) # Int  |-> (Znth x colors 0))
  **  (IntArray.missing_i color_pre x 0 n_pre colors )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
.

Definition algoveri_bipartite_check_partial_solve_wit_16 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (1 <= h)) (PreH15 : (h <= t)) (PreH16 : (t <= n_pre)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= ok)) (PreH20 : (ok <= 1)) (PreH21 : (0 <= row_ok)) (PreH22 : (row_ok <= 1)) (PreH23 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH24 : (0 <= y)) (PreH25 : (y < n_pre)) (PreH26 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH27 : (0 <= ((x * n_pre ) + y ))) (PreH28 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : (x <> y)) (PreH30 : (t < n_pre)) (PreH31 : (0 <= (Znth (x) (colors) (0)))) (PreH32 : ((Znth (x) (colors) (0)) <= 1)) (PreH33 : ((Znth (y) (colors) (0)) < 0)) (PreH34 : ((Znth (((x * n_pre ) + y )) (matrix) (0)) <> 0)) ,
  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h) ” 
  &&  “ (h <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= row_ok) ” 
  &&  “ (row_ok <= 1) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix ) ” 
  &&  “ (0 <= ((x * n_pre ) + y )) ” 
  &&  “ (((x * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ (x <> y) ” 
  &&  “ (t < n_pre) ” 
  &&  “ (0 <= (Znth (x) (colors) (0))) ” 
  &&  “ ((Znth (x) (colors) (0)) <= 1) ” 
  &&  “ ((Znth (y) (colors) (0)) < 0) ” 
  &&  “ ((Znth (((x * n_pre ) + y )) (matrix) (0)) <> 0) ”
  &&  (((color_pre + (y * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i color_pre y 0 n_pre colors )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
.

Definition algoveri_bipartite_check_partial_solve_wit_17 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((n_pre * n_pre ) <= INT_MAX)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= INT_MAX)) (PreH6 : (m_pre = (Zlength (us)))) (PreH7 : (Inputs n_pre us vs )) (PreH8 : (0 <= s)) (PreH9 : (s < n_pre)) (PreH10 : (0 <= base_ok)) (PreH11 : (base_ok <= 1)) (PreH12 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH13 : ((Znth (s) (base_colors) (0)) < 0)) (PreH14 : (1 <= h)) (PreH15 : (h <= t)) (PreH16 : (t <= n_pre)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= ok)) (PreH20 : (ok <= 1)) (PreH21 : (0 <= row_ok)) (PreH22 : (row_ok <= 1)) (PreH23 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH24 : (0 <= y)) (PreH25 : (y < n_pre)) (PreH26 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH27 : (0 <= ((x * n_pre ) + y ))) (PreH28 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH29 : (x <> y)) (PreH30 : (t < n_pre)) (PreH31 : (0 <= (Znth (x) (colors) (0)))) (PreH32 : ((Znth (x) (colors) (0)) <= 1)) (PreH33 : ((Znth (y) (colors) (0)) < 0)) (PreH34 : ((Znth (((x * n_pre ) + y )) (matrix) (0)) <> 0)) ,
  (IntArray.full color_pre n_pre (replace_Znth (y) ((1 - (Znth x colors 0) )) (colors)) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h) ” 
  &&  “ (h <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= row_ok) ” 
  &&  “ (row_ok <= 1) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix ) ” 
  &&  “ (0 <= ((x * n_pre ) + y )) ” 
  &&  “ (((x * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ (x <> y) ” 
  &&  “ (t < n_pre) ” 
  &&  “ (0 <= (Znth (x) (colors) (0))) ” 
  &&  “ ((Znth (x) (colors) (0)) <= 1) ” 
  &&  “ ((Znth (y) (colors) (0)) < 0) ” 
  &&  “ ((Znth (((x * n_pre ) + y )) (matrix) (0)) <> 0) ”
  &&  (((q_pre + (t * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg q_pre (t + 1 ) n_pre )
  **  (IntArray.full color_pre n_pre (replace_Znth (y) ((1 - (Znth x colors 0) )) (colors)) )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full q_pre t queue )
.

Definition algoveri_bipartite_check_partial_solve_wit_18 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : ((Znth y colors 0) >= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH14 : ((Znth (s) (base_colors) (0)) < 0)) (PreH15 : (1 <= h)) (PreH16 : (h <= t)) (PreH17 : (t <= n_pre)) (PreH18 : (0 <= x)) (PreH19 : (x < n_pre)) (PreH20 : (0 <= ok)) (PreH21 : (ok <= 1)) (PreH22 : (0 <= row_ok)) (PreH23 : (row_ok <= 1)) (PreH24 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH28 : (0 <= ((x * n_pre ) + y ))) (PreH29 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH30 : ((Znth ((x * n_pre ) + y ) matrix 0) <> 0)) ,
  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ ((Znth y colors 0) >= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h) ” 
  &&  “ (h <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= row_ok) ” 
  &&  “ (row_ok <= 1) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix ) ” 
  &&  “ (0 <= ((x * n_pre ) + y )) ” 
  &&  “ (((x * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ ((Znth ((x * n_pre ) + y ) matrix 0) <> 0) ”
  &&  (((color_pre + (y * sizeof(INT)))) # Int  |-> (Znth y colors 0))
  **  (IntArray.missing_i color_pre y 0 n_pre colors )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
.

Definition algoveri_bipartite_check_partial_solve_wit_19 := 
forall (q_pre: Z) (adj_pre: Z) (color_pre: Z) (v_pre: Z) (u_pre: Z) (m_pre: Z) (n_pre: Z) (vs: (@list Z)) (us: (@list Z)) (matrix: (@list Z)) (base_ok: Z) (base_colors: (@list Z)) (row_ok: Z) (row_queue: (@list Z)) (row_colors: (@list Z)) (queue: (@list Z)) (colors: (@list Z)) (s: Z) (h: Z) (t: Z) (x: Z) (ok: Z) (y: Z) (PreH1 : ((Znth y colors 0) >= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : ((n_pre * n_pre ) <= INT_MAX)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= INT_MAX)) (PreH7 : (m_pre = (Zlength (us)))) (PreH8 : (Inputs n_pre us vs )) (PreH9 : (0 <= s)) (PreH10 : (s < n_pre)) (PreH11 : (0 <= base_ok)) (PreH12 : (base_ok <= 1)) (PreH13 : (OuterState n_pre us vs s base_ok base_colors matrix )) (PreH14 : ((Znth (s) (base_colors) (0)) < 0)) (PreH15 : (1 <= h)) (PreH16 : (h <= t)) (PreH17 : (t <= n_pre)) (PreH18 : (0 <= x)) (PreH19 : (x < n_pre)) (PreH20 : (0 <= ok)) (PreH21 : (ok <= 1)) (PreH22 : (0 <= row_ok)) (PreH23 : (row_ok <= 1)) (PreH24 : (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix )) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix )) (PreH28 : (0 <= ((x * n_pre ) + y ))) (PreH29 : (((x * n_pre ) + y ) < (n_pre * n_pre ))) (PreH30 : ((Znth ((x * n_pre ) + y ) matrix 0) <> 0)) ,
  (IntArray.full color_pre n_pre colors )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
|--
  “ ((Znth y colors 0) >= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= INT_MAX) ” 
  &&  “ (m_pre = (Zlength (us))) ” 
  &&  “ (Inputs n_pre us vs ) ” 
  &&  “ (0 <= s) ” 
  &&  “ (s < n_pre) ” 
  &&  “ (0 <= base_ok) ” 
  &&  “ (base_ok <= 1) ” 
  &&  “ (OuterState n_pre us vs s base_ok base_colors matrix ) ” 
  &&  “ ((Znth (s) (base_colors) (0)) < 0) ” 
  &&  “ (1 <= h) ” 
  &&  “ (h <= t) ” 
  &&  “ (t <= n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= row_ok) ” 
  &&  “ (row_ok <= 1) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x 0 row_ok row_queue row_colors matrix ) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (RowState n_pre us vs s base_ok base_colors h x y ok queue colors matrix ) ” 
  &&  “ (0 <= ((x * n_pre ) + y )) ” 
  &&  “ (((x * n_pre ) + y ) < (n_pre * n_pre )) ” 
  &&  “ ((Znth ((x * n_pre ) + y ) matrix 0) <> 0) ”
  &&  (((color_pre + (x * sizeof(INT)))) # Int  |-> (Znth x colors 0))
  **  (IntArray.missing_i color_pre x 0 n_pre colors )
  **  (IntArray.full adj_pre (n_pre * n_pre ) matrix )
  **  (IntArray.full u_pre m_pre us )
  **  (IntArray.full v_pre m_pre vs )
  **  (IntArray.full q_pre t queue )
  **  (IntArray.undef_seg q_pre t n_pre )
.

Module Type VC_Correct.


Axiom proof_of_algoveri_bipartite_check_safety_wit_1 : algoveri_bipartite_check_safety_wit_1.
Axiom proof_of_algoveri_bipartite_check_safety_wit_2 : algoveri_bipartite_check_safety_wit_2.
Axiom proof_of_algoveri_bipartite_check_safety_wit_3 : algoveri_bipartite_check_safety_wit_3.
Axiom proof_of_algoveri_bipartite_check_safety_wit_4 : algoveri_bipartite_check_safety_wit_4.
Axiom proof_of_algoveri_bipartite_check_safety_wit_5 : algoveri_bipartite_check_safety_wit_5.
Axiom proof_of_algoveri_bipartite_check_safety_wit_6 : algoveri_bipartite_check_safety_wit_6.
Axiom proof_of_algoveri_bipartite_check_safety_wit_7 : algoveri_bipartite_check_safety_wit_7.
Axiom proof_of_algoveri_bipartite_check_safety_wit_8 : algoveri_bipartite_check_safety_wit_8.
Axiom proof_of_algoveri_bipartite_check_safety_wit_9 : algoveri_bipartite_check_safety_wit_9.
Axiom proof_of_algoveri_bipartite_check_safety_wit_10 : algoveri_bipartite_check_safety_wit_10.
Axiom proof_of_algoveri_bipartite_check_safety_wit_11 : algoveri_bipartite_check_safety_wit_11.
Axiom proof_of_algoveri_bipartite_check_safety_wit_12 : algoveri_bipartite_check_safety_wit_12.
Axiom proof_of_algoveri_bipartite_check_safety_wit_13 : algoveri_bipartite_check_safety_wit_13.
Axiom proof_of_algoveri_bipartite_check_safety_wit_14 : algoveri_bipartite_check_safety_wit_14.
Axiom proof_of_algoveri_bipartite_check_safety_wit_15 : algoveri_bipartite_check_safety_wit_15.
Axiom proof_of_algoveri_bipartite_check_safety_wit_16 : algoveri_bipartite_check_safety_wit_16.
Axiom proof_of_algoveri_bipartite_check_safety_wit_17 : algoveri_bipartite_check_safety_wit_17.
Axiom proof_of_algoveri_bipartite_check_safety_wit_18 : algoveri_bipartite_check_safety_wit_18.
Axiom proof_of_algoveri_bipartite_check_safety_wit_19 : algoveri_bipartite_check_safety_wit_19.
Axiom proof_of_algoveri_bipartite_check_safety_wit_20 : algoveri_bipartite_check_safety_wit_20.
Axiom proof_of_algoveri_bipartite_check_safety_wit_21 : algoveri_bipartite_check_safety_wit_21.
Axiom proof_of_algoveri_bipartite_check_safety_wit_22 : algoveri_bipartite_check_safety_wit_22.
Axiom proof_of_algoveri_bipartite_check_safety_wit_23 : algoveri_bipartite_check_safety_wit_23.
Axiom proof_of_algoveri_bipartite_check_safety_wit_24 : algoveri_bipartite_check_safety_wit_24.
Axiom proof_of_algoveri_bipartite_check_safety_wit_25 : algoveri_bipartite_check_safety_wit_25.
Axiom proof_of_algoveri_bipartite_check_safety_wit_26 : algoveri_bipartite_check_safety_wit_26.
Axiom proof_of_algoveri_bipartite_check_safety_wit_27 : algoveri_bipartite_check_safety_wit_27.
Axiom proof_of_algoveri_bipartite_check_safety_wit_28 : algoveri_bipartite_check_safety_wit_28.
Axiom proof_of_algoveri_bipartite_check_safety_wit_29 : algoveri_bipartite_check_safety_wit_29.
Axiom proof_of_algoveri_bipartite_check_safety_wit_30 : algoveri_bipartite_check_safety_wit_30.
Axiom proof_of_algoveri_bipartite_check_safety_wit_31 : algoveri_bipartite_check_safety_wit_31.
Axiom proof_of_algoveri_bipartite_check_safety_wit_32 : algoveri_bipartite_check_safety_wit_32.
Axiom proof_of_algoveri_bipartite_check_safety_wit_33 : algoveri_bipartite_check_safety_wit_33.
Axiom proof_of_algoveri_bipartite_check_safety_wit_34 : algoveri_bipartite_check_safety_wit_34.
Axiom proof_of_algoveri_bipartite_check_safety_wit_35 : algoveri_bipartite_check_safety_wit_35.
Axiom proof_of_algoveri_bipartite_check_safety_wit_36 : algoveri_bipartite_check_safety_wit_36.
Axiom proof_of_algoveri_bipartite_check_safety_wit_37 : algoveri_bipartite_check_safety_wit_37.
Axiom proof_of_algoveri_bipartite_check_safety_wit_38 : algoveri_bipartite_check_safety_wit_38.
Axiom proof_of_algoveri_bipartite_check_entail_wit_1 : algoveri_bipartite_check_entail_wit_1.
Axiom proof_of_algoveri_bipartite_check_entail_wit_2 : algoveri_bipartite_check_entail_wit_2.
Axiom proof_of_algoveri_bipartite_check_entail_wit_3 : algoveri_bipartite_check_entail_wit_3.
Axiom proof_of_algoveri_bipartite_check_entail_wit_4 : algoveri_bipartite_check_entail_wit_4.
Axiom proof_of_algoveri_bipartite_check_entail_wit_5 : algoveri_bipartite_check_entail_wit_5.
Axiom proof_of_algoveri_bipartite_check_entail_wit_6 : algoveri_bipartite_check_entail_wit_6.
Axiom proof_of_algoveri_bipartite_check_entail_wit_7 : algoveri_bipartite_check_entail_wit_7.
Axiom proof_of_algoveri_bipartite_check_entail_wit_8 : algoveri_bipartite_check_entail_wit_8.
Axiom proof_of_algoveri_bipartite_check_entail_wit_9 : algoveri_bipartite_check_entail_wit_9.
Axiom proof_of_algoveri_bipartite_check_entail_wit_10 : algoveri_bipartite_check_entail_wit_10.
Axiom proof_of_algoveri_bipartite_check_entail_wit_11 : algoveri_bipartite_check_entail_wit_11.
Axiom proof_of_algoveri_bipartite_check_entail_wit_12 : algoveri_bipartite_check_entail_wit_12.
Axiom proof_of_algoveri_bipartite_check_entail_wit_13 : algoveri_bipartite_check_entail_wit_13.
Axiom proof_of_algoveri_bipartite_check_entail_wit_14 : algoveri_bipartite_check_entail_wit_14.
Axiom proof_of_algoveri_bipartite_check_entail_wit_15 : algoveri_bipartite_check_entail_wit_15.
Axiom proof_of_algoveri_bipartite_check_entail_wit_16 : algoveri_bipartite_check_entail_wit_16.
Axiom proof_of_algoveri_bipartite_check_entail_wit_17 : algoveri_bipartite_check_entail_wit_17.
Axiom proof_of_algoveri_bipartite_check_entail_wit_18 : algoveri_bipartite_check_entail_wit_18.
Axiom proof_of_algoveri_bipartite_check_entail_wit_19 : algoveri_bipartite_check_entail_wit_19.
Axiom proof_of_algoveri_bipartite_check_entail_wit_20_1 : algoveri_bipartite_check_entail_wit_20_1.
Axiom proof_of_algoveri_bipartite_check_entail_wit_20_2 : algoveri_bipartite_check_entail_wit_20_2.
Axiom proof_of_algoveri_bipartite_check_entail_wit_20_3 : algoveri_bipartite_check_entail_wit_20_3.
Axiom proof_of_algoveri_bipartite_check_entail_wit_20_4 : algoveri_bipartite_check_entail_wit_20_4.
Axiom proof_of_algoveri_bipartite_check_entail_wit_21 : algoveri_bipartite_check_entail_wit_21.
Axiom proof_of_algoveri_bipartite_check_entail_wit_22 : algoveri_bipartite_check_entail_wit_22.
Axiom proof_of_algoveri_bipartite_check_entail_wit_23_1 : algoveri_bipartite_check_entail_wit_23_1.
Axiom proof_of_algoveri_bipartite_check_entail_wit_23_2 : algoveri_bipartite_check_entail_wit_23_2.
Axiom proof_of_algoveri_bipartite_check_return_wit_1 : algoveri_bipartite_check_return_wit_1.
Axiom proof_of_algoveri_bipartite_check_partial_solve_wit_1 : algoveri_bipartite_check_partial_solve_wit_1.
Axiom proof_of_algoveri_bipartite_check_partial_solve_wit_2 : algoveri_bipartite_check_partial_solve_wit_2.
Axiom proof_of_algoveri_bipartite_check_partial_solve_wit_3 : algoveri_bipartite_check_partial_solve_wit_3.
Axiom proof_of_algoveri_bipartite_check_partial_solve_wit_4 : algoveri_bipartite_check_partial_solve_wit_4.
Axiom proof_of_algoveri_bipartite_check_partial_solve_wit_5 : algoveri_bipartite_check_partial_solve_wit_5.
Axiom proof_of_algoveri_bipartite_check_partial_solve_wit_6 : algoveri_bipartite_check_partial_solve_wit_6.
Axiom proof_of_algoveri_bipartite_check_partial_solve_wit_7 : algoveri_bipartite_check_partial_solve_wit_7.
Axiom proof_of_algoveri_bipartite_check_partial_solve_wit_8 : algoveri_bipartite_check_partial_solve_wit_8.
Axiom proof_of_algoveri_bipartite_check_partial_solve_wit_9 : algoveri_bipartite_check_partial_solve_wit_9.
Axiom proof_of_algoveri_bipartite_check_partial_solve_wit_10 : algoveri_bipartite_check_partial_solve_wit_10.
Axiom proof_of_algoveri_bipartite_check_partial_solve_wit_11 : algoveri_bipartite_check_partial_solve_wit_11.
Axiom proof_of_algoveri_bipartite_check_partial_solve_wit_12 : algoveri_bipartite_check_partial_solve_wit_12.
Axiom proof_of_algoveri_bipartite_check_partial_solve_wit_13 : algoveri_bipartite_check_partial_solve_wit_13.
Axiom proof_of_algoveri_bipartite_check_partial_solve_wit_14 : algoveri_bipartite_check_partial_solve_wit_14.
Axiom proof_of_algoveri_bipartite_check_partial_solve_wit_15 : algoveri_bipartite_check_partial_solve_wit_15.
Axiom proof_of_algoveri_bipartite_check_partial_solve_wit_16 : algoveri_bipartite_check_partial_solve_wit_16.
Axiom proof_of_algoveri_bipartite_check_partial_solve_wit_17 : algoveri_bipartite_check_partial_solve_wit_17.
Axiom proof_of_algoveri_bipartite_check_partial_solve_wit_18 : algoveri_bipartite_check_partial_solve_wit_18.
Axiom proof_of_algoveri_bipartite_check_partial_solve_wit_19 : algoveri_bipartite_check_partial_solve_wit_19.

End VC_Correct.
