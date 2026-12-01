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
Require Import PVbenchAlgoVeri.AlgoVeri.linearsys_gf2.rocq.spec_lib.
Local Open Scope sac.

(*----- Function algoveri_linearsys_gf2 -----*)

Definition algoveri_linearsys_gf2_safety_wit_1 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) ,
  ((( &( "rank" ) )) # Int  |->_)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) mm )
  **  (IntArray.full rhs_pre rows_pre bb )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_linearsys_gf2_safety_wit_2 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) ,
  ((( &( "col" ) )) # Int  |->_)
  **  ((( &( "rank" ) )) # Int  |-> 0)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) mm )
  **  (IntArray.full rhs_pre rows_pre bb )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_linearsys_gf2_safety_wit_3 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (col: Z) (rank: Z) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (PreH1 : (rank < rows_pre)) (PreH2 : (col < cols_pre)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank <= rows_pre)) (PreH10 : (0 <= col)) (PreH11 : (col <= cols_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH14 : (Binary mat )) (PreH15 : ((Zlength (rr)) = rows_pre)) (PreH16 : (Binary rr )) (PreH17 : (1 <= rows_pre)) (PreH18 : (rows_pre <= 100)) (PreH19 : (1 <= cols_pre)) (PreH20 : (cols_pre <= 100)) (PreH21 : (Inputs rows_pre cols_pre mm bb )) ,
  ((( &( "pivot" ) )) # Int  |->_)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition algoveri_linearsys_gf2_safety_wit_4 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (col: Z) (rank: Z) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (PreH1 : (rank < rows_pre)) (PreH2 : (col < cols_pre)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank <= rows_pre)) (PreH10 : (0 <= col)) (PreH11 : (col <= cols_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH14 : (Binary mat )) (PreH15 : ((Zlength (rr)) = rows_pre)) (PreH16 : (Binary rr )) (PreH17 : (1 <= rows_pre)) (PreH18 : (rows_pre <= 100)) (PreH19 : (1 <= cols_pre)) (PreH20 : (cols_pre <= 100)) (PreH21 : (Inputs rows_pre cols_pre mm bb )) ,
  ((( &( "pivot" ) )) # Int  |->_)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_linearsys_gf2_safety_wit_5 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (r: Z) (pivot: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (pivot = (-1))) (PreH13 : (0 <= ((r * cols_pre ) + col ))) (PreH14 : (((r * cols_pre ) + col ) < (rows_pre * cols_pre ))) (PreH15 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH16 : (ColumnZero cols_pre mat col rank r )) (PreH17 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary mat )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (((r * cols_pre ) + col ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((r * cols_pre ) + col )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_6 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (r: Z) (pivot: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (pivot = (-1))) (PreH13 : (0 <= ((r * cols_pre ) + col ))) (PreH14 : (((r * cols_pre ) + col ) < (rows_pre * cols_pre ))) (PreH15 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH16 : (ColumnZero cols_pre mat col rank r )) (PreH17 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary mat )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ ((r * cols_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (r * cols_pre )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_7 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (r: Z) (pivot: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (pivot = (-1))) (PreH13 : (0 <= ((r * cols_pre ) + col ))) (PreH14 : (((r * cols_pre ) + col ) < (rows_pre * cols_pre ))) (PreH15 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH16 : (ColumnZero cols_pre mat col rank r )) (PreH17 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary mat )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_linearsys_gf2_safety_wit_8 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (r: Z) (pivot: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (pivot = (-1))) (PreH13 : (0 <= ((r * cols_pre ) + col ))) (PreH14 : (((r * cols_pre ) + col ) < (rows_pre * cols_pre ))) (PreH15 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH16 : (ColumnZero cols_pre mat col rank r )) (PreH17 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary mat )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) (PreH21 : ((Z.land (Znth ((r * cols_pre ) + col ) mat 0) 1) = 0)) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ ((r + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_9 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH11 : (pivot = (-1))) (PreH12 : (ColumnZero cols_pre mat col rank rows_pre )) (PreH13 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH14 : (Binary mat )) (PreH15 : ((Zlength (rr)) = rows_pre)) (PreH16 : (Binary rr )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_linearsys_gf2_safety_wit_10 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH14 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH15 : (Binary mat )) (PreH16 : ((Zlength (rr)) = rows_pre)) (PreH17 : (Binary rr )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_linearsys_gf2_safety_wit_11 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (PreH1 : (pivot >= 0)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH12 : (pivot = (-1))) (PreH13 : (ColumnZero cols_pre mat col rank rows_pre )) (PreH14 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH15 : (Binary mat )) (PreH16 : ((Zlength (rr)) = rows_pre)) (PreH17 : (Binary rr )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ False ”
.

Definition algoveri_linearsys_gf2_safety_wit_12 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (PreH1 : (pivot < 0)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH12 : (rank <= pivot)) (PreH13 : (pivot < rows_pre)) (PreH14 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH15 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH16 : (Binary mat )) (PreH17 : ((Zlength (rr)) = rows_pre)) (PreH18 : (Binary rr )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ False ”
.

Definition algoveri_linearsys_gf2_safety_wit_13 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (PreH1 : (pivot >= 0)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH12 : (rank <= pivot)) (PreH13 : (pivot < rows_pre)) (PreH14 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH15 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH16 : (Binary mat )) (PreH17 : ((Zlength (rr)) = rows_pre)) (PreH18 : (Binary rr )) ,
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_linearsys_gf2_safety_wit_14 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c < cols_pre)) (PreH14 : (0 <= ((rank * cols_pre ) + c ))) (PreH15 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (0 <= ((pivot * cols_pre ) + c ))) (PreH17 : (((pivot * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH19 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH20 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c )) (PreH21 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH22 : (Binary swapped )) (PreH23 : ((Zlength (rr)) = rows_pre)) (PreH24 : (Binary rr )) ,
  ((( &( "tmp" ) )) # Int  |->_)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (((rank * cols_pre ) + c ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((rank * cols_pre ) + c )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_15 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c < cols_pre)) (PreH14 : (0 <= ((rank * cols_pre ) + c ))) (PreH15 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (0 <= ((pivot * cols_pre ) + c ))) (PreH17 : (((pivot * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH19 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH20 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c )) (PreH21 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH22 : (Binary swapped )) (PreH23 : ((Zlength (rr)) = rows_pre)) (PreH24 : (Binary rr )) ,
  ((( &( "tmp" ) )) # Int  |->_)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ ((rank * cols_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (rank * cols_pre )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_16 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c < cols_pre)) (PreH14 : (0 <= ((rank * cols_pre ) + c ))) (PreH15 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (0 <= ((pivot * cols_pre ) + c ))) (PreH17 : (((pivot * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH19 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH20 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c )) (PreH21 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH22 : (Binary swapped )) (PreH23 : ((Zlength (rr)) = rows_pre)) (PreH24 : (Binary rr )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth ((rank * cols_pre ) + c ) swapped 0))
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (((rank * cols_pre ) + c ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((rank * cols_pre ) + c )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_17 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c < cols_pre)) (PreH14 : (0 <= ((rank * cols_pre ) + c ))) (PreH15 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (0 <= ((pivot * cols_pre ) + c ))) (PreH17 : (((pivot * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH19 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH20 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c )) (PreH21 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH22 : (Binary swapped )) (PreH23 : ((Zlength (rr)) = rows_pre)) (PreH24 : (Binary rr )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth ((rank * cols_pre ) + c ) swapped 0))
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ ((rank * cols_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (rank * cols_pre )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_18 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c < cols_pre)) (PreH14 : (0 <= ((rank * cols_pre ) + c ))) (PreH15 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (0 <= ((pivot * cols_pre ) + c ))) (PreH17 : (((pivot * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH19 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH20 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c )) (PreH21 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH22 : (Binary swapped )) (PreH23 : ((Zlength (rr)) = rows_pre)) (PreH24 : (Binary rr )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth ((rank * cols_pre ) + c ) swapped 0))
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (((pivot * cols_pre ) + c ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((pivot * cols_pre ) + c )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_19 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c < cols_pre)) (PreH14 : (0 <= ((rank * cols_pre ) + c ))) (PreH15 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (0 <= ((pivot * cols_pre ) + c ))) (PreH17 : (((pivot * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH19 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH20 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c )) (PreH21 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH22 : (Binary swapped )) (PreH23 : ((Zlength (rr)) = rows_pre)) (PreH24 : (Binary rr )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth ((rank * cols_pre ) + c ) swapped 0))
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ ((pivot * cols_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pivot * cols_pre )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_20 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c < cols_pre)) (PreH14 : (0 <= ((rank * cols_pre ) + c ))) (PreH15 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (0 <= ((pivot * cols_pre ) + c ))) (PreH17 : (((pivot * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH19 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH20 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c )) (PreH21 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH22 : (Binary swapped )) (PreH23 : ((Zlength (rr)) = rows_pre)) (PreH24 : (Binary rr )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) (replace_Znth (((rank * cols_pre ) + c )) ((Znth ((pivot * cols_pre ) + c ) swapped 0)) (swapped)) )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth ((rank * cols_pre ) + c ) swapped 0))
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (((pivot * cols_pre ) + c ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((pivot * cols_pre ) + c )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_21 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c < cols_pre)) (PreH14 : (0 <= ((rank * cols_pre ) + c ))) (PreH15 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (0 <= ((pivot * cols_pre ) + c ))) (PreH17 : (((pivot * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH19 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH20 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c )) (PreH21 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH22 : (Binary swapped )) (PreH23 : ((Zlength (rr)) = rows_pre)) (PreH24 : (Binary rr )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) (replace_Znth (((rank * cols_pre ) + c )) ((Znth ((pivot * cols_pre ) + c ) swapped 0)) (swapped)) )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth ((rank * cols_pre ) + c ) swapped 0))
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ ((pivot * cols_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pivot * cols_pre )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_22 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c < cols_pre)) (PreH14 : (0 <= ((rank * cols_pre ) + c ))) (PreH15 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (0 <= ((pivot * cols_pre ) + c ))) (PreH17 : (((pivot * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH19 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH20 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c )) (PreH21 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH22 : (Binary swapped )) (PreH23 : ((Zlength (rr)) = rows_pre)) (PreH24 : (Binary rr )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) (replace_Znth (((pivot * cols_pre ) + c )) ((Znth ((rank * cols_pre ) + c ) swapped 0)) ((replace_Znth (((rank * cols_pre ) + c )) ((Znth ((pivot * cols_pre ) + c ) swapped 0)) (swapped)))) )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ ((c + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_23 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (swapped: (@list Z)) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH14 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH15 : (Binary swapped )) (PreH16 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH17 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) ,
  ((( &( "r" ) )) # Int  |->_)
  **  (IntArray.full rhs_pre rows_pre (replace_Znth (pivot) ((Znth rank rr 0)) ((replace_Znth (rank) ((Znth pivot rr 0)) (rr)))) )
  **  ((( &( "tmp_rhs" ) )) # Int  |-> (Znth rank rr 0))
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_linearsys_gf2_safety_wit_24 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (PreH1 : (r <> rank)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= tmp_rhs)) (PreH14 : (tmp_rhs <= 1)) (PreH15 : (0 <= r)) (PreH16 : (r < rows_pre)) (PreH17 : (0 <= ((r * cols_pre ) + col ))) (PreH18 : (((r * cols_pre ) + col ) < (rows_pre * cols_pre ))) (PreH19 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH20 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH21 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH22 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH23 : (Binary mat )) (PreH24 : ((Zlength (rr)) = rows_pre)) (PreH25 : (Binary rr )) (PreH26 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH27 : (Binary swapped )) (PreH28 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH29 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH30 : (Binary elmat )) (PreH31 : ((Zlength (elrhs)) = rows_pre)) (PreH32 : (Binary elrhs )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "tmp_rhs" ) )) # Int  |-> tmp_rhs)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) elmat )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (((r * cols_pre ) + col ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((r * cols_pre ) + col )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_25 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (PreH1 : (r <> rank)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= tmp_rhs)) (PreH14 : (tmp_rhs <= 1)) (PreH15 : (0 <= r)) (PreH16 : (r < rows_pre)) (PreH17 : (0 <= ((r * cols_pre ) + col ))) (PreH18 : (((r * cols_pre ) + col ) < (rows_pre * cols_pre ))) (PreH19 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH20 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH21 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH22 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH23 : (Binary mat )) (PreH24 : ((Zlength (rr)) = rows_pre)) (PreH25 : (Binary rr )) (PreH26 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH27 : (Binary swapped )) (PreH28 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH29 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH30 : (Binary elmat )) (PreH31 : ((Zlength (elrhs)) = rows_pre)) (PreH32 : (Binary elrhs )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "tmp_rhs" ) )) # Int  |-> tmp_rhs)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) elmat )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ ((r * cols_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (r * cols_pre )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_26 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (PreH1 : (r <> rank)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= tmp_rhs)) (PreH14 : (tmp_rhs <= 1)) (PreH15 : (0 <= r)) (PreH16 : (r < rows_pre)) (PreH17 : (0 <= ((r * cols_pre ) + col ))) (PreH18 : (((r * cols_pre ) + col ) < (rows_pre * cols_pre ))) (PreH19 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH20 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH21 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH22 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH23 : (Binary mat )) (PreH24 : ((Zlength (rr)) = rows_pre)) (PreH25 : (Binary rr )) (PreH26 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH27 : (Binary swapped )) (PreH28 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH29 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH30 : (Binary elmat )) (PreH31 : ((Zlength (elrhs)) = rows_pre)) (PreH32 : (Binary elrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) elmat )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "tmp_rhs" ) )) # Int  |-> tmp_rhs)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_linearsys_gf2_safety_wit_27 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (added: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= tmp_rhs)) (PreH13 : (tmp_rhs <= 1)) (PreH14 : (0 <= r)) (PreH15 : (r < rows_pre)) (PreH16 : (r <> rank)) (PreH17 : (col <= c)) (PreH18 : (c < cols_pre)) (PreH19 : (0 <= ((r * cols_pre ) + c ))) (PreH20 : (((r * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH21 : (0 <= ((rank * cols_pre ) + c ))) (PreH22 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH23 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH24 : ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1)) (PreH25 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col c )) (PreH26 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH27 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH28 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH29 : (Binary mat )) (PreH30 : ((Zlength (rr)) = rows_pre)) (PreH31 : (Binary rr )) (PreH32 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH33 : (Binary swapped )) (PreH34 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH35 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH36 : (Binary added )) (PreH37 : ((Zlength (elrhs)) = rows_pre)) (PreH38 : (Binary elrhs )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "tmp_rhs" ) )) # Int  |-> tmp_rhs)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) added )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (((r * cols_pre ) + c ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((r * cols_pre ) + c )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_28 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (added: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= tmp_rhs)) (PreH13 : (tmp_rhs <= 1)) (PreH14 : (0 <= r)) (PreH15 : (r < rows_pre)) (PreH16 : (r <> rank)) (PreH17 : (col <= c)) (PreH18 : (c < cols_pre)) (PreH19 : (0 <= ((r * cols_pre ) + c ))) (PreH20 : (((r * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH21 : (0 <= ((rank * cols_pre ) + c ))) (PreH22 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH23 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH24 : ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1)) (PreH25 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col c )) (PreH26 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH27 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH28 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH29 : (Binary mat )) (PreH30 : ((Zlength (rr)) = rows_pre)) (PreH31 : (Binary rr )) (PreH32 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH33 : (Binary swapped )) (PreH34 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH35 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH36 : (Binary added )) (PreH37 : ((Zlength (elrhs)) = rows_pre)) (PreH38 : (Binary elrhs )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "tmp_rhs" ) )) # Int  |-> tmp_rhs)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) added )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ ((r * cols_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (r * cols_pre )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_29 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (added: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= tmp_rhs)) (PreH13 : (tmp_rhs <= 1)) (PreH14 : (0 <= r)) (PreH15 : (r < rows_pre)) (PreH16 : (r <> rank)) (PreH17 : (col <= c)) (PreH18 : (c < cols_pre)) (PreH19 : (0 <= ((r * cols_pre ) + c ))) (PreH20 : (((r * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH21 : (0 <= ((rank * cols_pre ) + c ))) (PreH22 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH23 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH24 : ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1)) (PreH25 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col c )) (PreH26 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH27 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH28 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH29 : (Binary mat )) (PreH30 : ((Zlength (rr)) = rows_pre)) (PreH31 : (Binary rr )) (PreH32 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH33 : (Binary swapped )) (PreH34 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH35 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH36 : (Binary added )) (PreH37 : ((Zlength (elrhs)) = rows_pre)) (PreH38 : (Binary elrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) added )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "tmp_rhs" ) )) # Int  |-> tmp_rhs)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (((rank * cols_pre ) + c ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((rank * cols_pre ) + c )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_30 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (added: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= tmp_rhs)) (PreH13 : (tmp_rhs <= 1)) (PreH14 : (0 <= r)) (PreH15 : (r < rows_pre)) (PreH16 : (r <> rank)) (PreH17 : (col <= c)) (PreH18 : (c < cols_pre)) (PreH19 : (0 <= ((r * cols_pre ) + c ))) (PreH20 : (((r * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH21 : (0 <= ((rank * cols_pre ) + c ))) (PreH22 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH23 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH24 : ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1)) (PreH25 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col c )) (PreH26 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH27 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH28 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH29 : (Binary mat )) (PreH30 : ((Zlength (rr)) = rows_pre)) (PreH31 : (Binary rr )) (PreH32 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH33 : (Binary swapped )) (PreH34 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH35 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH36 : (Binary added )) (PreH37 : ((Zlength (elrhs)) = rows_pre)) (PreH38 : (Binary elrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) added )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "tmp_rhs" ) )) # Int  |-> tmp_rhs)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ ((rank * cols_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (rank * cols_pre )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_31 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (added: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= tmp_rhs)) (PreH13 : (tmp_rhs <= 1)) (PreH14 : (0 <= r)) (PreH15 : (r < rows_pre)) (PreH16 : (r <> rank)) (PreH17 : (col <= c)) (PreH18 : (c < cols_pre)) (PreH19 : (0 <= ((r * cols_pre ) + c ))) (PreH20 : (((r * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH21 : (0 <= ((rank * cols_pre ) + c ))) (PreH22 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH23 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH24 : ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1)) (PreH25 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col c )) (PreH26 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH27 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH28 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH29 : (Binary mat )) (PreH30 : ((Zlength (rr)) = rows_pre)) (PreH31 : (Binary rr )) (PreH32 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH33 : (Binary swapped )) (PreH34 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH35 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH36 : (Binary added )) (PreH37 : ((Zlength (elrhs)) = rows_pre)) (PreH38 : (Binary elrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) (replace_Znth (((r * cols_pre ) + c )) ((Z.lxor (Znth ((r * cols_pre ) + c ) added 0) (Znth ((rank * cols_pre ) + c ) added 0))) (added)) )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "tmp_rhs" ) )) # Int  |-> tmp_rhs)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ ((c + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_32 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (added: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= tmp_rhs)) (PreH13 : (tmp_rhs <= 1)) (PreH14 : (0 <= r)) (PreH15 : (r < rows_pre)) (PreH16 : (r <> rank)) (PreH17 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH18 : ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1)) (PreH19 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH20 : (Binary added )) (PreH21 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col cols_pre )) (PreH22 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH23 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH24 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH25 : (Binary mat )) (PreH26 : ((Zlength (rr)) = rows_pre)) (PreH27 : (Binary rr )) (PreH28 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH29 : (Binary swapped )) (PreH30 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH31 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH32 : (Binary added )) (PreH33 : ((Zlength (elrhs)) = rows_pre)) (PreH34 : (Binary elrhs )) ,
  (IntArray.full rhs_pre rows_pre (replace_Znth (r) ((Z.lxor (Znth r elrhs 0) (Znth rank elrhs 0))) (elrhs)) )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "tmp_rhs" ) )) # Int  |-> tmp_rhs)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) added )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ ((r + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_33 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (PreH1 : (r = rank)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= tmp_rhs)) (PreH14 : (tmp_rhs <= 1)) (PreH15 : (0 <= r)) (PreH16 : (r < rows_pre)) (PreH17 : (0 <= ((r * cols_pre ) + col ))) (PreH18 : (((r * cols_pre ) + col ) < (rows_pre * cols_pre ))) (PreH19 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH20 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH21 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH22 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH23 : (Binary mat )) (PreH24 : ((Zlength (rr)) = rows_pre)) (PreH25 : (Binary rr )) (PreH26 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH27 : (Binary swapped )) (PreH28 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH29 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH30 : (Binary elmat )) (PreH31 : ((Zlength (elrhs)) = rows_pre)) (PreH32 : (Binary elrhs )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "tmp_rhs" ) )) # Int  |-> tmp_rhs)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) elmat )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ ((r + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_34 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (PreH1 : ((Z.land (Znth ((r * cols_pre ) + col ) elmat 0) 1) = 0)) (PreH2 : (r <> rank)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank < rows_pre)) (PreH10 : (0 <= col)) (PreH11 : (col < cols_pre)) (PreH12 : (rank <= pivot)) (PreH13 : (pivot < rows_pre)) (PreH14 : (0 <= tmp_rhs)) (PreH15 : (tmp_rhs <= 1)) (PreH16 : (0 <= r)) (PreH17 : (r < rows_pre)) (PreH18 : (0 <= ((r * cols_pre ) + col ))) (PreH19 : (((r * cols_pre ) + col ) < (rows_pre * cols_pre ))) (PreH20 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH21 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH22 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH23 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH24 : (Binary mat )) (PreH25 : ((Zlength (rr)) = rows_pre)) (PreH26 : (Binary rr )) (PreH27 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH28 : (Binary swapped )) (PreH29 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH30 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH31 : (Binary elmat )) (PreH32 : ((Zlength (elrhs)) = rows_pre)) (PreH33 : (Binary elrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) elmat )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "tmp_rhs" ) )) # Int  |-> tmp_rhs)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ ((r + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_35 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= tmp_rhs)) (PreH13 : (tmp_rhs <= 1)) (PreH14 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp rows_pre )) (PreH15 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH16 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH17 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary mat )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) (PreH21 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH22 : (Binary swapped )) (PreH23 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH24 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH25 : (Binary elmat )) (PreH26 : ((Zlength (elrhs)) = rows_pre)) (PreH27 : (Binary elrhs )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "tmp_rhs" ) )) # Int  |-> tmp_rhs)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) elmat )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ ((rank + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (rank + 1 )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_36 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= tmp_rhs)) (PreH13 : (tmp_rhs <= 1)) (PreH14 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp rows_pre )) (PreH15 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH16 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH17 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary mat )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) (PreH21 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH22 : (Binary swapped )) (PreH23 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH24 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH25 : (Binary elmat )) (PreH26 : ((Zlength (elrhs)) = rows_pre)) (PreH27 : (Binary elrhs )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> (rank + 1 ))
  **  ((( &( "col" ) )) # Int  |-> col)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) elmat )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ ((col + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (col + 1 )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_37 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (PreH1 : (pivot < 0)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH12 : (pivot = (-1))) (PreH13 : (ColumnZero cols_pre mat col rank rows_pre )) (PreH14 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH15 : (Binary mat )) (PreH16 : ((Zlength (rr)) = rows_pre)) (PreH17 : (Binary rr )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ ((col + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (col + 1 )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_38 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (rank: Z) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= rows_pre)) (PreH8 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH9 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH10 : (Binary finalmat )) (PreH11 : ((Zlength (finalrhs)) = rows_pre)) (PreH12 : (Binary finalrhs )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_linearsys_gf2_safety_wit_39 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (rank: Z) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (i: Z) (rank_2: Z) (PreH1 : (i < cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank_2)) (PreH8 : (rank_2 <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH10 : (0 <= i)) (PreH11 : (i <= cols_pre)) (PreH12 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH13 : (Binary finalmat )) (PreH14 : ((Zlength (finalrhs)) = rows_pre)) (PreH15 : (Binary finalrhs )) (PreH16 : (1 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : (1 <= cols_pre)) (PreH19 : (cols_pre <= 100)) (PreH20 : (Inputs rows_pre cols_pre mm bb )) (PreH21 : (0 <= rank)) (PreH22 : (rank <= rows_pre)) (PreH23 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH24 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH25 : (Binary finalmat )) (PreH26 : ((Zlength (finalrhs)) = rows_pre)) (PreH27 : (Binary finalrhs )) ,
  (IntArray.full solution_pre (i + 1 ) (app ((Zeros (i))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg solution_pre (i + 1 ) cols_pre )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_40 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (rank: Z) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (i: Z) (rank_2: Z) (PreH1 : (i < cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank_2)) (PreH8 : (rank_2 <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH10 : (0 <= i)) (PreH11 : (i <= cols_pre)) (PreH12 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH13 : (Binary finalmat )) (PreH14 : ((Zlength (finalrhs)) = rows_pre)) (PreH15 : (Binary finalrhs )) (PreH16 : (1 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : (1 <= cols_pre)) (PreH19 : (cols_pre <= 100)) (PreH20 : (Inputs rows_pre cols_pre mm bb )) (PreH21 : (0 <= rank)) (PreH22 : (rank <= rows_pre)) (PreH23 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH24 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH25 : (Binary finalmat )) (PreH26 : ((Zlength (finalrhs)) = rows_pre)) (PreH27 : (Binary finalrhs )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre i (Zeros (i)) )
  **  (IntArray.undef_seg solution_pre i cols_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_linearsys_gf2_safety_wit_41 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= rows_pre)) (PreH8 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH9 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH10 : (Binary finalmat )) (PreH11 : ((Zlength (finalrhs)) = rows_pre)) (PreH12 : (Binary finalrhs )) ,
  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre (Zeros (cols_pre)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_linearsys_gf2_safety_wit_42 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank: Z) (r: Z) (rank_2: Z) (ss: (@list Z)) (PreH1 : (r < rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank_2)) (PreH8 : (rank_2 <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH10 : (0 <= r)) (PreH11 : (r <= rows_pre)) (PreH12 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_2 pivots r )) (PreH13 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH14 : (Binary finalmat )) (PreH15 : ((Zlength (finalrhs)) = rows_pre)) (PreH16 : (Binary finalrhs )) (PreH17 : (1 <= rows_pre)) (PreH18 : (rows_pre <= 100)) (PreH19 : (1 <= cols_pre)) (PreH20 : (cols_pre <= 100)) (PreH21 : (Inputs rows_pre cols_pre mm bb )) (PreH22 : (0 <= rank)) (PreH23 : (rank <= rows_pre)) (PreH24 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH25 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH26 : (Binary finalmat )) (PreH27 : ((Zlength (finalrhs)) = rows_pre)) (PreH28 : (Binary finalrhs )) ,
  ((( &( "pivot_col" ) )) # Int  |->_)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank_2)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition algoveri_linearsys_gf2_safety_wit_43 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank: Z) (r: Z) (rank_2: Z) (ss: (@list Z)) (PreH1 : (r < rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank_2)) (PreH8 : (rank_2 <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH10 : (0 <= r)) (PreH11 : (r <= rows_pre)) (PreH12 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_2 pivots r )) (PreH13 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH14 : (Binary finalmat )) (PreH15 : ((Zlength (finalrhs)) = rows_pre)) (PreH16 : (Binary finalrhs )) (PreH17 : (1 <= rows_pre)) (PreH18 : (rows_pre <= 100)) (PreH19 : (1 <= cols_pre)) (PreH20 : (cols_pre <= 100)) (PreH21 : (Inputs rows_pre cols_pre mm bb )) (PreH22 : (0 <= rank)) (PreH23 : (rank <= rows_pre)) (PreH24 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH25 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH26 : (Binary finalmat )) (PreH27 : ((Zlength (finalrhs)) = rows_pre)) (PreH28 : (Binary finalrhs )) ,
  ((( &( "pivot_col" ) )) # Int  |->_)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank_2)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_linearsys_gf2_safety_wit_44 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank: Z) (r: Z) (rank_2: Z) (ss: (@list Z)) (PreH1 : (r < rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank_2)) (PreH8 : (rank_2 <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH10 : (0 <= r)) (PreH11 : (r <= rows_pre)) (PreH12 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_2 pivots r )) (PreH13 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH14 : (Binary finalmat )) (PreH15 : ((Zlength (finalrhs)) = rows_pre)) (PreH16 : (Binary finalrhs )) (PreH17 : (1 <= rows_pre)) (PreH18 : (rows_pre <= 100)) (PreH19 : (1 <= cols_pre)) (PreH20 : (cols_pre <= 100)) (PreH21 : (Inputs rows_pre cols_pre mm bb )) (PreH22 : (0 <= rank)) (PreH23 : (rank <= rows_pre)) (PreH24 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH25 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH26 : (Binary finalmat )) (PreH27 : ((Zlength (finalrhs)) = rows_pre)) (PreH28 : (Binary finalrhs )) ,
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "pivot_col" ) )) # Int  |-> (-1))
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank_2)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_linearsys_gf2_safety_wit_45 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (c: Z) (pivot_col: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= rows_pre)) (PreH8 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH9 : (0 <= r)) (PreH10 : (r < rows_pre)) (PreH11 : (0 <= c)) (PreH12 : (c < cols_pre)) (PreH13 : (pivot_col = (-1))) (PreH14 : (0 <= ((r * cols_pre ) + c ))) (PreH15 : (((r * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH17 : (RowZero cols_pre finalmat r c )) (PreH18 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH19 : (Binary finalmat )) (PreH20 : ((Zlength (finalrhs)) = rows_pre)) (PreH21 : (Binary finalrhs )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "pivot_col" ) )) # Int  |-> pivot_col)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (((r * cols_pre ) + c ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((r * cols_pre ) + c )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_46 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (c: Z) (pivot_col: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= rows_pre)) (PreH8 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH9 : (0 <= r)) (PreH10 : (r < rows_pre)) (PreH11 : (0 <= c)) (PreH12 : (c < cols_pre)) (PreH13 : (pivot_col = (-1))) (PreH14 : (0 <= ((r * cols_pre ) + c ))) (PreH15 : (((r * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH17 : (RowZero cols_pre finalmat r c )) (PreH18 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH19 : (Binary finalmat )) (PreH20 : ((Zlength (finalrhs)) = rows_pre)) (PreH21 : (Binary finalrhs )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "pivot_col" ) )) # Int  |-> pivot_col)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ ((r * cols_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (r * cols_pre )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_47 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (c: Z) (pivot_col: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= rows_pre)) (PreH8 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH9 : (0 <= r)) (PreH10 : (r < rows_pre)) (PreH11 : (0 <= c)) (PreH12 : (c < cols_pre)) (PreH13 : (pivot_col = (-1))) (PreH14 : (0 <= ((r * cols_pre ) + c ))) (PreH15 : (((r * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH17 : (RowZero cols_pre finalmat r c )) (PreH18 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH19 : (Binary finalmat )) (PreH20 : ((Zlength (finalrhs)) = rows_pre)) (PreH21 : (Binary finalrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "pivot_col" ) )) # Int  |-> pivot_col)
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_linearsys_gf2_safety_wit_48 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (c: Z) (pivot_col: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= rows_pre)) (PreH8 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH9 : (0 <= r)) (PreH10 : (r < rows_pre)) (PreH11 : (0 <= c)) (PreH12 : (c < cols_pre)) (PreH13 : (pivot_col = (-1))) (PreH14 : (0 <= ((r * cols_pre ) + c ))) (PreH15 : (((r * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH17 : (RowZero cols_pre finalmat r c )) (PreH18 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH19 : (Binary finalmat )) (PreH20 : ((Zlength (finalrhs)) = rows_pre)) (PreH21 : (Binary finalrhs )) (PreH22 : ((Z.land (Znth ((r * cols_pre ) + c ) finalmat 0) 1) = 0)) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "pivot_col" ) )) # Int  |-> pivot_col)
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ ((c + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_49 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= rows_pre)) (PreH8 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH9 : (0 <= r)) (PreH10 : (r < rows_pre)) (PreH11 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH12 : (pivot_col = (-1))) (PreH13 : (RowZero cols_pre finalmat r cols_pre )) (PreH14 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH15 : (Binary finalmat )) (PreH16 : ((Zlength (finalrhs)) = rows_pre)) (PreH17 : (Binary finalrhs )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "pivot_col" ) )) # Int  |-> pivot_col)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_linearsys_gf2_safety_wit_50 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= rows_pre)) (PreH8 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH9 : (0 <= r)) (PreH10 : (r < rows_pre)) (PreH11 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH12 : (0 <= pivot_col)) (PreH13 : (pivot_col < cols_pre)) (PreH14 : (RowZero cols_pre finalmat r pivot_col )) (PreH15 : ((Znth (((r * cols_pre ) + pivot_col )) (finalmat) (0)) = 1)) (PreH16 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH17 : (Binary finalmat )) (PreH18 : ((Zlength (finalrhs)) = rows_pre)) (PreH19 : (Binary finalrhs )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "pivot_col" ) )) # Int  |-> pivot_col)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_linearsys_gf2_safety_wit_51 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : (pivot_col >= 0)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH10 : (0 <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH13 : (pivot_col = (-1))) (PreH14 : (RowZero cols_pre finalmat r cols_pre )) (PreH15 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH16 : (Binary finalmat )) (PreH17 : ((Zlength (finalrhs)) = rows_pre)) (PreH18 : (Binary finalrhs )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "pivot_col" ) )) # Int  |-> pivot_col)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ False ”
.

Definition algoveri_linearsys_gf2_safety_wit_52 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : (pivot_col < 0)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH10 : (0 <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH13 : (0 <= pivot_col)) (PreH14 : (pivot_col < cols_pre)) (PreH15 : (RowZero cols_pre finalmat r pivot_col )) (PreH16 : ((Znth (((r * cols_pre ) + pivot_col )) (finalmat) (0)) = 1)) (PreH17 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary finalmat )) (PreH19 : ((Zlength (finalrhs)) = rows_pre)) (PreH20 : (Binary finalrhs )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "pivot_col" ) )) # Int  |-> pivot_col)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ False ”
.

Definition algoveri_linearsys_gf2_safety_wit_53 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : (pivot_col < 0)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH10 : (0 <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH13 : (pivot_col = (-1))) (PreH14 : (RowZero cols_pre finalmat r cols_pre )) (PreH15 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH16 : (Binary finalmat )) (PreH17 : ((Zlength (finalrhs)) = rows_pre)) (PreH18 : (Binary finalrhs )) ,
  (IntArray.full rhs_pre rows_pre finalrhs )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "pivot_col" ) )) # Int  |-> pivot_col)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_linearsys_gf2_safety_wit_54 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : ((Z.land (Znth r finalrhs 0) 1) <> 0)) (PreH2 : (pivot_col < 0)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank <= rows_pre)) (PreH10 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH11 : (0 <= r)) (PreH12 : (r < rows_pre)) (PreH13 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH14 : (pivot_col = (-1))) (PreH15 : (RowZero cols_pre finalmat r cols_pre )) (PreH16 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH17 : (Binary finalmat )) (PreH18 : ((Zlength (finalrhs)) = rows_pre)) (PreH19 : (Binary finalrhs )) ,
  (IntArray.full rhs_pre rows_pre finalrhs )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "pivot_col" ) )) # Int  |-> pivot_col)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_linearsys_gf2_safety_wit_55 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : (pivot_col >= 0)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH10 : (0 <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH13 : (0 <= pivot_col)) (PreH14 : (pivot_col < cols_pre)) (PreH15 : (RowZero cols_pre finalmat r pivot_col )) (PreH16 : ((Znth (((r * cols_pre ) + pivot_col )) (finalmat) (0)) = 1)) (PreH17 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary finalmat )) (PreH19 : ((Zlength (finalrhs)) = rows_pre)) (PreH20 : (Binary finalrhs )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "pivot_col" ) )) # Int  |-> pivot_col)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_linearsys_gf2_safety_wit_56 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : ((Z.land (Znth r finalrhs 0) 1) = 0)) (PreH2 : (pivot_col < 0)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank <= rows_pre)) (PreH10 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH11 : (0 <= r)) (PreH12 : (r < rows_pre)) (PreH13 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH14 : (pivot_col = (-1))) (PreH15 : (RowZero cols_pre finalmat r cols_pre )) (PreH16 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH17 : (Binary finalmat )) (PreH18 : ((Zlength (finalrhs)) = rows_pre)) (PreH19 : (Binary finalrhs )) ,
  (IntArray.full rhs_pre rows_pre finalrhs )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "pivot_col" ) )) # Int  |-> pivot_col)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_linearsys_gf2_safety_wit_57 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : (pivot_col < 0)) (PreH2 : (pivot_col >= 0)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank <= rows_pre)) (PreH10 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH11 : (0 <= r)) (PreH12 : (r < rows_pre)) (PreH13 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH14 : (0 <= pivot_col)) (PreH15 : (pivot_col < cols_pre)) (PreH16 : (RowZero cols_pre finalmat r pivot_col )) (PreH17 : ((Znth (((r * cols_pre ) + pivot_col )) (finalmat) (0)) = 1)) (PreH18 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH19 : (Binary finalmat )) (PreH20 : ((Zlength (finalrhs)) = rows_pre)) (PreH21 : (Binary finalrhs )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "pivot_col" ) )) # Int  |-> pivot_col)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ False ”
.

Definition algoveri_linearsys_gf2_safety_wit_58 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : (pivot_col >= 0)) (PreH2 : ((Z.land (Znth r finalrhs 0) 1) = 0)) (PreH3 : (pivot_col < 0)) (PreH4 : (1 <= rows_pre)) (PreH5 : (rows_pre <= 100)) (PreH6 : (1 <= cols_pre)) (PreH7 : (cols_pre <= 100)) (PreH8 : (Inputs rows_pre cols_pre mm bb )) (PreH9 : (0 <= rank)) (PreH10 : (rank <= rows_pre)) (PreH11 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH12 : (0 <= r)) (PreH13 : (r < rows_pre)) (PreH14 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH15 : (pivot_col = (-1))) (PreH16 : (RowZero cols_pre finalmat r cols_pre )) (PreH17 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary finalmat )) (PreH19 : ((Zlength (finalrhs)) = rows_pre)) (PreH20 : (Binary finalrhs )) ,
  (IntArray.full rhs_pre rows_pre finalrhs )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "pivot_col" ) )) # Int  |-> pivot_col)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ False ”
.

Definition algoveri_linearsys_gf2_safety_wit_59 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : (pivot_col >= 0)) (PreH2 : (pivot_col >= 0)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank <= rows_pre)) (PreH10 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH11 : (0 <= r)) (PreH12 : (r < rows_pre)) (PreH13 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH14 : (0 <= pivot_col)) (PreH15 : (pivot_col < cols_pre)) (PreH16 : (RowZero cols_pre finalmat r pivot_col )) (PreH17 : ((Znth (((r * cols_pre ) + pivot_col )) (finalmat) (0)) = 1)) (PreH18 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH19 : (Binary finalmat )) (PreH20 : ((Zlength (finalrhs)) = rows_pre)) (PreH21 : (Binary finalrhs )) ,
  (IntArray.full rhs_pre rows_pre finalrhs )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "pivot_col" ) )) # Int  |-> pivot_col)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_linearsys_gf2_safety_wit_60 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : (pivot_col >= 0)) (PreH2 : (pivot_col >= 0)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank <= rows_pre)) (PreH10 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH11 : (0 <= r)) (PreH12 : (r < rows_pre)) (PreH13 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH14 : (0 <= pivot_col)) (PreH15 : (pivot_col < cols_pre)) (PreH16 : (RowZero cols_pre finalmat r pivot_col )) (PreH17 : ((Znth (((r * cols_pre ) + pivot_col )) (finalmat) (0)) = 1)) (PreH18 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH19 : (Binary finalmat )) (PreH20 : ((Zlength (finalrhs)) = rows_pre)) (PreH21 : (Binary finalrhs )) ,
  (IntArray.full solution_pre cols_pre (replace_Znth (pivot_col) ((Z.land (Znth r finalrhs 0) 1)) (ss)) )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
|--
  “ ((r + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_61 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : (pivot_col < 0)) (PreH2 : ((Z.land (Znth r finalrhs 0) 1) = 0)) (PreH3 : (pivot_col < 0)) (PreH4 : (1 <= rows_pre)) (PreH5 : (rows_pre <= 100)) (PreH6 : (1 <= cols_pre)) (PreH7 : (cols_pre <= 100)) (PreH8 : (Inputs rows_pre cols_pre mm bb )) (PreH9 : (0 <= rank)) (PreH10 : (rank <= rows_pre)) (PreH11 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH12 : (0 <= r)) (PreH13 : (r < rows_pre)) (PreH14 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH15 : (pivot_col = (-1))) (PreH16 : (RowZero cols_pre finalmat r cols_pre )) (PreH17 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary finalmat )) (PreH19 : ((Zlength (finalrhs)) = rows_pre)) (PreH20 : (Binary finalrhs )) ,
  (IntArray.full rhs_pre rows_pre finalrhs )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ ((r + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition algoveri_linearsys_gf2_safety_wit_62 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank: Z) (ss: (@list Z)) (r: Z) (rank_2: Z) (PreH1 : (r >= rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank_2)) (PreH8 : (rank_2 <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH10 : (0 <= r)) (PreH11 : (r <= rows_pre)) (PreH12 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_2 pivots r )) (PreH13 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH14 : (Binary finalmat )) (PreH15 : ((Zlength (finalrhs)) = rows_pre)) (PreH16 : (Binary finalrhs )) (PreH17 : (1 <= rows_pre)) (PreH18 : (rows_pre <= 100)) (PreH19 : (1 <= cols_pre)) (PreH20 : (cols_pre <= 100)) (PreH21 : (Inputs rows_pre cols_pre mm bb )) (PreH22 : (0 <= rank)) (PreH23 : (rank <= rows_pre)) (PreH24 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH25 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH26 : (Binary finalmat )) (PreH27 : ((Zlength (finalrhs)) = rows_pre)) (PreH28 : (Binary finalrhs )) ,
  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "cols" ) )) # Int  |-> cols_pre)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix_pre)
  **  ((( &( "rhs" ) )) # Ptr  |-> rhs_pre)
  **  ((( &( "solution" ) )) # Ptr  |-> solution_pre)
  **  ((( &( "rank" ) )) # Int  |-> rank_2)
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_linearsys_gf2_entail_wit_1 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) mm )
  **  (IntArray.full rhs_pre rows_pre bb )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  EX (mat: (@list Z))  (rr: (@list Z))  (pp: PivotMap) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= cols_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr 0 0 pp ) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) ,
  TT && emp 
|--
  EX (pp: PivotMap) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= cols_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mm bb 0 0 pp ) ” 
  &&  “ ((Zlength (mm)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mm ) ” 
  &&  “ ((Zlength (bb)) = rows_pre) ” 
  &&  “ (Binary bb ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_2 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (col: Z) (rank: Z) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (PreH1 : (rank < rows_pre)) (PreH2 : (col < cols_pre)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank <= rows_pre)) (PreH10 : (0 <= col)) (PreH11 : (col <= cols_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH14 : (Binary mat )) (PreH15 : ((Zlength (rr)) = rows_pre)) (PreH16 : (Binary rr )) (PreH17 : (1 <= rows_pre)) (PreH18 : (rows_pre <= 100)) (PreH19 : (1 <= cols_pre)) (PreH20 : (cols_pre <= 100)) (PreH21 : (Inputs rows_pre cols_pre mm bb )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ (ColumnZero cols_pre mat col rank rank ) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col <= cols_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (col: Z) (rank: Z) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (PreH1 : (rank < rows_pre)) (PreH2 : (col < cols_pre)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank <= rows_pre)) (PreH10 : (0 <= col)) (PreH11 : (col <= cols_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH14 : (Binary mat )) (PreH15 : ((Zlength (rr)) = rows_pre)) (PreH16 : (Binary rr )) (PreH17 : (1 <= rows_pre)) (PreH18 : (rows_pre <= 100)) (PreH19 : (1 <= cols_pre)) (PreH20 : (cols_pre <= 100)) (PreH21 : (Inputs rows_pre cols_pre mm bb )) ,
  TT && emp 
|--
  “ (ColumnZero cols_pre mat col rank rank ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_2_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (col: Z) (rank: Z) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (PreH1 : (rank < rows_pre)) (PreH2 : (col < cols_pre)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank <= rows_pre)) (PreH10 : (0 <= col)) (PreH11 : (col <= cols_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH14 : (Binary mat )) (PreH15 : ((Zlength (rr)) = rows_pre)) (PreH16 : (Binary rr )) (PreH17 : (1 <= rows_pre)) (PreH18 : (rows_pre <= 100)) (PreH19 : (1 <= cols_pre)) (PreH20 : (cols_pre <= 100)) (PreH21 : (Inputs rows_pre cols_pre mm bb )) ,
  (ColumnZero cols_pre mat col rank rank )
.

Definition algoveri_linearsys_gf2_entail_wit_3 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (col_2: Z) (rank_2: Z) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (pivot: Z) (r: Z) (col: Z) (rank: Z) (PreH1 : (r < rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= r)) (PreH12 : (r <= rows_pre)) (PreH13 : (pivot = (-1))) (PreH14 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH15 : (ColumnZero cols_pre mat col rank r )) (PreH16 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH17 : (Binary mat )) (PreH18 : ((Zlength (rr)) = rows_pre)) (PreH19 : (Binary rr )) (PreH20 : (rank_2 < rows_pre)) (PreH21 : (col_2 < cols_pre)) (PreH22 : (1 <= rows_pre)) (PreH23 : (rows_pre <= 100)) (PreH24 : (1 <= cols_pre)) (PreH25 : (cols_pre <= 100)) (PreH26 : (Inputs rows_pre cols_pre mm bb )) (PreH27 : (0 <= rank_2)) (PreH28 : (rank_2 <= rows_pre)) (PreH29 : (0 <= col_2)) (PreH30 : (col_2 <= cols_pre)) (PreH31 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH32 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH33 : (Binary mat )) (PreH34 : ((Zlength (rr)) = rows_pre)) (PreH35 : (Binary rr )) (PreH36 : (1 <= rows_pre)) (PreH37 : (rows_pre <= 100)) (PreH38 : (1 <= cols_pre)) (PreH39 : (cols_pre <= 100)) (PreH40 : (Inputs rows_pre cols_pre mm bb )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (pivot = (-1)) ” 
  &&  “ (0 <= ((r * cols_pre ) + col )) ” 
  &&  “ (((r * cols_pre ) + col ) < (rows_pre * cols_pre )) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ (ColumnZero cols_pre mat col rank r ) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (col_2: Z) (rank_2: Z) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (pivot: Z) (r: Z) (col: Z) (rank: Z) (PreH1 : (r < rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= r)) (PreH12 : (r <= rows_pre)) (PreH13 : (pivot = (-1))) (PreH14 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH15 : (ColumnZero cols_pre mat col rank r )) (PreH16 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH17 : (Binary mat )) (PreH18 : ((Zlength (rr)) = rows_pre)) (PreH19 : (Binary rr )) (PreH20 : (rank_2 < rows_pre)) (PreH21 : (col_2 < cols_pre)) (PreH22 : (1 <= rows_pre)) (PreH23 : (rows_pre <= 100)) (PreH24 : (1 <= cols_pre)) (PreH25 : (cols_pre <= 100)) (PreH26 : (Inputs rows_pre cols_pre mm bb )) (PreH27 : (0 <= rank_2)) (PreH28 : (rank_2 <= rows_pre)) (PreH29 : (0 <= col_2)) (PreH30 : (col_2 <= cols_pre)) (PreH31 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH32 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH33 : (Binary mat )) (PreH34 : ((Zlength (rr)) = rows_pre)) (PreH35 : (Binary rr )) (PreH36 : (1 <= rows_pre)) (PreH37 : (rows_pre <= 100)) (PreH38 : (1 <= cols_pre)) (PreH39 : (cols_pre <= 100)) (PreH40 : (Inputs rows_pre cols_pre mm bb )) ,
  TT && emp 
|--
  “ (((r * cols_pre ) + col ) < (rows_pre * cols_pre )) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_3_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (col_2: Z) (rank_2: Z) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (pivot: Z) (r: Z) (col: Z) (rank: Z) (PreH1 : (r < rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= r)) (PreH12 : (r <= rows_pre)) (PreH13 : (pivot = (-1))) (PreH14 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH15 : (ColumnZero cols_pre mat col rank r )) (PreH16 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH17 : (Binary mat )) (PreH18 : ((Zlength (rr)) = rows_pre)) (PreH19 : (Binary rr )) (PreH20 : (rank_2 < rows_pre)) (PreH21 : (col_2 < cols_pre)) (PreH22 : (1 <= rows_pre)) (PreH23 : (rows_pre <= 100)) (PreH24 : (1 <= cols_pre)) (PreH25 : (cols_pre <= 100)) (PreH26 : (Inputs rows_pre cols_pre mm bb )) (PreH27 : (0 <= rank_2)) (PreH28 : (rank_2 <= rows_pre)) (PreH29 : (0 <= col_2)) (PreH30 : (col_2 <= cols_pre)) (PreH31 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH32 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH33 : (Binary mat )) (PreH34 : ((Zlength (rr)) = rows_pre)) (PreH35 : (Binary rr )) (PreH36 : (1 <= rows_pre)) (PreH37 : (rows_pre <= 100)) (PreH38 : (1 <= cols_pre)) (PreH39 : (cols_pre <= 100)) (PreH40 : (Inputs rows_pre cols_pre mm bb )) ,
  (((r * cols_pre ) + col ) < (rows_pre * cols_pre ))
.

Definition algoveri_linearsys_gf2_entail_wit_4 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank_2: Z) (col_2: Z) (r: Z) (pivot: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank_2)) (PreH7 : (rank_2 < rows_pre)) (PreH8 : (0 <= col_2)) (PreH9 : (col_2 < cols_pre)) (PreH10 : (rank_2 <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (pivot = (-1))) (PreH13 : (0 <= ((r * cols_pre ) + col_2 ))) (PreH14 : (((r * cols_pre ) + col_2 ) < (rows_pre * cols_pre ))) (PreH15 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH16 : (ColumnZero cols_pre mat col_2 rank_2 r )) (PreH17 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary mat )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) (PreH21 : ((Z.land (Znth ((r * cols_pre ) + col_2 ) mat 0) 1) = 0)) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  EX (col: Z)  (rank: Z) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank_2) ” 
  &&  “ (rank_2 < rows_pre) ” 
  &&  “ (0 <= col_2) ” 
  &&  “ (col_2 < cols_pre) ” 
  &&  “ (rank_2 <= (r + 1 )) ” 
  &&  “ ((r + 1 ) <= rows_pre) ” 
  &&  “ (pivot = (-1)) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp ) ” 
  &&  “ (ColumnZero cols_pre mat col_2 rank_2 (r + 1 ) ) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col <= cols_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank_2: Z) (col_2: Z) (r: Z) (pivot: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank_2)) (PreH7 : (rank_2 < rows_pre)) (PreH8 : (0 <= col_2)) (PreH9 : (col_2 < cols_pre)) (PreH10 : (rank_2 <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (pivot = (-1))) (PreH13 : (0 <= ((r * cols_pre ) + col_2 ))) (PreH14 : (((r * cols_pre ) + col_2 ) < (rows_pre * cols_pre ))) (PreH15 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH16 : (ColumnZero cols_pre mat col_2 rank_2 r )) (PreH17 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary mat )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) (PreH21 : ((Z.land (Znth ((r * cols_pre ) + col_2 ) mat 0) 1) = 0)) ,
  TT && emp 
|--
  EX (col: Z)  (rank: Z) ,
  “ (rank_2 <= (r + 1 )) ” 
  &&  “ ((r + 1 ) <= (Zlength (rr))) ” 
  &&  “ (ColumnZero cols_pre mat col_2 rank_2 (r + 1 ) ) ” 
  &&  “ (rank < (Zlength (rr))) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= (Zlength (rr))) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col <= cols_pre) ” 
  &&  “ (Gauss (Zlength (rr)) cols_pre mm bb mat rr rank col pp ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_5_1 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (col_2: Z) (rank_2: Z) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (pivot: Z) (r: Z) (col: Z) (rank: Z) (PreH1 : (r >= rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= r)) (PreH12 : (r <= rows_pre)) (PreH13 : (pivot = (-1))) (PreH14 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH15 : (ColumnZero cols_pre mat col rank r )) (PreH16 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH17 : (Binary mat )) (PreH18 : ((Zlength (rr)) = rows_pre)) (PreH19 : (Binary rr )) (PreH20 : (rank_2 < rows_pre)) (PreH21 : (col_2 < cols_pre)) (PreH22 : (1 <= rows_pre)) (PreH23 : (rows_pre <= 100)) (PreH24 : (1 <= cols_pre)) (PreH25 : (cols_pre <= 100)) (PreH26 : (Inputs rows_pre cols_pre mm bb )) (PreH27 : (0 <= rank_2)) (PreH28 : (rank_2 <= rows_pre)) (PreH29 : (0 <= col_2)) (PreH30 : (col_2 <= cols_pre)) (PreH31 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH32 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH33 : (Binary mat )) (PreH34 : ((Zlength (rr)) = rows_pre)) (PreH35 : (Binary rr )) (PreH36 : (1 <= rows_pre)) (PreH37 : (rows_pre <= 100)) (PreH38 : (1 <= cols_pre)) (PreH39 : (cols_pre <= 100)) (PreH40 : (Inputs rows_pre cols_pre mm bb )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ (pivot = (-1)) ” 
  &&  “ (ColumnZero cols_pre mat col rank rows_pre ) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (col_2: Z) (rank_2: Z) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (pivot: Z) (r: Z) (col: Z) (rank: Z) (PreH1 : (r >= rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= r)) (PreH12 : (r <= rows_pre)) (PreH13 : (pivot = (-1))) (PreH14 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH15 : (ColumnZero cols_pre mat col rank r )) (PreH16 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH17 : (Binary mat )) (PreH18 : ((Zlength (rr)) = rows_pre)) (PreH19 : (Binary rr )) (PreH20 : (rank_2 < rows_pre)) (PreH21 : (col_2 < cols_pre)) (PreH22 : (1 <= rows_pre)) (PreH23 : (rows_pre <= 100)) (PreH24 : (1 <= cols_pre)) (PreH25 : (cols_pre <= 100)) (PreH26 : (Inputs rows_pre cols_pre mm bb )) (PreH27 : (0 <= rank_2)) (PreH28 : (rank_2 <= rows_pre)) (PreH29 : (0 <= col_2)) (PreH30 : (col_2 <= cols_pre)) (PreH31 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH32 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH33 : (Binary mat )) (PreH34 : ((Zlength (rr)) = rows_pre)) (PreH35 : (Binary rr )) (PreH36 : (1 <= rows_pre)) (PreH37 : (rows_pre <= 100)) (PreH38 : (1 <= cols_pre)) (PreH39 : (cols_pre <= 100)) (PreH40 : (Inputs rows_pre cols_pre mm bb )) ,
  TT && emp 
|--
  “ (ColumnZero cols_pre mat col rank rows_pre ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_5_1_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (col_2: Z) (rank_2: Z) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (pivot: Z) (r: Z) (col: Z) (rank: Z) (PreH1 : (r >= rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= r)) (PreH12 : (r <= rows_pre)) (PreH13 : (pivot = (-1))) (PreH14 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH15 : (ColumnZero cols_pre mat col rank r )) (PreH16 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH17 : (Binary mat )) (PreH18 : ((Zlength (rr)) = rows_pre)) (PreH19 : (Binary rr )) (PreH20 : (rank_2 < rows_pre)) (PreH21 : (col_2 < cols_pre)) (PreH22 : (1 <= rows_pre)) (PreH23 : (rows_pre <= 100)) (PreH24 : (1 <= cols_pre)) (PreH25 : (cols_pre <= 100)) (PreH26 : (Inputs rows_pre cols_pre mm bb )) (PreH27 : (0 <= rank_2)) (PreH28 : (rank_2 <= rows_pre)) (PreH29 : (0 <= col_2)) (PreH30 : (col_2 <= cols_pre)) (PreH31 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH32 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH33 : (Binary mat )) (PreH34 : ((Zlength (rr)) = rows_pre)) (PreH35 : (Binary rr )) (PreH36 : (1 <= rows_pre)) (PreH37 : (rows_pre <= 100)) (PreH38 : (1 <= cols_pre)) (PreH39 : (cols_pre <= 100)) (PreH40 : (Inputs rows_pre cols_pre mm bb )) ,
  (ColumnZero cols_pre mat col rank rows_pre )
.

Definition algoveri_linearsys_gf2_entail_wit_5_2 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (r: Z) (pivot: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (pivot = (-1))) (PreH13 : (0 <= ((r * cols_pre ) + col ))) (PreH14 : (((r * cols_pre ) + col ) < (rows_pre * cols_pre ))) (PreH15 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH16 : (ColumnZero cols_pre mat col rank r )) (PreH17 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary mat )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) (PreH21 : ((Z.land (Znth ((r * cols_pre ) + col ) mat 0) 1) <> 0)) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ (rank <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ ((Znth (((r * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (r: Z) (pivot: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (pivot = (-1))) (PreH13 : (0 <= ((r * cols_pre ) + col ))) (PreH14 : (((r * cols_pre ) + col ) < (rows_pre * cols_pre ))) (PreH15 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH16 : (ColumnZero cols_pre mat col rank r )) (PreH17 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary mat )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) (PreH21 : ((Z.land (Znth ((r * cols_pre ) + col ) mat 0) 1) <> 0)) ,
  TT && emp 
|--
  “ ((Znth (((r * cols_pre ) + col )) (mat) (0)) = 1) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_5_2_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (r: Z) (pivot: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (pivot = (-1))) (PreH13 : (0 <= ((r * cols_pre ) + col ))) (PreH14 : (((r * cols_pre ) + col ) < (rows_pre * cols_pre ))) (PreH15 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH16 : (ColumnZero cols_pre mat col rank r )) (PreH17 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary mat )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) (PreH21 : ((Z.land (Znth ((r * cols_pre ) + col ) mat 0) 1) <> 0)) ,
  ((Znth (((r * cols_pre ) + col )) (mat) (0)) = 1)
.

Definition algoveri_linearsys_gf2_entail_wit_6 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (PreH1 : (pivot >= 0)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH12 : (rank <= pivot)) (PreH13 : (pivot < rows_pre)) (PreH14 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH15 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH16 : (Binary mat )) (PreH17 : ((Zlength (rr)) = rows_pre)) (PreH18 : (Binary rr )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  EX (swapped: (@list Z)) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= cols_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot 0 ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ (pivot >= 0) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (PreH1 : (pivot >= 0)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH12 : (rank <= pivot)) (PreH13 : (pivot < rows_pre)) (PreH14 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH15 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH16 : (Binary mat )) (PreH17 : ((Zlength (rr)) = rows_pre)) (PreH18 : (Binary rr )) ,
  TT && emp 
|--
  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (mat)) rank pivot 0 ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_6_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (PreH1 : (pivot >= 0)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH12 : (rank <= pivot)) (PreH13 : (pivot < rows_pre)) (PreH14 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH15 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH16 : (Binary mat )) (PreH17 : ((Zlength (rr)) = rows_pre)) (PreH18 : (Binary rr )) ,
  (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (mat)) rank pivot 0 )
.

Definition algoveri_linearsys_gf2_entail_wit_7 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank_2: Z) (col_2: Z) (pivot_2: Z) (c: Z) (pivot: Z) (col: Z) (rank: Z) (swapped: (@list Z)) (PreH1 : (c < cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= c)) (PreH14 : (c <= cols_pre)) (PreH15 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH16 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH17 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped )) (PreH19 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c )) (PreH20 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH21 : (Binary swapped )) (PreH22 : ((Zlength (rr)) = rows_pre)) (PreH23 : (Binary rr )) (PreH24 : (pivot_2 >= 0)) (PreH25 : (1 <= rows_pre)) (PreH26 : (rows_pre <= 100)) (PreH27 : (1 <= cols_pre)) (PreH28 : (cols_pre <= 100)) (PreH29 : (Inputs rows_pre cols_pre mm bb )) (PreH30 : (0 <= rank_2)) (PreH31 : (rank_2 < rows_pre)) (PreH32 : (0 <= col_2)) (PreH33 : (col_2 < cols_pre)) (PreH34 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH35 : (rank_2 <= pivot_2)) (PreH36 : (pivot_2 < rows_pre)) (PreH37 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH38 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH39 : (Binary mat )) (PreH40 : ((Zlength (rr)) = rows_pre)) (PreH41 : (Binary rr )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c < cols_pre) ” 
  &&  “ (0 <= ((rank * cols_pre ) + c )) ” 
  &&  “ (((rank * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (0 <= ((pivot * cols_pre ) + c )) ” 
  &&  “ (((pivot * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank_2: Z) (col_2: Z) (pivot_2: Z) (c: Z) (pivot: Z) (col: Z) (rank: Z) (swapped: (@list Z)) (PreH1 : (c < cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= c)) (PreH14 : (c <= cols_pre)) (PreH15 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH16 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH17 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped )) (PreH19 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c )) (PreH20 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH21 : (Binary swapped )) (PreH22 : ((Zlength (rr)) = rows_pre)) (PreH23 : (Binary rr )) (PreH24 : (pivot_2 >= 0)) (PreH25 : (1 <= rows_pre)) (PreH26 : (rows_pre <= 100)) (PreH27 : (1 <= cols_pre)) (PreH28 : (cols_pre <= 100)) (PreH29 : (Inputs rows_pre cols_pre mm bb )) (PreH30 : (0 <= rank_2)) (PreH31 : (rank_2 < rows_pre)) (PreH32 : (0 <= col_2)) (PreH33 : (col_2 < cols_pre)) (PreH34 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH35 : (rank_2 <= pivot_2)) (PreH36 : (pivot_2 < rows_pre)) (PreH37 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH38 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH39 : (Binary mat )) (PreH40 : ((Zlength (rr)) = rows_pre)) (PreH41 : (Binary rr )) ,
  TT && emp 
|--
  “ (((pivot * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (((rank * cols_pre ) + c ) < (rows_pre * cols_pre )) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_7_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank_2: Z) (col_2: Z) (pivot_2: Z) (c: Z) (pivot: Z) (col: Z) (rank: Z) (swapped: (@list Z)) (PreH1 : (c < cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= c)) (PreH14 : (c <= cols_pre)) (PreH15 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH16 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH17 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped )) (PreH19 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c )) (PreH20 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH21 : (Binary swapped )) (PreH22 : ((Zlength (rr)) = rows_pre)) (PreH23 : (Binary rr )) (PreH24 : (pivot_2 >= 0)) (PreH25 : (1 <= rows_pre)) (PreH26 : (rows_pre <= 100)) (PreH27 : (1 <= cols_pre)) (PreH28 : (cols_pre <= 100)) (PreH29 : (Inputs rows_pre cols_pre mm bb )) (PreH30 : (0 <= rank_2)) (PreH31 : (rank_2 < rows_pre)) (PreH32 : (0 <= col_2)) (PreH33 : (col_2 < cols_pre)) (PreH34 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH35 : (rank_2 <= pivot_2)) (PreH36 : (pivot_2 < rows_pre)) (PreH37 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH38 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH39 : (Binary mat )) (PreH40 : ((Zlength (rr)) = rows_pre)) (PreH41 : (Binary rr )) ,
  (((pivot * cols_pre ) + c ) < (rows_pre * cols_pre ))
.

Definition algoveri_linearsys_gf2_entail_wit_7_split_goal_2 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank_2: Z) (col_2: Z) (pivot_2: Z) (c: Z) (pivot: Z) (col: Z) (rank: Z) (swapped: (@list Z)) (PreH1 : (c < cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= c)) (PreH14 : (c <= cols_pre)) (PreH15 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH16 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH17 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped )) (PreH19 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c )) (PreH20 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH21 : (Binary swapped )) (PreH22 : ((Zlength (rr)) = rows_pre)) (PreH23 : (Binary rr )) (PreH24 : (pivot_2 >= 0)) (PreH25 : (1 <= rows_pre)) (PreH26 : (rows_pre <= 100)) (PreH27 : (1 <= cols_pre)) (PreH28 : (cols_pre <= 100)) (PreH29 : (Inputs rows_pre cols_pre mm bb )) (PreH30 : (0 <= rank_2)) (PreH31 : (rank_2 < rows_pre)) (PreH32 : (0 <= col_2)) (PreH33 : (col_2 < cols_pre)) (PreH34 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH35 : (rank_2 <= pivot_2)) (PreH36 : (pivot_2 < rows_pre)) (PreH37 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH38 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH39 : (Binary mat )) (PreH40 : ((Zlength (rr)) = rows_pre)) (PreH41 : (Binary rr )) ,
  (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))
.

Definition algoveri_linearsys_gf2_entail_wit_8 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped_2: (@list Z)) (rank_2: Z) (col_2: Z) (pivot_2: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank_2)) (PreH7 : (rank_2 < rows_pre)) (PreH8 : (0 <= col_2)) (PreH9 : (col_2 < cols_pre)) (PreH10 : (rank_2 <= pivot_2)) (PreH11 : (pivot_2 < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c < cols_pre)) (PreH14 : (0 <= ((rank_2 * cols_pre ) + c ))) (PreH15 : (((rank_2 * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (0 <= ((pivot_2 * cols_pre ) + c ))) (PreH17 : (((pivot_2 * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH19 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH20 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped_2)) rank_2 pivot_2 c )) (PreH21 : ((Zlength (swapped_2)) = (rows_pre * cols_pre ))) (PreH22 : (Binary swapped_2 )) (PreH23 : ((Zlength (rr)) = rows_pre)) (PreH24 : (Binary rr )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) (replace_Znth (((pivot_2 * cols_pre ) + c )) ((Znth ((rank_2 * cols_pre ) + c ) swapped_2 0)) ((replace_Znth (((rank_2 * cols_pre ) + c )) ((Znth ((pivot_2 * cols_pre ) + c ) swapped_2 0)) (swapped_2)))) )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  EX (swapped: (@list Z))  (pivot: Z)  (col: Z)  (rank: Z) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank_2) ” 
  &&  “ (rank_2 < rows_pre) ” 
  &&  “ (0 <= col_2) ” 
  &&  “ (col_2 < cols_pre) ” 
  &&  “ (rank_2 <= pivot_2) ” 
  &&  “ (pivot_2 < rows_pre) ” 
  &&  “ (0 <= (c + 1 )) ” 
  &&  “ ((c + 1 ) <= cols_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp ) ” 
  &&  “ ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 (c + 1 ) ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ (pivot >= 0) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped_2: (@list Z)) (rank_2: Z) (col_2: Z) (pivot_2: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank_2)) (PreH7 : (rank_2 < rows_pre)) (PreH8 : (0 <= col_2)) (PreH9 : (col_2 < cols_pre)) (PreH10 : (rank_2 <= pivot_2)) (PreH11 : (pivot_2 < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c < cols_pre)) (PreH14 : (0 <= ((rank_2 * cols_pre ) + c ))) (PreH15 : (((rank_2 * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (0 <= ((pivot_2 * cols_pre ) + c ))) (PreH17 : (((pivot_2 * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH19 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH20 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped_2)) rank_2 pivot_2 c )) (PreH21 : ((Zlength (swapped_2)) = (rows_pre * cols_pre ))) (PreH22 : (Binary swapped_2 )) (PreH23 : ((Zlength (rr)) = rows_pre)) (PreH24 : (Binary rr )) ,
  TT && emp 
|--
  EX (pivot: Z)  (col: Z)  (rank: Z) ,
  “ (0 <= (c + 1 )) ” 
  &&  “ ((c + 1 ) <= cols_pre) ” 
  &&  “ ((Zlength ((replace_Znth (((pivot_2 * cols_pre ) + c )) ((Znth ((rank_2 * cols_pre ) + c ) swapped_2 0)) ((replace_Znth (((rank_2 * cols_pre ) + c )) ((Znth ((pivot_2 * cols_pre ) + c ) swapped_2 0)) (swapped_2)))))) = ((Zlength (rr)) * cols_pre )) ” 
  &&  “ (Binary (replace_Znth (((pivot_2 * cols_pre ) + c )) ((Znth ((rank_2 * cols_pre ) + c ) swapped_2 0)) ((replace_Znth (((rank_2 * cols_pre ) + c )) ((Znth ((pivot_2 * cols_pre ) + c ) swapped_2 0)) (swapped_2)))) ) ” 
  &&  “ (SwapProgress (Zlength (rr)) cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) ((replace_Znth (((pivot_2 * cols_pre ) + c )) ((Znth ((rank_2 * cols_pre ) + c ) swapped_2 0)) ((replace_Znth (((rank_2 * cols_pre ) + c )) ((Znth ((pivot_2 * cols_pre ) + c ) swapped_2 0)) (swapped_2)))))) rank_2 pivot_2 (c + 1 ) ) ” 
  &&  “ ((Zlength ((replace_Znth (((pivot_2 * cols_pre ) + c )) ((Znth ((rank_2 * cols_pre ) + c ) swapped_2 0)) ((replace_Znth (((rank_2 * cols_pre ) + c )) ((Znth ((pivot_2 * cols_pre ) + c ) swapped_2 0)) (swapped_2)))))) = ((Zlength (rr)) * cols_pre )) ” 
  &&  “ (Binary (replace_Znth (((pivot_2 * cols_pre ) + c )) ((Znth ((rank_2 * cols_pre ) + c ) swapped_2 0)) ((replace_Znth (((rank_2 * cols_pre ) + c )) ((Znth ((pivot_2 * cols_pre ) + c ) swapped_2 0)) (swapped_2)))) ) ” 
  &&  “ (pivot >= 0) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < (Zlength (rr))) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (Gauss (Zlength (rr)) cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < (Zlength (rr))) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = ((Zlength (rr)) * cols_pre )) ” 
  &&  “ (Binary mat ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_9 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank_2: Z) (col_2: Z) (pivot_2: Z) (swapped_2: (@list Z)) (c: Z) (pivot: Z) (col: Z) (rank: Z) (PreH1 : (c >= cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= c)) (PreH14 : (c <= cols_pre)) (PreH15 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH16 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH17 : ((Zlength (swapped_2)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped_2 )) (PreH19 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped_2)) rank pivot c )) (PreH20 : ((Zlength (swapped_2)) = (rows_pre * cols_pre ))) (PreH21 : (Binary swapped_2 )) (PreH22 : ((Zlength (rr)) = rows_pre)) (PreH23 : (Binary rr )) (PreH24 : (pivot_2 >= 0)) (PreH25 : (1 <= rows_pre)) (PreH26 : (rows_pre <= 100)) (PreH27 : (1 <= cols_pre)) (PreH28 : (cols_pre <= 100)) (PreH29 : (Inputs rows_pre cols_pre mm bb )) (PreH30 : (0 <= rank_2)) (PreH31 : (rank_2 < rows_pre)) (PreH32 : (0 <= col_2)) (PreH33 : (col_2 < cols_pre)) (PreH34 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH35 : (rank_2 <= pivot_2)) (PreH36 : (pivot_2 < rows_pre)) (PreH37 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH38 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH39 : (Binary mat )) (PreH40 : ((Zlength (rr)) = rows_pre)) (PreH41 : (Binary rr )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped_2 )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  EX (swapped: (@list Z)) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank_2: Z) (col_2: Z) (pivot_2: Z) (swapped_2: (@list Z)) (c: Z) (pivot: Z) (col: Z) (rank: Z) (PreH1 : (c >= cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= c)) (PreH14 : (c <= cols_pre)) (PreH15 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH16 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH17 : ((Zlength (swapped_2)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped_2 )) (PreH19 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped_2)) rank pivot c )) (PreH20 : ((Zlength (swapped_2)) = (rows_pre * cols_pre ))) (PreH21 : (Binary swapped_2 )) (PreH22 : ((Zlength (rr)) = rows_pre)) (PreH23 : (Binary rr )) (PreH24 : (pivot_2 >= 0)) (PreH25 : (1 <= rows_pre)) (PreH26 : (rows_pre <= 100)) (PreH27 : (1 <= cols_pre)) (PreH28 : (cols_pre <= 100)) (PreH29 : (Inputs rows_pre cols_pre mm bb )) (PreH30 : (0 <= rank_2)) (PreH31 : (rank_2 < rows_pre)) (PreH32 : (0 <= col_2)) (PreH33 : (col_2 < cols_pre)) (PreH34 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH35 : (rank_2 <= pivot_2)) (PreH36 : (pivot_2 < rows_pre)) (PreH37 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH38 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH39 : (Binary mat )) (PreH40 : ((Zlength (rr)) = rows_pre)) (PreH41 : (Binary rr )) ,
  TT && emp 
|--
  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped_2)) rank pivot cols_pre ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_9_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank_2: Z) (col_2: Z) (pivot_2: Z) (swapped_2: (@list Z)) (c: Z) (pivot: Z) (col: Z) (rank: Z) (PreH1 : (c >= cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= c)) (PreH14 : (c <= cols_pre)) (PreH15 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH16 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH17 : ((Zlength (swapped_2)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped_2 )) (PreH19 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped_2)) rank pivot c )) (PreH20 : ((Zlength (swapped_2)) = (rows_pre * cols_pre ))) (PreH21 : (Binary swapped_2 )) (PreH22 : ((Zlength (rr)) = rows_pre)) (PreH23 : (Binary rr )) (PreH24 : (pivot_2 >= 0)) (PreH25 : (1 <= rows_pre)) (PreH26 : (rows_pre <= 100)) (PreH27 : (1 <= cols_pre)) (PreH28 : (cols_pre <= 100)) (PreH29 : (Inputs rows_pre cols_pre mm bb )) (PreH30 : (0 <= rank_2)) (PreH31 : (rank_2 < rows_pre)) (PreH32 : (0 <= col_2)) (PreH33 : (col_2 < cols_pre)) (PreH34 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH35 : (rank_2 <= pivot_2)) (PreH36 : (pivot_2 < rows_pre)) (PreH37 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH38 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH39 : (Binary mat )) (PreH40 : ((Zlength (rr)) = rows_pre)) (PreH41 : (Binary rr )) ,
  (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped_2)) rank pivot cols_pre )
.

Definition algoveri_linearsys_gf2_entail_wit_10 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (swapped: (@list Z)) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH14 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH15 : (Binary swapped )) (PreH16 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH17 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) ,
  (IntArray.full rhs_pre rows_pre (replace_Znth (pivot) ((Znth rank rr 0)) ((replace_Znth (rank) ((Znth pivot rr 0)) (rr)))) )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  EX (elmat: (@list Z))  (elrhs: (@list Z)) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= (Znth rank rr 0)) ” 
  &&  “ ((Znth rank rr 0) <= 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp 0 ) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (elmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary elmat ) ” 
  &&  “ ((Zlength (elrhs)) = rows_pre) ” 
  &&  “ (Binary elrhs ) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) elmat )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (swapped: (@list Z)) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH14 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH15 : (Binary swapped )) (PreH16 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH17 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) ,
  TT && emp 
|--
  “ (Binary (replace_Znth (pivot) ((Znth rank rr 0)) ((replace_Znth (rank) ((Znth pivot rr 0)) (rr)))) ) ” 
  &&  “ ((Zlength ((replace_Znth (pivot) ((Znth rank rr 0)) ((replace_Znth (rank) ((Znth pivot rr 0)) (rr)))))) = rows_pre) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Eliminating rows_pre cols_pre mm bb swapped (replace_Znth (pivot) ((Znth rank rr 0)) ((replace_Znth (rank) ((Znth pivot rr 0)) (rr)))) rank col pp 0 ) ” 
  &&  “ ((Znth rank rr 0) <= 1) ” 
  &&  “ (0 <= (Znth rank rr 0)) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_10_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (swapped: (@list Z)) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH14 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH15 : (Binary swapped )) (PreH16 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH17 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) ,
  (Binary (replace_Znth (pivot) ((Znth rank rr 0)) ((replace_Znth (rank) ((Znth pivot rr 0)) (rr)))) )
.

Definition algoveri_linearsys_gf2_entail_wit_10_split_goal_2 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (swapped: (@list Z)) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH14 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH15 : (Binary swapped )) (PreH16 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH17 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) ,
  ((Zlength ((replace_Znth (pivot) ((Znth rank rr 0)) ((replace_Znth (rank) ((Znth pivot rr 0)) (rr)))))) = rows_pre)
.

Definition algoveri_linearsys_gf2_entail_wit_10_split_goal_3 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (swapped: (@list Z)) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH14 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH15 : (Binary swapped )) (PreH16 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH17 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) ,
  (Binary mat )
.

Definition algoveri_linearsys_gf2_entail_wit_10_split_goal_4 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (swapped: (@list Z)) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH14 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH15 : (Binary swapped )) (PreH16 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH17 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) ,
  ((Zlength (mat)) = (rows_pre * cols_pre ))
.

Definition algoveri_linearsys_gf2_entail_wit_10_split_goal_5 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (swapped: (@list Z)) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH14 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH15 : (Binary swapped )) (PreH16 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH17 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) ,
  (Eliminating rows_pre cols_pre mm bb swapped (replace_Znth (pivot) ((Znth rank rr 0)) ((replace_Znth (rank) ((Znth pivot rr 0)) (rr)))) rank col pp 0 )
.

Definition algoveri_linearsys_gf2_entail_wit_10_split_goal_6 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (swapped: (@list Z)) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH14 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH15 : (Binary swapped )) (PreH16 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH17 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) ,
  ((Znth rank rr 0) <= 1)
.

Definition algoveri_linearsys_gf2_entail_wit_10_split_goal_7 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (swapped: (@list Z)) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH14 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH15 : (Binary swapped )) (PreH16 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH17 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) ,
  (0 <= (Znth rank rr 0))
.

Definition algoveri_linearsys_gf2_entail_wit_11 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank_2: Z) (col_2: Z) (pivot_2: Z) (swapped: (@list Z)) (r: Z) (tmp_rhs: Z) (pivot: Z) (col: Z) (rank: Z) (elmat: (@list Z)) (elrhs: (@list Z)) (PreH1 : (r < rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= tmp_rhs)) (PreH14 : (tmp_rhs <= 1)) (PreH15 : (0 <= r)) (PreH16 : (r <= rows_pre)) (PreH17 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH19 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH20 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH21 : (Binary mat )) (PreH22 : ((Zlength (rr)) = rows_pre)) (PreH23 : (Binary rr )) (PreH24 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH25 : (Binary swapped )) (PreH26 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH27 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH28 : (Binary elmat )) (PreH29 : ((Zlength (elrhs)) = rows_pre)) (PreH30 : (Binary elrhs )) (PreH31 : (1 <= rows_pre)) (PreH32 : (rows_pre <= 100)) (PreH33 : (1 <= cols_pre)) (PreH34 : (cols_pre <= 100)) (PreH35 : (Inputs rows_pre cols_pre mm bb )) (PreH36 : (0 <= rank_2)) (PreH37 : (rank_2 < rows_pre)) (PreH38 : (0 <= col_2)) (PreH39 : (col_2 < cols_pre)) (PreH40 : (rank_2 <= pivot_2)) (PreH41 : (pivot_2 < rows_pre)) (PreH42 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH43 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH44 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH45 : (Binary swapped )) (PreH46 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH47 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH48 : (Binary swapped )) (PreH49 : ((Zlength (rr)) = rows_pre)) (PreH50 : (Binary rr )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) elmat )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= tmp_rhs) ” 
  &&  “ (tmp_rhs <= 1) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (0 <= ((r * cols_pre ) + col )) ” 
  &&  “ (((r * cols_pre ) + col ) < (rows_pre * cols_pre )) ” 
  &&  “ (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r ) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (elmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary elmat ) ” 
  &&  “ ((Zlength (elrhs)) = rows_pre) ” 
  &&  “ (Binary elrhs ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) elmat )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank_2: Z) (col_2: Z) (pivot_2: Z) (swapped: (@list Z)) (r: Z) (tmp_rhs: Z) (pivot: Z) (col: Z) (rank: Z) (elmat: (@list Z)) (elrhs: (@list Z)) (PreH1 : (r < rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= tmp_rhs)) (PreH14 : (tmp_rhs <= 1)) (PreH15 : (0 <= r)) (PreH16 : (r <= rows_pre)) (PreH17 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH19 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH20 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH21 : (Binary mat )) (PreH22 : ((Zlength (rr)) = rows_pre)) (PreH23 : (Binary rr )) (PreH24 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH25 : (Binary swapped )) (PreH26 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH27 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH28 : (Binary elmat )) (PreH29 : ((Zlength (elrhs)) = rows_pre)) (PreH30 : (Binary elrhs )) (PreH31 : (1 <= rows_pre)) (PreH32 : (rows_pre <= 100)) (PreH33 : (1 <= cols_pre)) (PreH34 : (cols_pre <= 100)) (PreH35 : (Inputs rows_pre cols_pre mm bb )) (PreH36 : (0 <= rank_2)) (PreH37 : (rank_2 < rows_pre)) (PreH38 : (0 <= col_2)) (PreH39 : (col_2 < cols_pre)) (PreH40 : (rank_2 <= pivot_2)) (PreH41 : (pivot_2 < rows_pre)) (PreH42 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH43 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH44 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH45 : (Binary swapped )) (PreH46 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH47 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH48 : (Binary swapped )) (PreH49 : ((Zlength (rr)) = rows_pre)) (PreH50 : (Binary rr )) ,
  TT && emp 
|--
  “ (((r * cols_pre ) + col ) < (rows_pre * cols_pre )) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_11_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank_2: Z) (col_2: Z) (pivot_2: Z) (swapped: (@list Z)) (r: Z) (tmp_rhs: Z) (pivot: Z) (col: Z) (rank: Z) (elmat: (@list Z)) (elrhs: (@list Z)) (PreH1 : (r < rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= tmp_rhs)) (PreH14 : (tmp_rhs <= 1)) (PreH15 : (0 <= r)) (PreH16 : (r <= rows_pre)) (PreH17 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH19 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH20 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH21 : (Binary mat )) (PreH22 : ((Zlength (rr)) = rows_pre)) (PreH23 : (Binary rr )) (PreH24 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH25 : (Binary swapped )) (PreH26 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH27 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH28 : (Binary elmat )) (PreH29 : ((Zlength (elrhs)) = rows_pre)) (PreH30 : (Binary elrhs )) (PreH31 : (1 <= rows_pre)) (PreH32 : (rows_pre <= 100)) (PreH33 : (1 <= cols_pre)) (PreH34 : (cols_pre <= 100)) (PreH35 : (Inputs rows_pre cols_pre mm bb )) (PreH36 : (0 <= rank_2)) (PreH37 : (rank_2 < rows_pre)) (PreH38 : (0 <= col_2)) (PreH39 : (col_2 < cols_pre)) (PreH40 : (rank_2 <= pivot_2)) (PreH41 : (pivot_2 < rows_pre)) (PreH42 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH43 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH44 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH45 : (Binary swapped )) (PreH46 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH47 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH48 : (Binary swapped )) (PreH49 : ((Zlength (rr)) = rows_pre)) (PreH50 : (Binary rr )) ,
  (((r * cols_pre ) + col ) < (rows_pre * cols_pre ))
.

Definition algoveri_linearsys_gf2_entail_wit_12 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (PreH1 : ((Z.land (Znth ((r * cols_pre ) + col ) elmat 0) 1) <> 0)) (PreH2 : (r <> rank)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank < rows_pre)) (PreH10 : (0 <= col)) (PreH11 : (col < cols_pre)) (PreH12 : (rank <= pivot)) (PreH13 : (pivot < rows_pre)) (PreH14 : (0 <= tmp_rhs)) (PreH15 : (tmp_rhs <= 1)) (PreH16 : (0 <= r)) (PreH17 : (r < rows_pre)) (PreH18 : (0 <= ((r * cols_pre ) + col ))) (PreH19 : (((r * cols_pre ) + col ) < (rows_pre * cols_pre ))) (PreH20 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH21 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH22 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH23 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH24 : (Binary mat )) (PreH25 : ((Zlength (rr)) = rows_pre)) (PreH26 : (Binary rr )) (PreH27 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH28 : (Binary swapped )) (PreH29 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH30 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH31 : (Binary elmat )) (PreH32 : ((Zlength (elrhs)) = rows_pre)) (PreH33 : (Binary elrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) elmat )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  EX (added: (@list Z)) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= tmp_rhs) ” 
  &&  “ (tmp_rhs <= 1) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (r <> rank) ” 
  &&  “ (col <= col) ” 
  &&  “ (col <= cols_pre) ” 
  &&  “ (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r ) ” 
  &&  “ ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1) ” 
  &&  “ ((Zlength (added)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary added ) ” 
  &&  “ (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col col ) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (added)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary added ) ” 
  &&  “ ((Zlength (elrhs)) = rows_pre) ” 
  &&  “ (Binary elrhs ) ” 
  &&  “ ((Z.land (Znth ((r * cols_pre ) + col ) elmat 0) 1) <> 0) ” 
  &&  “ (r <> rank) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= tmp_rhs) ” 
  &&  “ (tmp_rhs <= 1) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (0 <= ((r * cols_pre ) + col )) ” 
  &&  “ (((r * cols_pre ) + col ) < (rows_pre * cols_pre )) ” 
  &&  “ (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r ) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (elmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary elmat ) ” 
  &&  “ ((Zlength (elrhs)) = rows_pre) ” 
  &&  “ (Binary elrhs ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) added )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (PreH1 : ((Z.land (Znth ((r * cols_pre ) + col ) elmat 0) 1) <> 0)) (PreH2 : (r <> rank)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank < rows_pre)) (PreH10 : (0 <= col)) (PreH11 : (col < cols_pre)) (PreH12 : (rank <= pivot)) (PreH13 : (pivot < rows_pre)) (PreH14 : (0 <= tmp_rhs)) (PreH15 : (tmp_rhs <= 1)) (PreH16 : (0 <= r)) (PreH17 : (r < rows_pre)) (PreH18 : (0 <= ((r * cols_pre ) + col ))) (PreH19 : (((r * cols_pre ) + col ) < (rows_pre * cols_pre ))) (PreH20 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH21 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH22 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH23 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH24 : (Binary mat )) (PreH25 : ((Zlength (rr)) = rows_pre)) (PreH26 : (Binary rr )) (PreH27 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH28 : (Binary swapped )) (PreH29 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH30 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH31 : (Binary elmat )) (PreH32 : ((Zlength (elrhs)) = rows_pre)) (PreH33 : (Binary elrhs )) ,
  TT && emp 
|--
  “ (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (elmat)) r rank col col ) ” 
  &&  “ ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_12_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (PreH1 : ((Z.land (Znth ((r * cols_pre ) + col ) elmat 0) 1) <> 0)) (PreH2 : (r <> rank)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank < rows_pre)) (PreH10 : (0 <= col)) (PreH11 : (col < cols_pre)) (PreH12 : (rank <= pivot)) (PreH13 : (pivot < rows_pre)) (PreH14 : (0 <= tmp_rhs)) (PreH15 : (tmp_rhs <= 1)) (PreH16 : (0 <= r)) (PreH17 : (r < rows_pre)) (PreH18 : (0 <= ((r * cols_pre ) + col ))) (PreH19 : (((r * cols_pre ) + col ) < (rows_pre * cols_pre ))) (PreH20 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH21 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH22 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH23 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH24 : (Binary mat )) (PreH25 : ((Zlength (rr)) = rows_pre)) (PreH26 : (Binary rr )) (PreH27 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH28 : (Binary swapped )) (PreH29 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH30 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH31 : (Binary elmat )) (PreH32 : ((Zlength (elrhs)) = rows_pre)) (PreH33 : (Binary elrhs )) ,
  (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (elmat)) r rank col col )
.

Definition algoveri_linearsys_gf2_entail_wit_12_split_goal_2 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (PreH1 : ((Z.land (Znth ((r * cols_pre ) + col ) elmat 0) 1) <> 0)) (PreH2 : (r <> rank)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank < rows_pre)) (PreH10 : (0 <= col)) (PreH11 : (col < cols_pre)) (PreH12 : (rank <= pivot)) (PreH13 : (pivot < rows_pre)) (PreH14 : (0 <= tmp_rhs)) (PreH15 : (tmp_rhs <= 1)) (PreH16 : (0 <= r)) (PreH17 : (r < rows_pre)) (PreH18 : (0 <= ((r * cols_pre ) + col ))) (PreH19 : (((r * cols_pre ) + col ) < (rows_pre * cols_pre ))) (PreH20 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH21 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH22 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH23 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH24 : (Binary mat )) (PreH25 : ((Zlength (rr)) = rows_pre)) (PreH26 : (Binary rr )) (PreH27 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH28 : (Binary swapped )) (PreH29 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH30 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH31 : (Binary elmat )) (PreH32 : ((Zlength (elrhs)) = rows_pre)) (PreH33 : (Binary elrhs )) ,
  ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1)
.

Definition algoveri_linearsys_gf2_entail_wit_13 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank_2: Z) (col_2: Z) (pivot_2: Z) (tmp_rhs_2: Z) (r_2: Z) (c: Z) (r: Z) (tmp_rhs: Z) (pivot: Z) (col: Z) (rank: Z) (added: (@list Z)) (PreH1 : (c < cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= tmp_rhs)) (PreH14 : (tmp_rhs <= 1)) (PreH15 : (0 <= r)) (PreH16 : (r < rows_pre)) (PreH17 : (r <> rank)) (PreH18 : (col <= c)) (PreH19 : (c <= cols_pre)) (PreH20 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH21 : ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1)) (PreH22 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH23 : (Binary added )) (PreH24 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col c )) (PreH25 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH26 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH27 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH28 : (Binary mat )) (PreH29 : ((Zlength (rr)) = rows_pre)) (PreH30 : (Binary rr )) (PreH31 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH32 : (Binary swapped )) (PreH33 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH34 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH35 : (Binary added )) (PreH36 : ((Zlength (elrhs)) = rows_pre)) (PreH37 : (Binary elrhs )) (PreH38 : ((Z.land (Znth ((r_2 * cols_pre ) + col_2 ) elmat 0) 1) <> 0)) (PreH39 : (r_2 <> rank_2)) (PreH40 : (1 <= rows_pre)) (PreH41 : (rows_pre <= 100)) (PreH42 : (1 <= cols_pre)) (PreH43 : (cols_pre <= 100)) (PreH44 : (Inputs rows_pre cols_pre mm bb )) (PreH45 : (0 <= rank_2)) (PreH46 : (rank_2 < rows_pre)) (PreH47 : (0 <= col_2)) (PreH48 : (col_2 < cols_pre)) (PreH49 : (rank_2 <= pivot_2)) (PreH50 : (pivot_2 < rows_pre)) (PreH51 : (0 <= tmp_rhs_2)) (PreH52 : (tmp_rhs_2 <= 1)) (PreH53 : (0 <= r_2)) (PreH54 : (r_2 < rows_pre)) (PreH55 : (0 <= ((r_2 * cols_pre ) + col_2 ))) (PreH56 : (((r_2 * cols_pre ) + col_2 ) < (rows_pre * cols_pre ))) (PreH57 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank_2 col_2 pp r_2 )) (PreH58 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH59 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH60 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH61 : (Binary mat )) (PreH62 : ((Zlength (rr)) = rows_pre)) (PreH63 : (Binary rr )) (PreH64 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH65 : (Binary swapped )) (PreH66 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH67 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH68 : (Binary elmat )) (PreH69 : ((Zlength (elrhs)) = rows_pre)) (PreH70 : (Binary elrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) added )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= tmp_rhs) ” 
  &&  “ (tmp_rhs <= 1) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (r <> rank) ” 
  &&  “ (col <= c) ” 
  &&  “ (c < cols_pre) ” 
  &&  “ (0 <= ((r * cols_pre ) + c )) ” 
  &&  “ (((r * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (0 <= ((rank * cols_pre ) + c )) ” 
  &&  “ (((rank * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r ) ” 
  &&  “ ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1) ” 
  &&  “ (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col c ) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (added)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary added ) ” 
  &&  “ ((Zlength (elrhs)) = rows_pre) ” 
  &&  “ (Binary elrhs ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) added )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank_2: Z) (col_2: Z) (pivot_2: Z) (tmp_rhs_2: Z) (r_2: Z) (c: Z) (r: Z) (tmp_rhs: Z) (pivot: Z) (col: Z) (rank: Z) (added: (@list Z)) (PreH1 : (c < cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= tmp_rhs)) (PreH14 : (tmp_rhs <= 1)) (PreH15 : (0 <= r)) (PreH16 : (r < rows_pre)) (PreH17 : (r <> rank)) (PreH18 : (col <= c)) (PreH19 : (c <= cols_pre)) (PreH20 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH21 : ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1)) (PreH22 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH23 : (Binary added )) (PreH24 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col c )) (PreH25 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH26 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH27 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH28 : (Binary mat )) (PreH29 : ((Zlength (rr)) = rows_pre)) (PreH30 : (Binary rr )) (PreH31 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH32 : (Binary swapped )) (PreH33 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH34 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH35 : (Binary added )) (PreH36 : ((Zlength (elrhs)) = rows_pre)) (PreH37 : (Binary elrhs )) (PreH38 : ((Z.land (Znth ((r_2 * cols_pre ) + col_2 ) elmat 0) 1) <> 0)) (PreH39 : (r_2 <> rank_2)) (PreH40 : (1 <= rows_pre)) (PreH41 : (rows_pre <= 100)) (PreH42 : (1 <= cols_pre)) (PreH43 : (cols_pre <= 100)) (PreH44 : (Inputs rows_pre cols_pre mm bb )) (PreH45 : (0 <= rank_2)) (PreH46 : (rank_2 < rows_pre)) (PreH47 : (0 <= col_2)) (PreH48 : (col_2 < cols_pre)) (PreH49 : (rank_2 <= pivot_2)) (PreH50 : (pivot_2 < rows_pre)) (PreH51 : (0 <= tmp_rhs_2)) (PreH52 : (tmp_rhs_2 <= 1)) (PreH53 : (0 <= r_2)) (PreH54 : (r_2 < rows_pre)) (PreH55 : (0 <= ((r_2 * cols_pre ) + col_2 ))) (PreH56 : (((r_2 * cols_pre ) + col_2 ) < (rows_pre * cols_pre ))) (PreH57 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank_2 col_2 pp r_2 )) (PreH58 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH59 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH60 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH61 : (Binary mat )) (PreH62 : ((Zlength (rr)) = rows_pre)) (PreH63 : (Binary rr )) (PreH64 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH65 : (Binary swapped )) (PreH66 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH67 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH68 : (Binary elmat )) (PreH69 : ((Zlength (elrhs)) = rows_pre)) (PreH70 : (Binary elrhs )) ,
  TT && emp 
|--
  “ (((rank * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (((r * cols_pre ) + c ) < (rows_pre * cols_pre )) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_13_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank_2: Z) (col_2: Z) (pivot_2: Z) (tmp_rhs_2: Z) (r_2: Z) (c: Z) (r: Z) (tmp_rhs: Z) (pivot: Z) (col: Z) (rank: Z) (added: (@list Z)) (PreH1 : (c < cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= tmp_rhs)) (PreH14 : (tmp_rhs <= 1)) (PreH15 : (0 <= r)) (PreH16 : (r < rows_pre)) (PreH17 : (r <> rank)) (PreH18 : (col <= c)) (PreH19 : (c <= cols_pre)) (PreH20 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH21 : ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1)) (PreH22 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH23 : (Binary added )) (PreH24 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col c )) (PreH25 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH26 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH27 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH28 : (Binary mat )) (PreH29 : ((Zlength (rr)) = rows_pre)) (PreH30 : (Binary rr )) (PreH31 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH32 : (Binary swapped )) (PreH33 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH34 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH35 : (Binary added )) (PreH36 : ((Zlength (elrhs)) = rows_pre)) (PreH37 : (Binary elrhs )) (PreH38 : ((Z.land (Znth ((r_2 * cols_pre ) + col_2 ) elmat 0) 1) <> 0)) (PreH39 : (r_2 <> rank_2)) (PreH40 : (1 <= rows_pre)) (PreH41 : (rows_pre <= 100)) (PreH42 : (1 <= cols_pre)) (PreH43 : (cols_pre <= 100)) (PreH44 : (Inputs rows_pre cols_pre mm bb )) (PreH45 : (0 <= rank_2)) (PreH46 : (rank_2 < rows_pre)) (PreH47 : (0 <= col_2)) (PreH48 : (col_2 < cols_pre)) (PreH49 : (rank_2 <= pivot_2)) (PreH50 : (pivot_2 < rows_pre)) (PreH51 : (0 <= tmp_rhs_2)) (PreH52 : (tmp_rhs_2 <= 1)) (PreH53 : (0 <= r_2)) (PreH54 : (r_2 < rows_pre)) (PreH55 : (0 <= ((r_2 * cols_pre ) + col_2 ))) (PreH56 : (((r_2 * cols_pre ) + col_2 ) < (rows_pre * cols_pre ))) (PreH57 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank_2 col_2 pp r_2 )) (PreH58 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH59 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH60 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH61 : (Binary mat )) (PreH62 : ((Zlength (rr)) = rows_pre)) (PreH63 : (Binary rr )) (PreH64 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH65 : (Binary swapped )) (PreH66 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH67 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH68 : (Binary elmat )) (PreH69 : ((Zlength (elrhs)) = rows_pre)) (PreH70 : (Binary elrhs )) ,
  (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))
.

Definition algoveri_linearsys_gf2_entail_wit_13_split_goal_2 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank_2: Z) (col_2: Z) (pivot_2: Z) (tmp_rhs_2: Z) (r_2: Z) (c: Z) (r: Z) (tmp_rhs: Z) (pivot: Z) (col: Z) (rank: Z) (added: (@list Z)) (PreH1 : (c < cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= tmp_rhs)) (PreH14 : (tmp_rhs <= 1)) (PreH15 : (0 <= r)) (PreH16 : (r < rows_pre)) (PreH17 : (r <> rank)) (PreH18 : (col <= c)) (PreH19 : (c <= cols_pre)) (PreH20 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH21 : ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1)) (PreH22 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH23 : (Binary added )) (PreH24 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col c )) (PreH25 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH26 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH27 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH28 : (Binary mat )) (PreH29 : ((Zlength (rr)) = rows_pre)) (PreH30 : (Binary rr )) (PreH31 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH32 : (Binary swapped )) (PreH33 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH34 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH35 : (Binary added )) (PreH36 : ((Zlength (elrhs)) = rows_pre)) (PreH37 : (Binary elrhs )) (PreH38 : ((Z.land (Znth ((r_2 * cols_pre ) + col_2 ) elmat 0) 1) <> 0)) (PreH39 : (r_2 <> rank_2)) (PreH40 : (1 <= rows_pre)) (PreH41 : (rows_pre <= 100)) (PreH42 : (1 <= cols_pre)) (PreH43 : (cols_pre <= 100)) (PreH44 : (Inputs rows_pre cols_pre mm bb )) (PreH45 : (0 <= rank_2)) (PreH46 : (rank_2 < rows_pre)) (PreH47 : (0 <= col_2)) (PreH48 : (col_2 < cols_pre)) (PreH49 : (rank_2 <= pivot_2)) (PreH50 : (pivot_2 < rows_pre)) (PreH51 : (0 <= tmp_rhs_2)) (PreH52 : (tmp_rhs_2 <= 1)) (PreH53 : (0 <= r_2)) (PreH54 : (r_2 < rows_pre)) (PreH55 : (0 <= ((r_2 * cols_pre ) + col_2 ))) (PreH56 : (((r_2 * cols_pre ) + col_2 ) < (rows_pre * cols_pre ))) (PreH57 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank_2 col_2 pp r_2 )) (PreH58 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH59 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH60 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH61 : (Binary mat )) (PreH62 : ((Zlength (rr)) = rows_pre)) (PreH63 : (Binary rr )) (PreH64 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH65 : (Binary swapped )) (PreH66 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH67 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH68 : (Binary elmat )) (PreH69 : ((Zlength (elrhs)) = rows_pre)) (PreH70 : (Binary elrhs )) ,
  (((r * cols_pre ) + c ) < (rows_pre * cols_pre ))
.

Definition algoveri_linearsys_gf2_entail_wit_14 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (added_2: (@list Z)) (rank_2: Z) (col_2: Z) (pivot_2: Z) (tmp_rhs_2: Z) (r_2: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank_2)) (PreH7 : (rank_2 < rows_pre)) (PreH8 : (0 <= col_2)) (PreH9 : (col_2 < cols_pre)) (PreH10 : (rank_2 <= pivot_2)) (PreH11 : (pivot_2 < rows_pre)) (PreH12 : (0 <= tmp_rhs_2)) (PreH13 : (tmp_rhs_2 <= 1)) (PreH14 : (0 <= r_2)) (PreH15 : (r_2 < rows_pre)) (PreH16 : (r_2 <> rank_2)) (PreH17 : (col_2 <= c)) (PreH18 : (c < cols_pre)) (PreH19 : (0 <= ((r_2 * cols_pre ) + c ))) (PreH20 : (((r_2 * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH21 : (0 <= ((rank_2 * cols_pre ) + c ))) (PreH22 : (((rank_2 * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH23 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank_2 col_2 pp r_2 )) (PreH24 : ((Znth (((r_2 * cols_pre ) + col_2 )) (elmat) (0)) = 1)) (PreH25 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added_2)) r_2 rank_2 col_2 c )) (PreH26 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH27 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH28 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH29 : (Binary mat )) (PreH30 : ((Zlength (rr)) = rows_pre)) (PreH31 : (Binary rr )) (PreH32 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH33 : (Binary swapped )) (PreH34 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH35 : ((Zlength (added_2)) = (rows_pre * cols_pre ))) (PreH36 : (Binary added_2 )) (PreH37 : ((Zlength (elrhs)) = rows_pre)) (PreH38 : (Binary elrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) (replace_Znth (((r_2 * cols_pre ) + c )) ((Z.lxor (Znth ((r_2 * cols_pre ) + c ) added_2 0) (Znth ((rank_2 * cols_pre ) + c ) added_2 0))) (added_2)) )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  EX (added: (@list Z))  (rank: Z)  (col: Z)  (pivot: Z)  (tmp_rhs: Z)  (r: Z) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank_2) ” 
  &&  “ (rank_2 < rows_pre) ” 
  &&  “ (0 <= col_2) ” 
  &&  “ (col_2 < cols_pre) ” 
  &&  “ (rank_2 <= pivot_2) ” 
  &&  “ (pivot_2 < rows_pre) ” 
  &&  “ (0 <= tmp_rhs_2) ” 
  &&  “ (tmp_rhs_2 <= 1) ” 
  &&  “ (0 <= r_2) ” 
  &&  “ (r_2 < rows_pre) ” 
  &&  “ (r_2 <> rank_2) ” 
  &&  “ (col_2 <= (c + 1 )) ” 
  &&  “ ((c + 1 ) <= cols_pre) ” 
  &&  “ (Eliminating rows_pre cols_pre mm bb elmat elrhs rank_2 col_2 pp r_2 ) ” 
  &&  “ ((Znth (((r_2 * cols_pre ) + col_2 )) (elmat) (0)) = 1) ” 
  &&  “ ((Zlength (added)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary added ) ” 
  &&  “ (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r_2 rank_2 col_2 (c + 1 ) ) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp ) ” 
  &&  “ ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre ) ” 
  &&  “ ((Zlength (added)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary added ) ” 
  &&  “ ((Zlength (elrhs)) = rows_pre) ” 
  &&  “ (Binary elrhs ) ” 
  &&  “ ((Z.land (Znth ((r * cols_pre ) + col ) elmat 0) 1) <> 0) ” 
  &&  “ (r <> rank) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= tmp_rhs) ” 
  &&  “ (tmp_rhs <= 1) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (0 <= ((r * cols_pre ) + col )) ” 
  &&  “ (((r * cols_pre ) + col ) < (rows_pre * cols_pre )) ” 
  &&  “ (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r ) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (elmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary elmat ) ” 
  &&  “ ((Zlength (elrhs)) = rows_pre) ” 
  &&  “ (Binary elrhs ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) added )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (added_2: (@list Z)) (rank_2: Z) (col_2: Z) (pivot_2: Z) (tmp_rhs_2: Z) (r_2: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank_2)) (PreH7 : (rank_2 < rows_pre)) (PreH8 : (0 <= col_2)) (PreH9 : (col_2 < cols_pre)) (PreH10 : (rank_2 <= pivot_2)) (PreH11 : (pivot_2 < rows_pre)) (PreH12 : (0 <= tmp_rhs_2)) (PreH13 : (tmp_rhs_2 <= 1)) (PreH14 : (0 <= r_2)) (PreH15 : (r_2 < rows_pre)) (PreH16 : (r_2 <> rank_2)) (PreH17 : (col_2 <= c)) (PreH18 : (c < cols_pre)) (PreH19 : (0 <= ((r_2 * cols_pre ) + c ))) (PreH20 : (((r_2 * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH21 : (0 <= ((rank_2 * cols_pre ) + c ))) (PreH22 : (((rank_2 * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH23 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank_2 col_2 pp r_2 )) (PreH24 : ((Znth (((r_2 * cols_pre ) + col_2 )) (elmat) (0)) = 1)) (PreH25 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added_2)) r_2 rank_2 col_2 c )) (PreH26 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH27 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH28 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH29 : (Binary mat )) (PreH30 : ((Zlength (rr)) = rows_pre)) (PreH31 : (Binary rr )) (PreH32 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH33 : (Binary swapped )) (PreH34 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH35 : ((Zlength (added_2)) = (rows_pre * cols_pre ))) (PreH36 : (Binary added_2 )) (PreH37 : ((Zlength (elrhs)) = rows_pre)) (PreH38 : (Binary elrhs )) ,
  TT && emp 
|--
  EX (rank: Z)  (col: Z)  (pivot: Z)  (tmp_rhs: Z)  (r: Z) ,
  “ (col_2 <= (c + 1 )) ” 
  &&  “ ((c + 1 ) <= cols_pre) ” 
  &&  “ ((Zlength ((replace_Znth (((r_2 * cols_pre ) + c )) ((Z.lxor (Znth ((r_2 * cols_pre ) + c ) added_2 0) (Znth ((rank_2 * cols_pre ) + c ) added_2 0))) (added_2)))) = ((Zlength (rr)) * cols_pre )) ” 
  &&  “ (Binary (replace_Znth (((r_2 * cols_pre ) + c )) ((Z.lxor (Znth ((r_2 * cols_pre ) + c ) added_2 0) (Znth ((rank_2 * cols_pre ) + c ) added_2 0))) (added_2)) ) ” 
  &&  “ (AddProgress (Zlength (rr)) cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) ((replace_Znth (((r_2 * cols_pre ) + c )) ((Z.lxor (Znth ((r_2 * cols_pre ) + c ) added_2 0) (Znth ((rank_2 * cols_pre ) + c ) added_2 0))) (added_2)))) r_2 rank_2 col_2 (c + 1 ) ) ” 
  &&  “ ((Zlength ((replace_Znth (((r_2 * cols_pre ) + c )) ((Z.lxor (Znth ((r_2 * cols_pre ) + c ) added_2 0) (Znth ((rank_2 * cols_pre ) + c ) added_2 0))) (added_2)))) = ((Zlength (rr)) * cols_pre )) ” 
  &&  “ (Binary (replace_Znth (((r_2 * cols_pre ) + c )) ((Z.lxor (Znth ((r_2 * cols_pre ) + c ) added_2 0) (Znth ((rank_2 * cols_pre ) + c ) added_2 0))) (added_2)) ) ” 
  &&  “ ((Z.land (Znth ((r * cols_pre ) + col ) elmat 0) 1) <> 0) ” 
  &&  “ (r <> rank) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < (Zlength (rr))) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < (Zlength (rr))) ” 
  &&  “ (0 <= tmp_rhs) ” 
  &&  “ (tmp_rhs <= 1) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < (Zlength (rr))) ” 
  &&  “ (0 <= ((r * cols_pre ) + col )) ” 
  &&  “ (((r * cols_pre ) + col ) < ((Zlength (rr)) * cols_pre )) ” 
  &&  “ (Eliminating (Zlength (rr)) cols_pre mm bb elmat elrhs rank col pp r ) ” 
  &&  “ (Gauss (Zlength (rr)) cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ (SwapProgress (Zlength (rr)) cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (elmat)) = ((Zlength (rr)) * cols_pre )) ” 
  &&  “ (Binary elmat ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_15 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank_2: Z) (col_2: Z) (pivot_2: Z) (tmp_rhs_2: Z) (r_2: Z) (added_2: (@list Z)) (c: Z) (r: Z) (tmp_rhs: Z) (pivot: Z) (col: Z) (rank: Z) (PreH1 : (c >= cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= tmp_rhs)) (PreH14 : (tmp_rhs <= 1)) (PreH15 : (0 <= r)) (PreH16 : (r < rows_pre)) (PreH17 : (r <> rank)) (PreH18 : (col <= c)) (PreH19 : (c <= cols_pre)) (PreH20 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH21 : ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1)) (PreH22 : ((Zlength (added_2)) = (rows_pre * cols_pre ))) (PreH23 : (Binary added_2 )) (PreH24 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added_2)) r rank col c )) (PreH25 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH26 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH27 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH28 : (Binary mat )) (PreH29 : ((Zlength (rr)) = rows_pre)) (PreH30 : (Binary rr )) (PreH31 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH32 : (Binary swapped )) (PreH33 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH34 : ((Zlength (added_2)) = (rows_pre * cols_pre ))) (PreH35 : (Binary added_2 )) (PreH36 : ((Zlength (elrhs)) = rows_pre)) (PreH37 : (Binary elrhs )) (PreH38 : ((Z.land (Znth ((r_2 * cols_pre ) + col_2 ) elmat 0) 1) <> 0)) (PreH39 : (r_2 <> rank_2)) (PreH40 : (1 <= rows_pre)) (PreH41 : (rows_pre <= 100)) (PreH42 : (1 <= cols_pre)) (PreH43 : (cols_pre <= 100)) (PreH44 : (Inputs rows_pre cols_pre mm bb )) (PreH45 : (0 <= rank_2)) (PreH46 : (rank_2 < rows_pre)) (PreH47 : (0 <= col_2)) (PreH48 : (col_2 < cols_pre)) (PreH49 : (rank_2 <= pivot_2)) (PreH50 : (pivot_2 < rows_pre)) (PreH51 : (0 <= tmp_rhs_2)) (PreH52 : (tmp_rhs_2 <= 1)) (PreH53 : (0 <= r_2)) (PreH54 : (r_2 < rows_pre)) (PreH55 : (0 <= ((r_2 * cols_pre ) + col_2 ))) (PreH56 : (((r_2 * cols_pre ) + col_2 ) < (rows_pre * cols_pre ))) (PreH57 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank_2 col_2 pp r_2 )) (PreH58 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH59 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH60 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH61 : (Binary mat )) (PreH62 : ((Zlength (rr)) = rows_pre)) (PreH63 : (Binary rr )) (PreH64 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH65 : (Binary swapped )) (PreH66 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH67 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH68 : (Binary elmat )) (PreH69 : ((Zlength (elrhs)) = rows_pre)) (PreH70 : (Binary elrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) added_2 )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  EX (added: (@list Z)) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= tmp_rhs) ” 
  &&  “ (tmp_rhs <= 1) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (r <> rank) ” 
  &&  “ (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r ) ” 
  &&  “ ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1) ” 
  &&  “ ((Zlength (added)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary added ) ” 
  &&  “ (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col cols_pre ) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (added)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary added ) ” 
  &&  “ ((Zlength (elrhs)) = rows_pre) ” 
  &&  “ (Binary elrhs ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) added )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank_2: Z) (col_2: Z) (pivot_2: Z) (tmp_rhs_2: Z) (r_2: Z) (added_2: (@list Z)) (c: Z) (r: Z) (tmp_rhs: Z) (pivot: Z) (col: Z) (rank: Z) (PreH1 : (c >= cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= tmp_rhs)) (PreH14 : (tmp_rhs <= 1)) (PreH15 : (0 <= r)) (PreH16 : (r < rows_pre)) (PreH17 : (r <> rank)) (PreH18 : (col <= c)) (PreH19 : (c <= cols_pre)) (PreH20 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH21 : ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1)) (PreH22 : ((Zlength (added_2)) = (rows_pre * cols_pre ))) (PreH23 : (Binary added_2 )) (PreH24 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added_2)) r rank col c )) (PreH25 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH26 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH27 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH28 : (Binary mat )) (PreH29 : ((Zlength (rr)) = rows_pre)) (PreH30 : (Binary rr )) (PreH31 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH32 : (Binary swapped )) (PreH33 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH34 : ((Zlength (added_2)) = (rows_pre * cols_pre ))) (PreH35 : (Binary added_2 )) (PreH36 : ((Zlength (elrhs)) = rows_pre)) (PreH37 : (Binary elrhs )) (PreH38 : ((Z.land (Znth ((r_2 * cols_pre ) + col_2 ) elmat 0) 1) <> 0)) (PreH39 : (r_2 <> rank_2)) (PreH40 : (1 <= rows_pre)) (PreH41 : (rows_pre <= 100)) (PreH42 : (1 <= cols_pre)) (PreH43 : (cols_pre <= 100)) (PreH44 : (Inputs rows_pre cols_pre mm bb )) (PreH45 : (0 <= rank_2)) (PreH46 : (rank_2 < rows_pre)) (PreH47 : (0 <= col_2)) (PreH48 : (col_2 < cols_pre)) (PreH49 : (rank_2 <= pivot_2)) (PreH50 : (pivot_2 < rows_pre)) (PreH51 : (0 <= tmp_rhs_2)) (PreH52 : (tmp_rhs_2 <= 1)) (PreH53 : (0 <= r_2)) (PreH54 : (r_2 < rows_pre)) (PreH55 : (0 <= ((r_2 * cols_pre ) + col_2 ))) (PreH56 : (((r_2 * cols_pre ) + col_2 ) < (rows_pre * cols_pre ))) (PreH57 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank_2 col_2 pp r_2 )) (PreH58 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH59 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH60 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH61 : (Binary mat )) (PreH62 : ((Zlength (rr)) = rows_pre)) (PreH63 : (Binary rr )) (PreH64 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH65 : (Binary swapped )) (PreH66 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH67 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH68 : (Binary elmat )) (PreH69 : ((Zlength (elrhs)) = rows_pre)) (PreH70 : (Binary elrhs )) ,
  TT && emp 
|--
  “ (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added_2)) r rank col cols_pre ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_15_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank_2: Z) (col_2: Z) (pivot_2: Z) (tmp_rhs_2: Z) (r_2: Z) (added_2: (@list Z)) (c: Z) (r: Z) (tmp_rhs: Z) (pivot: Z) (col: Z) (rank: Z) (PreH1 : (c >= cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= tmp_rhs)) (PreH14 : (tmp_rhs <= 1)) (PreH15 : (0 <= r)) (PreH16 : (r < rows_pre)) (PreH17 : (r <> rank)) (PreH18 : (col <= c)) (PreH19 : (c <= cols_pre)) (PreH20 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH21 : ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1)) (PreH22 : ((Zlength (added_2)) = (rows_pre * cols_pre ))) (PreH23 : (Binary added_2 )) (PreH24 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added_2)) r rank col c )) (PreH25 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH26 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH27 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH28 : (Binary mat )) (PreH29 : ((Zlength (rr)) = rows_pre)) (PreH30 : (Binary rr )) (PreH31 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH32 : (Binary swapped )) (PreH33 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH34 : ((Zlength (added_2)) = (rows_pre * cols_pre ))) (PreH35 : (Binary added_2 )) (PreH36 : ((Zlength (elrhs)) = rows_pre)) (PreH37 : (Binary elrhs )) (PreH38 : ((Z.land (Znth ((r_2 * cols_pre ) + col_2 ) elmat 0) 1) <> 0)) (PreH39 : (r_2 <> rank_2)) (PreH40 : (1 <= rows_pre)) (PreH41 : (rows_pre <= 100)) (PreH42 : (1 <= cols_pre)) (PreH43 : (cols_pre <= 100)) (PreH44 : (Inputs rows_pre cols_pre mm bb )) (PreH45 : (0 <= rank_2)) (PreH46 : (rank_2 < rows_pre)) (PreH47 : (0 <= col_2)) (PreH48 : (col_2 < cols_pre)) (PreH49 : (rank_2 <= pivot_2)) (PreH50 : (pivot_2 < rows_pre)) (PreH51 : (0 <= tmp_rhs_2)) (PreH52 : (tmp_rhs_2 <= 1)) (PreH53 : (0 <= r_2)) (PreH54 : (r_2 < rows_pre)) (PreH55 : (0 <= ((r_2 * cols_pre ) + col_2 ))) (PreH56 : (((r_2 * cols_pre ) + col_2 ) < (rows_pre * cols_pre ))) (PreH57 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank_2 col_2 pp r_2 )) (PreH58 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH59 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH60 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH61 : (Binary mat )) (PreH62 : ((Zlength (rr)) = rows_pre)) (PreH63 : (Binary rr )) (PreH64 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH65 : (Binary swapped )) (PreH66 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH67 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH68 : (Binary elmat )) (PreH69 : ((Zlength (elrhs)) = rows_pre)) (PreH70 : (Binary elrhs )) ,
  (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added_2)) r rank col cols_pre )
.

Definition algoveri_linearsys_gf2_entail_wit_16_1 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat_2: (@list Z)) (elrhs_2: (@list Z)) (added: (@list Z)) (rank_2: Z) (col_2: Z) (pivot_2: Z) (tmp_rhs: Z) (r: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank_2)) (PreH7 : (rank_2 < rows_pre)) (PreH8 : (0 <= col_2)) (PreH9 : (col_2 < cols_pre)) (PreH10 : (rank_2 <= pivot_2)) (PreH11 : (pivot_2 < rows_pre)) (PreH12 : (0 <= tmp_rhs)) (PreH13 : (tmp_rhs <= 1)) (PreH14 : (0 <= r)) (PreH15 : (r < rows_pre)) (PreH16 : (r <> rank_2)) (PreH17 : (Eliminating rows_pre cols_pre mm bb elmat_2 elrhs_2 rank_2 col_2 pp r )) (PreH18 : ((Znth (((r * cols_pre ) + col_2 )) (elmat_2) (0)) = 1)) (PreH19 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH20 : (Binary added )) (PreH21 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat_2)) (ReadMatrix (cols_pre) (added)) r rank_2 col_2 cols_pre )) (PreH22 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH23 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH24 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH25 : (Binary mat )) (PreH26 : ((Zlength (rr)) = rows_pre)) (PreH27 : (Binary rr )) (PreH28 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH29 : (Binary swapped )) (PreH30 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH31 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH32 : (Binary added )) (PreH33 : ((Zlength (elrhs_2)) = rows_pre)) (PreH34 : (Binary elrhs_2 )) ,
  (IntArray.full rhs_pre rows_pre (replace_Znth (r) ((Z.lxor (Znth r elrhs_2 0) (Znth rank_2 elrhs_2 0))) (elrhs_2)) )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) added )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  EX (elmat: (@list Z))  (elrhs: (@list Z))  (rank: Z)  (col: Z)  (pivot: Z) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank_2) ” 
  &&  “ (rank_2 < rows_pre) ” 
  &&  “ (0 <= col_2) ” 
  &&  “ (col_2 < cols_pre) ” 
  &&  “ (rank_2 <= pivot_2) ” 
  &&  “ (pivot_2 < rows_pre) ” 
  &&  “ (0 <= tmp_rhs) ” 
  &&  “ (tmp_rhs <= 1) ” 
  &&  “ (0 <= (r + 1 )) ” 
  &&  “ ((r + 1 ) <= rows_pre) ” 
  &&  “ (Eliminating rows_pre cols_pre mm bb elmat elrhs rank_2 col_2 pp (r + 1 ) ) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp ) ” 
  &&  “ ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre ) ” 
  &&  “ ((Zlength (elmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary elmat ) ” 
  &&  “ ((Zlength (elrhs)) = rows_pre) ” 
  &&  “ (Binary elrhs ) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) elmat )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat_2: (@list Z)) (elrhs_2: (@list Z)) (added: (@list Z)) (rank_2: Z) (col_2: Z) (pivot_2: Z) (tmp_rhs: Z) (r: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank_2)) (PreH7 : (rank_2 < rows_pre)) (PreH8 : (0 <= col_2)) (PreH9 : (col_2 < cols_pre)) (PreH10 : (rank_2 <= pivot_2)) (PreH11 : (pivot_2 < rows_pre)) (PreH12 : (0 <= tmp_rhs)) (PreH13 : (tmp_rhs <= 1)) (PreH14 : (0 <= r)) (PreH15 : (r < rows_pre)) (PreH16 : (r <> rank_2)) (PreH17 : (Eliminating rows_pre cols_pre mm bb elmat_2 elrhs_2 rank_2 col_2 pp r )) (PreH18 : ((Znth (((r * cols_pre ) + col_2 )) (elmat_2) (0)) = 1)) (PreH19 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH20 : (Binary added )) (PreH21 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat_2)) (ReadMatrix (cols_pre) (added)) r rank_2 col_2 cols_pre )) (PreH22 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH23 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH24 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH25 : (Binary mat )) (PreH26 : ((Zlength (rr)) = rows_pre)) (PreH27 : (Binary rr )) (PreH28 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH29 : (Binary swapped )) (PreH30 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH31 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH32 : (Binary added )) (PreH33 : ((Zlength (elrhs_2)) = rows_pre)) (PreH34 : (Binary elrhs_2 )) ,
  TT && emp 
|--
  EX (rank: Z)  (col: Z)  (pivot: Z) ,
  “ (0 <= (r + 1 )) ” 
  &&  “ ((r + 1 ) <= (Zlength (rr))) ” 
  &&  “ (Eliminating (Zlength (rr)) cols_pre mm bb added (replace_Znth (r) ((Z.lxor (Znth r elrhs_2 0) (Znth rank_2 elrhs_2 0))) (elrhs_2)) rank_2 col_2 pp (r + 1 ) ) ” 
  &&  “ ((Zlength (added)) = ((Zlength (rr)) * cols_pre )) ” 
  &&  “ (Binary added ) ” 
  &&  “ ((Zlength ((replace_Znth (r) ((Z.lxor (Znth r elrhs_2 0) (Znth rank_2 elrhs_2 0))) (elrhs_2)))) = (Zlength (rr))) ” 
  &&  “ (Binary (replace_Znth (r) ((Z.lxor (Znth r elrhs_2 0) (Znth rank_2 elrhs_2 0))) (elrhs_2)) ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < (Zlength (rr))) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < (Zlength (rr))) ” 
  &&  “ (Gauss (Zlength (rr)) cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ (SwapProgress (Zlength (rr)) cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_16_2 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat_2: (@list Z)) (elrhs_2: (@list Z)) (rank_2: Z) (col_2: Z) (pivot_2: Z) (tmp_rhs: Z) (r: Z) (PreH1 : (r = rank_2)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank_2)) (PreH8 : (rank_2 < rows_pre)) (PreH9 : (0 <= col_2)) (PreH10 : (col_2 < cols_pre)) (PreH11 : (rank_2 <= pivot_2)) (PreH12 : (pivot_2 < rows_pre)) (PreH13 : (0 <= tmp_rhs)) (PreH14 : (tmp_rhs <= 1)) (PreH15 : (0 <= r)) (PreH16 : (r < rows_pre)) (PreH17 : (0 <= ((r * cols_pre ) + col_2 ))) (PreH18 : (((r * cols_pre ) + col_2 ) < (rows_pre * cols_pre ))) (PreH19 : (Eliminating rows_pre cols_pre mm bb elmat_2 elrhs_2 rank_2 col_2 pp r )) (PreH20 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH21 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH22 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH23 : (Binary mat )) (PreH24 : ((Zlength (rr)) = rows_pre)) (PreH25 : (Binary rr )) (PreH26 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH27 : (Binary swapped )) (PreH28 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH29 : ((Zlength (elmat_2)) = (rows_pre * cols_pre ))) (PreH30 : (Binary elmat_2 )) (PreH31 : ((Zlength (elrhs_2)) = rows_pre)) (PreH32 : (Binary elrhs_2 )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) elmat_2 )
  **  (IntArray.full rhs_pre rows_pre elrhs_2 )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  EX (elmat: (@list Z))  (elrhs: (@list Z))  (rank: Z)  (col: Z)  (pivot: Z) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank_2) ” 
  &&  “ (rank_2 < rows_pre) ” 
  &&  “ (0 <= col_2) ” 
  &&  “ (col_2 < cols_pre) ” 
  &&  “ (rank_2 <= pivot_2) ” 
  &&  “ (pivot_2 < rows_pre) ” 
  &&  “ (0 <= tmp_rhs) ” 
  &&  “ (tmp_rhs <= 1) ” 
  &&  “ (0 <= (r + 1 )) ” 
  &&  “ ((r + 1 ) <= rows_pre) ” 
  &&  “ (Eliminating rows_pre cols_pre mm bb elmat elrhs rank_2 col_2 pp (r + 1 ) ) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp ) ” 
  &&  “ ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre ) ” 
  &&  “ ((Zlength (elmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary elmat ) ” 
  &&  “ ((Zlength (elrhs)) = rows_pre) ” 
  &&  “ (Binary elrhs ) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) elmat )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat_2: (@list Z)) (elrhs_2: (@list Z)) (rank_2: Z) (col_2: Z) (pivot_2: Z) (tmp_rhs: Z) (r: Z) (PreH1 : (r = rank_2)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank_2)) (PreH8 : (rank_2 < rows_pre)) (PreH9 : (0 <= col_2)) (PreH10 : (col_2 < cols_pre)) (PreH11 : (rank_2 <= pivot_2)) (PreH12 : (pivot_2 < rows_pre)) (PreH13 : (0 <= tmp_rhs)) (PreH14 : (tmp_rhs <= 1)) (PreH15 : (0 <= r)) (PreH16 : (r < rows_pre)) (PreH17 : (0 <= ((r * cols_pre ) + col_2 ))) (PreH18 : (((r * cols_pre ) + col_2 ) < (rows_pre * cols_pre ))) (PreH19 : (Eliminating rows_pre cols_pre mm bb elmat_2 elrhs_2 rank_2 col_2 pp r )) (PreH20 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH21 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH22 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH23 : (Binary mat )) (PreH24 : ((Zlength (rr)) = rows_pre)) (PreH25 : (Binary rr )) (PreH26 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH27 : (Binary swapped )) (PreH28 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH29 : ((Zlength (elmat_2)) = (rows_pre * cols_pre ))) (PreH30 : (Binary elmat_2 )) (PreH31 : ((Zlength (elrhs_2)) = rows_pre)) (PreH32 : (Binary elrhs_2 )) ,
  TT && emp 
|--
  EX (rank: Z)  (col: Z)  (pivot: Z) ,
  “ (0 <= (rank_2 + 1 )) ” 
  &&  “ ((rank_2 + 1 ) <= (Zlength (rr))) ” 
  &&  “ (Eliminating (Zlength (rr)) cols_pre mm bb elmat_2 elrhs_2 rank_2 col_2 pp (rank_2 + 1 ) ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < (Zlength (rr))) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < (Zlength (rr))) ” 
  &&  “ (Gauss (Zlength (rr)) cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ (SwapProgress (Zlength (rr)) cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_16_3 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat_2: (@list Z)) (elrhs_2: (@list Z)) (rank_2: Z) (col_2: Z) (pivot_2: Z) (tmp_rhs: Z) (r: Z) (PreH1 : ((Z.land (Znth ((r * cols_pre ) + col_2 ) elmat_2 0) 1) = 0)) (PreH2 : (r <> rank_2)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank_2)) (PreH9 : (rank_2 < rows_pre)) (PreH10 : (0 <= col_2)) (PreH11 : (col_2 < cols_pre)) (PreH12 : (rank_2 <= pivot_2)) (PreH13 : (pivot_2 < rows_pre)) (PreH14 : (0 <= tmp_rhs)) (PreH15 : (tmp_rhs <= 1)) (PreH16 : (0 <= r)) (PreH17 : (r < rows_pre)) (PreH18 : (0 <= ((r * cols_pre ) + col_2 ))) (PreH19 : (((r * cols_pre ) + col_2 ) < (rows_pre * cols_pre ))) (PreH20 : (Eliminating rows_pre cols_pre mm bb elmat_2 elrhs_2 rank_2 col_2 pp r )) (PreH21 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH22 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH23 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH24 : (Binary mat )) (PreH25 : ((Zlength (rr)) = rows_pre)) (PreH26 : (Binary rr )) (PreH27 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH28 : (Binary swapped )) (PreH29 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH30 : ((Zlength (elmat_2)) = (rows_pre * cols_pre ))) (PreH31 : (Binary elmat_2 )) (PreH32 : ((Zlength (elrhs_2)) = rows_pre)) (PreH33 : (Binary elrhs_2 )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) elmat_2 )
  **  (IntArray.full rhs_pre rows_pre elrhs_2 )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  EX (elmat: (@list Z))  (elrhs: (@list Z))  (rank: Z)  (col: Z)  (pivot: Z) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank_2) ” 
  &&  “ (rank_2 < rows_pre) ” 
  &&  “ (0 <= col_2) ” 
  &&  “ (col_2 < cols_pre) ” 
  &&  “ (rank_2 <= pivot_2) ” 
  &&  “ (pivot_2 < rows_pre) ” 
  &&  “ (0 <= tmp_rhs) ” 
  &&  “ (tmp_rhs <= 1) ” 
  &&  “ (0 <= (r + 1 )) ” 
  &&  “ ((r + 1 ) <= rows_pre) ” 
  &&  “ (Eliminating rows_pre cols_pre mm bb elmat elrhs rank_2 col_2 pp (r + 1 ) ) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp ) ” 
  &&  “ ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre ) ” 
  &&  “ ((Zlength (elmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary elmat ) ” 
  &&  “ ((Zlength (elrhs)) = rows_pre) ” 
  &&  “ (Binary elrhs ) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) elmat )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat_2: (@list Z)) (elrhs_2: (@list Z)) (rank_2: Z) (col_2: Z) (pivot_2: Z) (tmp_rhs: Z) (r: Z) (PreH1 : ((Z.land (Znth ((r * cols_pre ) + col_2 ) elmat_2 0) 1) = 0)) (PreH2 : (r <> rank_2)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank_2)) (PreH9 : (rank_2 < rows_pre)) (PreH10 : (0 <= col_2)) (PreH11 : (col_2 < cols_pre)) (PreH12 : (rank_2 <= pivot_2)) (PreH13 : (pivot_2 < rows_pre)) (PreH14 : (0 <= tmp_rhs)) (PreH15 : (tmp_rhs <= 1)) (PreH16 : (0 <= r)) (PreH17 : (r < rows_pre)) (PreH18 : (0 <= ((r * cols_pre ) + col_2 ))) (PreH19 : (((r * cols_pre ) + col_2 ) < (rows_pre * cols_pre ))) (PreH20 : (Eliminating rows_pre cols_pre mm bb elmat_2 elrhs_2 rank_2 col_2 pp r )) (PreH21 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH22 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH23 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH24 : (Binary mat )) (PreH25 : ((Zlength (rr)) = rows_pre)) (PreH26 : (Binary rr )) (PreH27 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH28 : (Binary swapped )) (PreH29 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH30 : ((Zlength (elmat_2)) = (rows_pre * cols_pre ))) (PreH31 : (Binary elmat_2 )) (PreH32 : ((Zlength (elrhs_2)) = rows_pre)) (PreH33 : (Binary elrhs_2 )) ,
  TT && emp 
|--
  EX (rank: Z)  (col: Z)  (pivot: Z) ,
  “ (0 <= (r + 1 )) ” 
  &&  “ ((r + 1 ) <= (Zlength (rr))) ” 
  &&  “ (Eliminating (Zlength (rr)) cols_pre mm bb elmat_2 elrhs_2 rank_2 col_2 pp (r + 1 ) ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < (Zlength (rr))) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < (Zlength (rr))) ” 
  &&  “ (Gauss (Zlength (rr)) cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ (SwapProgress (Zlength (rr)) cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_17 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank_2: Z) (col_2: Z) (pivot_2: Z) (swapped: (@list Z)) (elmat_2: (@list Z)) (elrhs_2: (@list Z)) (r: Z) (tmp_rhs: Z) (pivot: Z) (col: Z) (rank: Z) (PreH1 : (r >= rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= tmp_rhs)) (PreH14 : (tmp_rhs <= 1)) (PreH15 : (0 <= r)) (PreH16 : (r <= rows_pre)) (PreH17 : (Eliminating rows_pre cols_pre mm bb elmat_2 elrhs_2 rank col pp r )) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH19 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH20 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH21 : (Binary mat )) (PreH22 : ((Zlength (rr)) = rows_pre)) (PreH23 : (Binary rr )) (PreH24 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH25 : (Binary swapped )) (PreH26 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH27 : ((Zlength (elmat_2)) = (rows_pre * cols_pre ))) (PreH28 : (Binary elmat_2 )) (PreH29 : ((Zlength (elrhs_2)) = rows_pre)) (PreH30 : (Binary elrhs_2 )) (PreH31 : (1 <= rows_pre)) (PreH32 : (rows_pre <= 100)) (PreH33 : (1 <= cols_pre)) (PreH34 : (cols_pre <= 100)) (PreH35 : (Inputs rows_pre cols_pre mm bb )) (PreH36 : (0 <= rank_2)) (PreH37 : (rank_2 < rows_pre)) (PreH38 : (0 <= col_2)) (PreH39 : (col_2 < cols_pre)) (PreH40 : (rank_2 <= pivot_2)) (PreH41 : (pivot_2 < rows_pre)) (PreH42 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH43 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH44 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH45 : (Binary swapped )) (PreH46 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH47 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH48 : (Binary swapped )) (PreH49 : ((Zlength (rr)) = rows_pre)) (PreH50 : (Binary rr )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) elmat_2 )
  **  (IntArray.full rhs_pre rows_pre elrhs_2 )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  EX (elmat: (@list Z))  (elrhs: (@list Z)) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= tmp_rhs) ” 
  &&  “ (tmp_rhs <= 1) ” 
  &&  “ (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp rows_pre ) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (elmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary elmat ) ” 
  &&  “ ((Zlength (elrhs)) = rows_pre) ” 
  &&  “ (Binary elrhs ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) elmat )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank_2: Z) (col_2: Z) (pivot_2: Z) (swapped: (@list Z)) (elmat_2: (@list Z)) (elrhs_2: (@list Z)) (r: Z) (tmp_rhs: Z) (pivot: Z) (col: Z) (rank: Z) (PreH1 : (r >= rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= tmp_rhs)) (PreH14 : (tmp_rhs <= 1)) (PreH15 : (0 <= r)) (PreH16 : (r <= rows_pre)) (PreH17 : (Eliminating rows_pre cols_pre mm bb elmat_2 elrhs_2 rank col pp r )) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH19 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH20 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH21 : (Binary mat )) (PreH22 : ((Zlength (rr)) = rows_pre)) (PreH23 : (Binary rr )) (PreH24 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH25 : (Binary swapped )) (PreH26 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH27 : ((Zlength (elmat_2)) = (rows_pre * cols_pre ))) (PreH28 : (Binary elmat_2 )) (PreH29 : ((Zlength (elrhs_2)) = rows_pre)) (PreH30 : (Binary elrhs_2 )) (PreH31 : (1 <= rows_pre)) (PreH32 : (rows_pre <= 100)) (PreH33 : (1 <= cols_pre)) (PreH34 : (cols_pre <= 100)) (PreH35 : (Inputs rows_pre cols_pre mm bb )) (PreH36 : (0 <= rank_2)) (PreH37 : (rank_2 < rows_pre)) (PreH38 : (0 <= col_2)) (PreH39 : (col_2 < cols_pre)) (PreH40 : (rank_2 <= pivot_2)) (PreH41 : (pivot_2 < rows_pre)) (PreH42 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH43 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH44 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH45 : (Binary swapped )) (PreH46 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH47 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH48 : (Binary swapped )) (PreH49 : ((Zlength (rr)) = rows_pre)) (PreH50 : (Binary rr )) ,
  TT && emp 
|--
  “ (Eliminating rows_pre cols_pre mm bb elmat_2 elrhs_2 rank col pp rows_pre ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_17_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank_2: Z) (col_2: Z) (pivot_2: Z) (swapped: (@list Z)) (elmat_2: (@list Z)) (elrhs_2: (@list Z)) (r: Z) (tmp_rhs: Z) (pivot: Z) (col: Z) (rank: Z) (PreH1 : (r >= rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= tmp_rhs)) (PreH14 : (tmp_rhs <= 1)) (PreH15 : (0 <= r)) (PreH16 : (r <= rows_pre)) (PreH17 : (Eliminating rows_pre cols_pre mm bb elmat_2 elrhs_2 rank col pp r )) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH19 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH20 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH21 : (Binary mat )) (PreH22 : ((Zlength (rr)) = rows_pre)) (PreH23 : (Binary rr )) (PreH24 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH25 : (Binary swapped )) (PreH26 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH27 : ((Zlength (elmat_2)) = (rows_pre * cols_pre ))) (PreH28 : (Binary elmat_2 )) (PreH29 : ((Zlength (elrhs_2)) = rows_pre)) (PreH30 : (Binary elrhs_2 )) (PreH31 : (1 <= rows_pre)) (PreH32 : (rows_pre <= 100)) (PreH33 : (1 <= cols_pre)) (PreH34 : (cols_pre <= 100)) (PreH35 : (Inputs rows_pre cols_pre mm bb )) (PreH36 : (0 <= rank_2)) (PreH37 : (rank_2 < rows_pre)) (PreH38 : (0 <= col_2)) (PreH39 : (col_2 < cols_pre)) (PreH40 : (rank_2 <= pivot_2)) (PreH41 : (pivot_2 < rows_pre)) (PreH42 : (Gauss rows_pre cols_pre mm bb mat rr rank_2 col_2 pp )) (PreH43 : ((Znth (((pivot_2 * cols_pre ) + col_2 )) (mat) (0)) = 1)) (PreH44 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH45 : (Binary swapped )) (PreH46 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank_2 pivot_2 cols_pre )) (PreH47 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH48 : (Binary swapped )) (PreH49 : ((Zlength (rr)) = rows_pre)) (PreH50 : (Binary rr )) ,
  (Eliminating rows_pre cols_pre mm bb elmat_2 elrhs_2 rank col pp rows_pre )
.

Definition algoveri_linearsys_gf2_entail_wit_18_1 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat_2: (@list Z)) (rr_2: (@list Z)) (pp_2: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= tmp_rhs)) (PreH13 : (tmp_rhs <= 1)) (PreH14 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp_2 rows_pre )) (PreH15 : (Gauss rows_pre cols_pre mm bb mat_2 rr_2 rank col pp_2 )) (PreH16 : ((Znth (((pivot * cols_pre ) + col )) (mat_2) (0)) = 1)) (PreH17 : ((Zlength (mat_2)) = (rows_pre * cols_pre ))) (PreH18 : (Binary mat_2 )) (PreH19 : ((Zlength (rr_2)) = rows_pre)) (PreH20 : (Binary rr_2 )) (PreH21 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH22 : (Binary swapped )) (PreH23 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat_2)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH24 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH25 : (Binary elmat )) (PreH26 : ((Zlength (elrhs)) = rows_pre)) (PreH27 : (Binary elrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) elmat )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  EX (mat: (@list Z))  (rr: (@list Z))  (pp: PivotMap) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= (rank + 1 )) ” 
  &&  “ ((rank + 1 ) <= rows_pre) ” 
  &&  “ (0 <= (col + 1 )) ” 
  &&  “ ((col + 1 ) <= cols_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr (rank + 1 ) (col + 1 ) pp ) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat_2: (@list Z)) (rr_2: (@list Z)) (pp_2: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= tmp_rhs)) (PreH13 : (tmp_rhs <= 1)) (PreH14 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp_2 rows_pre )) (PreH15 : (Gauss rows_pre cols_pre mm bb mat_2 rr_2 rank col pp_2 )) (PreH16 : ((Znth (((pivot * cols_pre ) + col )) (mat_2) (0)) = 1)) (PreH17 : ((Zlength (mat_2)) = (rows_pre * cols_pre ))) (PreH18 : (Binary mat_2 )) (PreH19 : ((Zlength (rr_2)) = rows_pre)) (PreH20 : (Binary rr_2 )) (PreH21 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH22 : (Binary swapped )) (PreH23 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat_2)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH24 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH25 : (Binary elmat )) (PreH26 : ((Zlength (elrhs)) = rows_pre)) (PreH27 : (Binary elrhs )) ,
  TT && emp 
|--
  EX (pp: PivotMap) ,
  “ (0 <= (rank + 1 )) ” 
  &&  “ ((rank + 1 ) <= (Zlength (rr_2))) ” 
  &&  “ (0 <= (col + 1 )) ” 
  &&  “ ((col + 1 ) <= cols_pre) ” 
  &&  “ (Gauss (Zlength (rr_2)) cols_pre mm bb elmat elrhs (rank + 1 ) (col + 1 ) pp ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_18_2 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat_2: (@list Z)) (rr_2: (@list Z)) (pp_2: PivotMap) (rank: Z) (col: Z) (pivot: Z) (PreH1 : (pivot < 0)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (Gauss rows_pre cols_pre mm bb mat_2 rr_2 rank col pp_2 )) (PreH12 : (pivot = (-1))) (PreH13 : (ColumnZero cols_pre mat_2 col rank rows_pre )) (PreH14 : ((Zlength (mat_2)) = (rows_pre * cols_pre ))) (PreH15 : (Binary mat_2 )) (PreH16 : ((Zlength (rr_2)) = rows_pre)) (PreH17 : (Binary rr_2 )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat_2 )
  **  (IntArray.full rhs_pre rows_pre rr_2 )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  EX (mat: (@list Z))  (rr: (@list Z))  (pp: PivotMap) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (0 <= (col + 1 )) ” 
  &&  “ ((col + 1 ) <= cols_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank (col + 1 ) pp ) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat_2: (@list Z)) (rr_2: (@list Z)) (pp_2: PivotMap) (rank: Z) (col: Z) (pivot: Z) (PreH1 : (pivot < 0)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (Gauss rows_pre cols_pre mm bb mat_2 rr_2 rank col pp_2 )) (PreH12 : (pivot = (-1))) (PreH13 : (ColumnZero cols_pre mat_2 col rank rows_pre )) (PreH14 : ((Zlength (mat_2)) = (rows_pre * cols_pre ))) (PreH15 : (Binary mat_2 )) (PreH16 : ((Zlength (rr_2)) = rows_pre)) (PreH17 : (Binary rr_2 )) ,
  TT && emp 
|--
  EX (pp: PivotMap) ,
  “ (rank <= (Zlength (rr_2))) ” 
  &&  “ (0 <= (col + 1 )) ” 
  &&  “ ((col + 1 ) <= cols_pre) ” 
  &&  “ (Gauss (Zlength (rr_2)) cols_pre mm bb mat_2 rr_2 rank (col + 1 ) pp ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_19_1 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (col: Z) (rank: Z) (PreH1 : (col >= cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col <= cols_pre)) (PreH11 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH12 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH13 : (Binary mat )) (PreH14 : ((Zlength (rr)) = rows_pre)) (PreH15 : (Binary rr )) (PreH16 : (1 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : (1 <= cols_pre)) (PreH19 : (cols_pre <= 100)) (PreH20 : (Inputs rows_pre cols_pre mm bb )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  EX (finalmat: (@list Z))  (finalrhs: (@list Z))  (pivots: PivotMap) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (col: Z) (rank: Z) (PreH1 : (col >= cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col <= cols_pre)) (PreH11 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH12 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH13 : (Binary mat )) (PreH14 : ((Zlength (rr)) = rows_pre)) (PreH15 : (Binary rr )) (PreH16 : (1 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : (1 <= cols_pre)) (PreH19 : (cols_pre <= 100)) (PreH20 : (Inputs rows_pre cols_pre mm bb )) ,
  TT && emp 
|--
  EX (pivots: PivotMap) ,
  “ (1 <= (Zlength (rr))) ” 
  &&  “ ((Zlength (rr)) <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs (Zlength (rr)) cols_pre mm bb ) ” 
  &&  “ (Finished (Zlength (rr)) cols_pre mm bb mat rr rank pivots ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_19_2 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (col: Z) (rank: Z) (PreH1 : (rank >= rows_pre)) (PreH2 : (col < cols_pre)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank <= rows_pre)) (PreH10 : (0 <= col)) (PreH11 : (col <= cols_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH14 : (Binary mat )) (PreH15 : ((Zlength (rr)) = rows_pre)) (PreH16 : (Binary rr )) (PreH17 : (1 <= rows_pre)) (PreH18 : (rows_pre <= 100)) (PreH19 : (1 <= cols_pre)) (PreH20 : (cols_pre <= 100)) (PreH21 : (Inputs rows_pre cols_pre mm bb )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  EX (finalmat: (@list Z))  (finalrhs: (@list Z))  (pivots: PivotMap) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (col: Z) (rank: Z) (PreH1 : (rank >= rows_pre)) (PreH2 : (col < cols_pre)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank <= rows_pre)) (PreH10 : (0 <= col)) (PreH11 : (col <= cols_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH14 : (Binary mat )) (PreH15 : ((Zlength (rr)) = rows_pre)) (PreH16 : (Binary rr )) (PreH17 : (1 <= rows_pre)) (PreH18 : (rows_pre <= 100)) (PreH19 : (1 <= cols_pre)) (PreH20 : (cols_pre <= 100)) (PreH21 : (Inputs rows_pre cols_pre mm bb )) ,
  TT && emp 
|--
  EX (pivots: PivotMap) ,
  “ (1 <= (Zlength (rr))) ” 
  &&  “ ((Zlength (rr)) <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs (Zlength (rr)) cols_pre mm bb ) ” 
  &&  “ (Finished (Zlength (rr)) cols_pre mm bb mat rr rank pivots ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_20 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (rank: Z) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= rows_pre)) (PreH8 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH9 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH10 : (Binary finalmat )) (PreH11 : ((Zlength (finalrhs)) = rows_pre)) (PreH12 : (Binary finalrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= cols_pre) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre 0 (Zeros (0)) )
  **  (IntArray.undef_seg solution_pre 0 cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (rank: Z) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= rows_pre)) (PreH8 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH9 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH10 : (Binary finalmat )) (PreH11 : ((Zlength (finalrhs)) = rows_pre)) (PreH12 : (Binary finalrhs )) ,
  TT && emp 
|--
  “ ((Zeros (0)) = (@nil Z)) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_20_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (rank: Z) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= rows_pre)) (PreH8 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH9 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH10 : (Binary finalmat )) (PreH11 : ((Zlength (finalrhs)) = rows_pre)) (PreH12 : (Binary finalrhs )) ,
  ((Zeros (0)) = (@nil Z))
.

Definition algoveri_linearsys_gf2_entail_wit_21 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (rank: Z) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (i: Z) (rank_2: Z) (PreH1 : (i < cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank_2)) (PreH8 : (rank_2 <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH10 : (0 <= i)) (PreH11 : (i <= cols_pre)) (PreH12 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH13 : (Binary finalmat )) (PreH14 : ((Zlength (finalrhs)) = rows_pre)) (PreH15 : (Binary finalrhs )) (PreH16 : (1 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : (1 <= cols_pre)) (PreH19 : (cols_pre <= 100)) (PreH20 : (Inputs rows_pre cols_pre mm bb )) (PreH21 : (0 <= rank)) (PreH22 : (rank <= rows_pre)) (PreH23 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH24 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH25 : (Binary finalmat )) (PreH26 : ((Zlength (finalrhs)) = rows_pre)) (PreH27 : (Binary finalrhs )) ,
  (IntArray.full solution_pre (i + 1 ) (app ((Zeros (i))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg solution_pre (i + 1 ) cols_pre )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank_2) ” 
  &&  “ (rank_2 <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= cols_pre) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre (i + 1 ) (Zeros ((i + 1 ))) )
  **  (IntArray.undef_seg solution_pre (i + 1 ) cols_pre )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (rank: Z) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (i: Z) (rank_2: Z) (PreH1 : (i < cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank_2)) (PreH8 : (rank_2 <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH10 : (0 <= i)) (PreH11 : (i <= cols_pre)) (PreH12 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH13 : (Binary finalmat )) (PreH14 : ((Zlength (finalrhs)) = rows_pre)) (PreH15 : (Binary finalrhs )) (PreH16 : (1 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : (1 <= cols_pre)) (PreH19 : (cols_pre <= 100)) (PreH20 : (Inputs rows_pre cols_pre mm bb )) (PreH21 : (0 <= rank)) (PreH22 : (rank <= rows_pre)) (PreH23 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH24 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH25 : (Binary finalmat )) (PreH26 : ((Zlength (finalrhs)) = rows_pre)) (PreH27 : (Binary finalrhs )) ,
  TT && emp 
|--
  “ ((app ((Zeros (i))) ((cons (0) ((@nil Z))))) = (Zeros ((i + 1 )))) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_21_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (rank: Z) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (i: Z) (rank_2: Z) (PreH1 : (i < cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank_2)) (PreH8 : (rank_2 <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH10 : (0 <= i)) (PreH11 : (i <= cols_pre)) (PreH12 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH13 : (Binary finalmat )) (PreH14 : ((Zlength (finalrhs)) = rows_pre)) (PreH15 : (Binary finalrhs )) (PreH16 : (1 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : (1 <= cols_pre)) (PreH19 : (cols_pre <= 100)) (PreH20 : (Inputs rows_pre cols_pre mm bb )) (PreH21 : (0 <= rank)) (PreH22 : (rank <= rows_pre)) (PreH23 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH24 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH25 : (Binary finalmat )) (PreH26 : ((Zlength (finalrhs)) = rows_pre)) (PreH27 : (Binary finalrhs )) ,
  ((app ((Zeros (i))) ((cons (0) ((@nil Z))))) = (Zeros ((i + 1 ))))
.

Definition algoveri_linearsys_gf2_entail_wit_22 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (rank_2: Z) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (i: Z) (rank: Z) (PreH1 : (i >= cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH10 : (0 <= i)) (PreH11 : (i <= cols_pre)) (PreH12 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH13 : (Binary finalmat )) (PreH14 : ((Zlength (finalrhs)) = rows_pre)) (PreH15 : (Binary finalrhs )) (PreH16 : (1 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : (1 <= cols_pre)) (PreH19 : (cols_pre <= 100)) (PreH20 : (Inputs rows_pre cols_pre mm bb )) (PreH21 : (0 <= rank_2)) (PreH22 : (rank_2 <= rows_pre)) (PreH23 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH24 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH25 : (Binary finalmat )) (PreH26 : ((Zlength (finalrhs)) = rows_pre)) (PreH27 : (Binary finalrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre i (Zeros (i)) )
  **  (IntArray.undef_seg solution_pre i cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre (Zeros (cols_pre)) )
) \/
(
forall (solution_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (rank_2: Z) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (i: Z) (rank: Z) (PreH1 : (i >= cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH10 : (0 <= i)) (PreH11 : (i <= cols_pre)) (PreH12 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH13 : (Binary finalmat )) (PreH14 : ((Zlength (finalrhs)) = rows_pre)) (PreH15 : (Binary finalrhs )) (PreH16 : (1 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : (1 <= cols_pre)) (PreH19 : (cols_pre <= 100)) (PreH20 : (Inputs rows_pre cols_pre mm bb )) (PreH21 : (0 <= rank_2)) (PreH22 : (rank_2 <= rows_pre)) (PreH23 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH24 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH25 : (Binary finalmat )) (PreH26 : ((Zlength (finalrhs)) = rows_pre)) (PreH27 : (Binary finalrhs )) ,
  (IntArray.full solution_pre i (Zeros (i)) )
|--
  (IntArray.full solution_pre cols_pre (Zeros (cols_pre)) )
).

Definition algoveri_linearsys_gf2_entail_wit_22_split_goal_spatial := 
forall (solution_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (rank_2: Z) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (i: Z) (rank: Z) (PreH1 : (i >= cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH10 : (0 <= i)) (PreH11 : (i <= cols_pre)) (PreH12 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH13 : (Binary finalmat )) (PreH14 : ((Zlength (finalrhs)) = rows_pre)) (PreH15 : (Binary finalrhs )) (PreH16 : (1 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : (1 <= cols_pre)) (PreH19 : (cols_pre <= 100)) (PreH20 : (Inputs rows_pre cols_pre mm bb )) (PreH21 : (0 <= rank_2)) (PreH22 : (rank_2 <= rows_pre)) (PreH23 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH24 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH25 : (Binary finalmat )) (PreH26 : ((Zlength (finalrhs)) = rows_pre)) (PreH27 : (Binary finalrhs )) ,
  (IntArray.full solution_pre i (Zeros (i)) )
|--
  (IntArray.full solution_pre cols_pre (Zeros (cols_pre)) )
.

Definition algoveri_linearsys_gf2_entail_wit_23 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= rows_pre)) (PreH8 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH9 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH10 : (Binary finalmat )) (PreH11 : ((Zlength (finalrhs)) = rows_pre)) (PreH12 : (Binary finalrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre (Zeros (cols_pre)) )
|--
  EX (ss: (@list Z)) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots 0 ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= rows_pre)) (PreH8 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH9 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH10 : (Binary finalmat )) (PreH11 : ((Zlength (finalrhs)) = rows_pre)) (PreH12 : (Binary finalrhs )) ,
  TT && emp 
|--
  “ (OutputState rows_pre cols_pre mm bb finalmat finalrhs (Zeros (cols_pre)) rank pivots 0 ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_23_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= rows_pre)) (PreH8 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH9 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH10 : (Binary finalmat )) (PreH11 : ((Zlength (finalrhs)) = rows_pre)) (PreH12 : (Binary finalrhs )) ,
  (OutputState rows_pre cols_pre mm bb finalmat finalrhs (Zeros (cols_pre)) rank pivots 0 )
.

Definition algoveri_linearsys_gf2_entail_wit_24 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank: Z) (r: Z) (rank_2: Z) (ss: (@list Z)) (PreH1 : (r < rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank_2)) (PreH8 : (rank_2 <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH10 : (0 <= r)) (PreH11 : (r <= rows_pre)) (PreH12 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_2 pivots r )) (PreH13 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH14 : (Binary finalmat )) (PreH15 : ((Zlength (finalrhs)) = rows_pre)) (PreH16 : (Binary finalrhs )) (PreH17 : (1 <= rows_pre)) (PreH18 : (rows_pre <= 100)) (PreH19 : (1 <= cols_pre)) (PreH20 : (cols_pre <= 100)) (PreH21 : (Inputs rows_pre cols_pre mm bb )) (PreH22 : (0 <= rank)) (PreH23 : (rank <= rows_pre)) (PreH24 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH25 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH26 : (Binary finalmat )) (PreH27 : ((Zlength (finalrhs)) = rows_pre)) (PreH28 : (Binary finalrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank_2) ” 
  &&  “ (rank_2 <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= cols_pre) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_2 pivots r ) ” 
  &&  “ (RowZero cols_pre finalmat r 0 ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank_2) ” 
  &&  “ (rank_2 <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r <= rows_pre) ” 
  &&  “ (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_2 pivots r ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank: Z) (r: Z) (rank_2: Z) (ss: (@list Z)) (PreH1 : (r < rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank_2)) (PreH8 : (rank_2 <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH10 : (0 <= r)) (PreH11 : (r <= rows_pre)) (PreH12 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_2 pivots r )) (PreH13 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH14 : (Binary finalmat )) (PreH15 : ((Zlength (finalrhs)) = rows_pre)) (PreH16 : (Binary finalrhs )) (PreH17 : (1 <= rows_pre)) (PreH18 : (rows_pre <= 100)) (PreH19 : (1 <= cols_pre)) (PreH20 : (cols_pre <= 100)) (PreH21 : (Inputs rows_pre cols_pre mm bb )) (PreH22 : (0 <= rank)) (PreH23 : (rank <= rows_pre)) (PreH24 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH25 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH26 : (Binary finalmat )) (PreH27 : ((Zlength (finalrhs)) = rows_pre)) (PreH28 : (Binary finalrhs )) ,
  TT && emp 
|--
  “ (RowZero cols_pre finalmat r 0 ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_24_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank: Z) (r: Z) (rank_2: Z) (ss: (@list Z)) (PreH1 : (r < rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank_2)) (PreH8 : (rank_2 <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH10 : (0 <= r)) (PreH11 : (r <= rows_pre)) (PreH12 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_2 pivots r )) (PreH13 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH14 : (Binary finalmat )) (PreH15 : ((Zlength (finalrhs)) = rows_pre)) (PreH16 : (Binary finalrhs )) (PreH17 : (1 <= rows_pre)) (PreH18 : (rows_pre <= 100)) (PreH19 : (1 <= cols_pre)) (PreH20 : (cols_pre <= 100)) (PreH21 : (Inputs rows_pre cols_pre mm bb )) (PreH22 : (0 <= rank)) (PreH23 : (rank <= rows_pre)) (PreH24 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH25 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH26 : (Binary finalmat )) (PreH27 : ((Zlength (finalrhs)) = rows_pre)) (PreH28 : (Binary finalrhs )) ,
  (RowZero cols_pre finalmat r 0 )
.

Definition algoveri_linearsys_gf2_entail_wit_25 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank_2: Z) (r_2: Z) (rank_3: Z) (ss: (@list Z)) (pivot_col: Z) (c: Z) (r: Z) (rank: Z) (PreH1 : (c < cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH10 : (0 <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c <= cols_pre)) (PreH14 : (pivot_col = (-1))) (PreH15 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH16 : (RowZero cols_pre finalmat r c )) (PreH17 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary finalmat )) (PreH19 : ((Zlength (finalrhs)) = rows_pre)) (PreH20 : (Binary finalrhs )) (PreH21 : (r_2 < rows_pre)) (PreH22 : (1 <= rows_pre)) (PreH23 : (rows_pre <= 100)) (PreH24 : (1 <= cols_pre)) (PreH25 : (cols_pre <= 100)) (PreH26 : (Inputs rows_pre cols_pre mm bb )) (PreH27 : (0 <= rank_3)) (PreH28 : (rank_3 <= rows_pre)) (PreH29 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_3 pivots )) (PreH30 : (0 <= r_2)) (PreH31 : (r_2 <= rows_pre)) (PreH32 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_3 pivots r_2 )) (PreH33 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH34 : (Binary finalmat )) (PreH35 : ((Zlength (finalrhs)) = rows_pre)) (PreH36 : (Binary finalrhs )) (PreH37 : (1 <= rows_pre)) (PreH38 : (rows_pre <= 100)) (PreH39 : (1 <= cols_pre)) (PreH40 : (cols_pre <= 100)) (PreH41 : (Inputs rows_pre cols_pre mm bb )) (PreH42 : (0 <= rank_2)) (PreH43 : (rank_2 <= rows_pre)) (PreH44 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH45 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH46 : (Binary finalmat )) (PreH47 : ((Zlength (finalrhs)) = rows_pre)) (PreH48 : (Binary finalrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c < cols_pre) ” 
  &&  “ (pivot_col = (-1)) ” 
  &&  “ (0 <= ((r * cols_pre ) + c )) ” 
  &&  “ (((r * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r ) ” 
  &&  “ (RowZero cols_pre finalmat r c ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank_2: Z) (r_2: Z) (rank_3: Z) (ss: (@list Z)) (pivot_col: Z) (c: Z) (r: Z) (rank: Z) (PreH1 : (c < cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH10 : (0 <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c <= cols_pre)) (PreH14 : (pivot_col = (-1))) (PreH15 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH16 : (RowZero cols_pre finalmat r c )) (PreH17 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary finalmat )) (PreH19 : ((Zlength (finalrhs)) = rows_pre)) (PreH20 : (Binary finalrhs )) (PreH21 : (r_2 < rows_pre)) (PreH22 : (1 <= rows_pre)) (PreH23 : (rows_pre <= 100)) (PreH24 : (1 <= cols_pre)) (PreH25 : (cols_pre <= 100)) (PreH26 : (Inputs rows_pre cols_pre mm bb )) (PreH27 : (0 <= rank_3)) (PreH28 : (rank_3 <= rows_pre)) (PreH29 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_3 pivots )) (PreH30 : (0 <= r_2)) (PreH31 : (r_2 <= rows_pre)) (PreH32 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_3 pivots r_2 )) (PreH33 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH34 : (Binary finalmat )) (PreH35 : ((Zlength (finalrhs)) = rows_pre)) (PreH36 : (Binary finalrhs )) (PreH37 : (1 <= rows_pre)) (PreH38 : (rows_pre <= 100)) (PreH39 : (1 <= cols_pre)) (PreH40 : (cols_pre <= 100)) (PreH41 : (Inputs rows_pre cols_pre mm bb )) (PreH42 : (0 <= rank_2)) (PreH43 : (rank_2 <= rows_pre)) (PreH44 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH45 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH46 : (Binary finalmat )) (PreH47 : ((Zlength (finalrhs)) = rows_pre)) (PreH48 : (Binary finalrhs )) ,
  TT && emp 
|--
  “ (((r * cols_pre ) + c ) < (rows_pre * cols_pre )) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_25_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank_2: Z) (r_2: Z) (rank_3: Z) (ss: (@list Z)) (pivot_col: Z) (c: Z) (r: Z) (rank: Z) (PreH1 : (c < cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH10 : (0 <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c <= cols_pre)) (PreH14 : (pivot_col = (-1))) (PreH15 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH16 : (RowZero cols_pre finalmat r c )) (PreH17 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary finalmat )) (PreH19 : ((Zlength (finalrhs)) = rows_pre)) (PreH20 : (Binary finalrhs )) (PreH21 : (r_2 < rows_pre)) (PreH22 : (1 <= rows_pre)) (PreH23 : (rows_pre <= 100)) (PreH24 : (1 <= cols_pre)) (PreH25 : (cols_pre <= 100)) (PreH26 : (Inputs rows_pre cols_pre mm bb )) (PreH27 : (0 <= rank_3)) (PreH28 : (rank_3 <= rows_pre)) (PreH29 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_3 pivots )) (PreH30 : (0 <= r_2)) (PreH31 : (r_2 <= rows_pre)) (PreH32 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_3 pivots r_2 )) (PreH33 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH34 : (Binary finalmat )) (PreH35 : ((Zlength (finalrhs)) = rows_pre)) (PreH36 : (Binary finalrhs )) (PreH37 : (1 <= rows_pre)) (PreH38 : (rows_pre <= 100)) (PreH39 : (1 <= cols_pre)) (PreH40 : (cols_pre <= 100)) (PreH41 : (Inputs rows_pre cols_pre mm bb )) (PreH42 : (0 <= rank_2)) (PreH43 : (rank_2 <= rows_pre)) (PreH44 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH45 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH46 : (Binary finalmat )) (PreH47 : ((Zlength (finalrhs)) = rows_pre)) (PreH48 : (Binary finalrhs )) ,
  (((r * cols_pre ) + c ) < (rows_pre * cols_pre ))
.

Definition algoveri_linearsys_gf2_entail_wit_26 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank_3: Z) (r_2: Z) (c: Z) (pivot_col: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank_3)) (PreH7 : (rank_3 <= rows_pre)) (PreH8 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_3 pivots )) (PreH9 : (0 <= r_2)) (PreH10 : (r_2 < rows_pre)) (PreH11 : (0 <= c)) (PreH12 : (c < cols_pre)) (PreH13 : (pivot_col = (-1))) (PreH14 : (0 <= ((r_2 * cols_pre ) + c ))) (PreH15 : (((r_2 * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_3 pivots r_2 )) (PreH17 : (RowZero cols_pre finalmat r_2 c )) (PreH18 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH19 : (Binary finalmat )) (PreH20 : ((Zlength (finalrhs)) = rows_pre)) (PreH21 : (Binary finalrhs )) (PreH22 : ((Z.land (Znth ((r_2 * cols_pre ) + c ) finalmat 0) 1) = 0)) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  EX (r: Z)  (rank_2: Z)  (rank: Z) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank_3) ” 
  &&  “ (rank_3 <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_3 pivots ) ” 
  &&  “ (0 <= r_2) ” 
  &&  “ (r_2 < rows_pre) ” 
  &&  “ (0 <= (c + 1 )) ” 
  &&  “ ((c + 1 ) <= cols_pre) ” 
  &&  “ (pivot_col = (-1)) ” 
  &&  “ (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_3 pivots r_2 ) ” 
  &&  “ (RowZero cols_pre finalmat r_2 (c + 1 ) ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank_2) ” 
  &&  “ (rank_2 <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r <= rows_pre) ” 
  &&  “ (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_2 pivots r ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank_3: Z) (r_2: Z) (c: Z) (pivot_col: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank_3)) (PreH7 : (rank_3 <= rows_pre)) (PreH8 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_3 pivots )) (PreH9 : (0 <= r_2)) (PreH10 : (r_2 < rows_pre)) (PreH11 : (0 <= c)) (PreH12 : (c < cols_pre)) (PreH13 : (pivot_col = (-1))) (PreH14 : (0 <= ((r_2 * cols_pre ) + c ))) (PreH15 : (((r_2 * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_3 pivots r_2 )) (PreH17 : (RowZero cols_pre finalmat r_2 c )) (PreH18 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH19 : (Binary finalmat )) (PreH20 : ((Zlength (finalrhs)) = rows_pre)) (PreH21 : (Binary finalrhs )) (PreH22 : ((Z.land (Znth ((r_2 * cols_pre ) + c ) finalmat 0) 1) = 0)) ,
  TT && emp 
|--
  EX (r: Z)  (rank_2: Z)  (rank: Z) ,
  “ (0 <= (c + 1 )) ” 
  &&  “ ((c + 1 ) <= cols_pre) ” 
  &&  “ (RowZero cols_pre finalmat r_2 (c + 1 ) ) ” 
  &&  “ (r < (Zlength (finalrhs))) ” 
  &&  “ (0 <= rank_2) ” 
  &&  “ (rank_2 <= (Zlength (finalrhs))) ” 
  &&  “ (Finished (Zlength (finalrhs)) cols_pre mm bb finalmat finalrhs rank_2 pivots ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r <= (Zlength (finalrhs))) ” 
  &&  “ (OutputState (Zlength (finalrhs)) cols_pre mm bb finalmat finalrhs ss rank_2 pivots r ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= (Zlength (finalrhs))) ” 
  &&  “ (Finished (Zlength (finalrhs)) cols_pre mm bb finalmat finalrhs rank pivots ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_27_1 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank_2: Z) (r_2: Z) (rank_3: Z) (ss: (@list Z)) (pivot_col: Z) (c: Z) (r: Z) (rank: Z) (PreH1 : (c >= cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH10 : (0 <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c <= cols_pre)) (PreH14 : (pivot_col = (-1))) (PreH15 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH16 : (RowZero cols_pre finalmat r c )) (PreH17 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary finalmat )) (PreH19 : ((Zlength (finalrhs)) = rows_pre)) (PreH20 : (Binary finalrhs )) (PreH21 : (r_2 < rows_pre)) (PreH22 : (1 <= rows_pre)) (PreH23 : (rows_pre <= 100)) (PreH24 : (1 <= cols_pre)) (PreH25 : (cols_pre <= 100)) (PreH26 : (Inputs rows_pre cols_pre mm bb )) (PreH27 : (0 <= rank_3)) (PreH28 : (rank_3 <= rows_pre)) (PreH29 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_3 pivots )) (PreH30 : (0 <= r_2)) (PreH31 : (r_2 <= rows_pre)) (PreH32 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_3 pivots r_2 )) (PreH33 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH34 : (Binary finalmat )) (PreH35 : ((Zlength (finalrhs)) = rows_pre)) (PreH36 : (Binary finalrhs )) (PreH37 : (1 <= rows_pre)) (PreH38 : (rows_pre <= 100)) (PreH39 : (1 <= cols_pre)) (PreH40 : (cols_pre <= 100)) (PreH41 : (Inputs rows_pre cols_pre mm bb )) (PreH42 : (0 <= rank_2)) (PreH43 : (rank_2 <= rows_pre)) (PreH44 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH45 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH46 : (Binary finalmat )) (PreH47 : ((Zlength (finalrhs)) = rows_pre)) (PreH48 : (Binary finalrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r ) ” 
  &&  “ (pivot_col = (-1)) ” 
  &&  “ (RowZero cols_pre finalmat r cols_pre ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank_2: Z) (r_2: Z) (rank_3: Z) (ss: (@list Z)) (pivot_col: Z) (c: Z) (r: Z) (rank: Z) (PreH1 : (c >= cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH10 : (0 <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c <= cols_pre)) (PreH14 : (pivot_col = (-1))) (PreH15 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH16 : (RowZero cols_pre finalmat r c )) (PreH17 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary finalmat )) (PreH19 : ((Zlength (finalrhs)) = rows_pre)) (PreH20 : (Binary finalrhs )) (PreH21 : (r_2 < rows_pre)) (PreH22 : (1 <= rows_pre)) (PreH23 : (rows_pre <= 100)) (PreH24 : (1 <= cols_pre)) (PreH25 : (cols_pre <= 100)) (PreH26 : (Inputs rows_pre cols_pre mm bb )) (PreH27 : (0 <= rank_3)) (PreH28 : (rank_3 <= rows_pre)) (PreH29 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_3 pivots )) (PreH30 : (0 <= r_2)) (PreH31 : (r_2 <= rows_pre)) (PreH32 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_3 pivots r_2 )) (PreH33 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH34 : (Binary finalmat )) (PreH35 : ((Zlength (finalrhs)) = rows_pre)) (PreH36 : (Binary finalrhs )) (PreH37 : (1 <= rows_pre)) (PreH38 : (rows_pre <= 100)) (PreH39 : (1 <= cols_pre)) (PreH40 : (cols_pre <= 100)) (PreH41 : (Inputs rows_pre cols_pre mm bb )) (PreH42 : (0 <= rank_2)) (PreH43 : (rank_2 <= rows_pre)) (PreH44 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH45 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH46 : (Binary finalmat )) (PreH47 : ((Zlength (finalrhs)) = rows_pre)) (PreH48 : (Binary finalrhs )) ,
  TT && emp 
|--
  “ (RowZero cols_pre finalmat r cols_pre ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_27_1_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank_2: Z) (r_2: Z) (rank_3: Z) (ss: (@list Z)) (pivot_col: Z) (c: Z) (r: Z) (rank: Z) (PreH1 : (c >= cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH10 : (0 <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c <= cols_pre)) (PreH14 : (pivot_col = (-1))) (PreH15 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH16 : (RowZero cols_pre finalmat r c )) (PreH17 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary finalmat )) (PreH19 : ((Zlength (finalrhs)) = rows_pre)) (PreH20 : (Binary finalrhs )) (PreH21 : (r_2 < rows_pre)) (PreH22 : (1 <= rows_pre)) (PreH23 : (rows_pre <= 100)) (PreH24 : (1 <= cols_pre)) (PreH25 : (cols_pre <= 100)) (PreH26 : (Inputs rows_pre cols_pre mm bb )) (PreH27 : (0 <= rank_3)) (PreH28 : (rank_3 <= rows_pre)) (PreH29 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_3 pivots )) (PreH30 : (0 <= r_2)) (PreH31 : (r_2 <= rows_pre)) (PreH32 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_3 pivots r_2 )) (PreH33 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH34 : (Binary finalmat )) (PreH35 : ((Zlength (finalrhs)) = rows_pre)) (PreH36 : (Binary finalrhs )) (PreH37 : (1 <= rows_pre)) (PreH38 : (rows_pre <= 100)) (PreH39 : (1 <= cols_pre)) (PreH40 : (cols_pre <= 100)) (PreH41 : (Inputs rows_pre cols_pre mm bb )) (PreH42 : (0 <= rank_2)) (PreH43 : (rank_2 <= rows_pre)) (PreH44 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH45 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH46 : (Binary finalmat )) (PreH47 : ((Zlength (finalrhs)) = rows_pre)) (PreH48 : (Binary finalrhs )) ,
  (RowZero cols_pre finalmat r cols_pre )
.

Definition algoveri_linearsys_gf2_entail_wit_27_2 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (c: Z) (pivot_col: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= rows_pre)) (PreH8 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH9 : (0 <= r)) (PreH10 : (r < rows_pre)) (PreH11 : (0 <= c)) (PreH12 : (c < cols_pre)) (PreH13 : (pivot_col = (-1))) (PreH14 : (0 <= ((r * cols_pre ) + c ))) (PreH15 : (((r * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH17 : (RowZero cols_pre finalmat r c )) (PreH18 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH19 : (Binary finalmat )) (PreH20 : ((Zlength (finalrhs)) = rows_pre)) (PreH21 : (Binary finalrhs )) (PreH22 : ((Z.land (Znth ((r * cols_pre ) + c ) finalmat 0) 1) <> 0)) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r ) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c < cols_pre) ” 
  &&  “ (RowZero cols_pre finalmat r c ) ” 
  &&  “ ((Znth (((r * cols_pre ) + c )) (finalmat) (0)) = 1) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (c: Z) (pivot_col: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= rows_pre)) (PreH8 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH9 : (0 <= r)) (PreH10 : (r < rows_pre)) (PreH11 : (0 <= c)) (PreH12 : (c < cols_pre)) (PreH13 : (pivot_col = (-1))) (PreH14 : (0 <= ((r * cols_pre ) + c ))) (PreH15 : (((r * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH17 : (RowZero cols_pre finalmat r c )) (PreH18 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH19 : (Binary finalmat )) (PreH20 : ((Zlength (finalrhs)) = rows_pre)) (PreH21 : (Binary finalrhs )) (PreH22 : ((Z.land (Znth ((r * cols_pre ) + c ) finalmat 0) 1) <> 0)) ,
  TT && emp 
|--
  “ ((Znth (((r * cols_pre ) + c )) (finalmat) (0)) = 1) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_27_2_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (c: Z) (pivot_col: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= rows_pre)) (PreH8 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH9 : (0 <= r)) (PreH10 : (r < rows_pre)) (PreH11 : (0 <= c)) (PreH12 : (c < cols_pre)) (PreH13 : (pivot_col = (-1))) (PreH14 : (0 <= ((r * cols_pre ) + c ))) (PreH15 : (((r * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH17 : (RowZero cols_pre finalmat r c )) (PreH18 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH19 : (Binary finalmat )) (PreH20 : ((Zlength (finalrhs)) = rows_pre)) (PreH21 : (Binary finalrhs )) (PreH22 : ((Z.land (Znth ((r * cols_pre ) + c ) finalmat 0) 1) <> 0)) ,
  ((Znth (((r * cols_pre ) + c )) (finalmat) (0)) = 1)
.

Definition algoveri_linearsys_gf2_entail_wit_28_1 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss_2: (@list Z)) (rank_2: Z) (r: Z) (pivot_col: Z) (PreH1 : (pivot_col >= 0)) (PreH2 : (pivot_col >= 0)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank_2)) (PreH9 : (rank_2 <= rows_pre)) (PreH10 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH11 : (0 <= r)) (PreH12 : (r < rows_pre)) (PreH13 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss_2 rank_2 pivots r )) (PreH14 : (0 <= pivot_col)) (PreH15 : (pivot_col < cols_pre)) (PreH16 : (RowZero cols_pre finalmat r pivot_col )) (PreH17 : ((Znth (((r * cols_pre ) + pivot_col )) (finalmat) (0)) = 1)) (PreH18 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH19 : (Binary finalmat )) (PreH20 : ((Zlength (finalrhs)) = rows_pre)) (PreH21 : (Binary finalrhs )) ,
  (IntArray.full solution_pre cols_pre (replace_Znth (pivot_col) ((Z.land (Znth r finalrhs 0) 1)) (ss_2)) )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
|--
  EX (ss: (@list Z))  (rank: Z) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank_2) ” 
  &&  “ (rank_2 <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots ) ” 
  &&  “ (0 <= (r + 1 )) ” 
  &&  “ ((r + 1 ) <= rows_pre) ” 
  &&  “ (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_2 pivots (r + 1 ) ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss_2: (@list Z)) (rank_2: Z) (r: Z) (pivot_col: Z) (PreH1 : (pivot_col >= 0)) (PreH2 : (pivot_col >= 0)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank_2)) (PreH9 : (rank_2 <= rows_pre)) (PreH10 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH11 : (0 <= r)) (PreH12 : (r < rows_pre)) (PreH13 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss_2 rank_2 pivots r )) (PreH14 : (0 <= pivot_col)) (PreH15 : (pivot_col < cols_pre)) (PreH16 : (RowZero cols_pre finalmat r pivot_col )) (PreH17 : ((Znth (((r * cols_pre ) + pivot_col )) (finalmat) (0)) = 1)) (PreH18 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH19 : (Binary finalmat )) (PreH20 : ((Zlength (finalrhs)) = rows_pre)) (PreH21 : (Binary finalrhs )) ,
  TT && emp 
|--
  EX (rank: Z) ,
  “ (0 <= (r + 1 )) ” 
  &&  “ ((r + 1 ) <= (Zlength (finalrhs))) ” 
  &&  “ (OutputState (Zlength (finalrhs)) cols_pre mm bb finalmat finalrhs (replace_Znth (pivot_col) ((Z.land (Znth r finalrhs 0) 1)) (ss_2)) rank_2 pivots (r + 1 ) ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= (Zlength (finalrhs))) ” 
  &&  “ (Finished (Zlength (finalrhs)) cols_pre mm bb finalmat finalrhs rank pivots ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_entail_wit_28_2 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss_2: (@list Z)) (rank_2: Z) (r: Z) (pivot_col: Z) (PreH1 : (pivot_col < 0)) (PreH2 : ((Z.land (Znth r finalrhs 0) 1) = 0)) (PreH3 : (pivot_col < 0)) (PreH4 : (1 <= rows_pre)) (PreH5 : (rows_pre <= 100)) (PreH6 : (1 <= cols_pre)) (PreH7 : (cols_pre <= 100)) (PreH8 : (Inputs rows_pre cols_pre mm bb )) (PreH9 : (0 <= rank_2)) (PreH10 : (rank_2 <= rows_pre)) (PreH11 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH12 : (0 <= r)) (PreH13 : (r < rows_pre)) (PreH14 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss_2 rank_2 pivots r )) (PreH15 : (pivot_col = (-1))) (PreH16 : (RowZero cols_pre finalmat r cols_pre )) (PreH17 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary finalmat )) (PreH19 : ((Zlength (finalrhs)) = rows_pre)) (PreH20 : (Binary finalrhs )) ,
  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full solution_pre cols_pre ss_2 )
|--
  EX (ss: (@list Z))  (rank: Z) ,
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank_2) ” 
  &&  “ (rank_2 <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots ) ” 
  &&  “ (0 <= (r + 1 )) ” 
  &&  “ ((r + 1 ) <= rows_pre) ” 
  &&  “ (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank_2 pivots (r + 1 ) ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss_2: (@list Z)) (rank_2: Z) (r: Z) (pivot_col: Z) (PreH1 : (pivot_col < 0)) (PreH2 : ((Z.land (Znth r finalrhs 0) 1) = 0)) (PreH3 : (pivot_col < 0)) (PreH4 : (1 <= rows_pre)) (PreH5 : (rows_pre <= 100)) (PreH6 : (1 <= cols_pre)) (PreH7 : (cols_pre <= 100)) (PreH8 : (Inputs rows_pre cols_pre mm bb )) (PreH9 : (0 <= rank_2)) (PreH10 : (rank_2 <= rows_pre)) (PreH11 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH12 : (0 <= r)) (PreH13 : (r < rows_pre)) (PreH14 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss_2 rank_2 pivots r )) (PreH15 : (pivot_col = (-1))) (PreH16 : (RowZero cols_pre finalmat r cols_pre )) (PreH17 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary finalmat )) (PreH19 : ((Zlength (finalrhs)) = rows_pre)) (PreH20 : (Binary finalrhs )) ,
  TT && emp 
|--
  EX (rank: Z) ,
  “ (0 <= (r + 1 )) ” 
  &&  “ ((r + 1 ) <= (Zlength (finalrhs))) ” 
  &&  “ (OutputState (Zlength (finalrhs)) cols_pre mm bb finalmat finalrhs ss_2 rank_2 pivots (r + 1 ) ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= (Zlength (finalrhs))) ” 
  &&  “ (Finished (Zlength (finalrhs)) cols_pre mm bb finalmat finalrhs rank pivots ) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_return_wit_1 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank: Z) (ss_2: (@list Z)) (r: Z) (rank_2: Z) (PreH1 : (r >= rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank_2)) (PreH8 : (rank_2 <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH10 : (0 <= r)) (PreH11 : (r <= rows_pre)) (PreH12 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss_2 rank_2 pivots r )) (PreH13 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH14 : (Binary finalmat )) (PreH15 : ((Zlength (finalrhs)) = rows_pre)) (PreH16 : (Binary finalrhs )) (PreH17 : (1 <= rows_pre)) (PreH18 : (rows_pre <= 100)) (PreH19 : (1 <= cols_pre)) (PreH20 : (cols_pre <= 100)) (PreH21 : (Inputs rows_pre cols_pre mm bb )) (PreH22 : (0 <= rank)) (PreH23 : (rank <= rows_pre)) (PreH24 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH25 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH26 : (Binary finalmat )) (PreH27 : ((Zlength (finalrhs)) = rows_pre)) (PreH28 : (Binary finalrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss_2 )
|--
  EX (ss: (@list Z))  (rr: (@list Z))  (mat: (@list Z)) ,
  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ ((Zlength (ss)) = cols_pre) ” 
  &&  “ (Binary mat ) ” 
  &&  “ (Binary rr ) ” 
  &&  “ (Binary ss ) ” 
  &&  “ (Answer rows_pre cols_pre mm bb ss 1 ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.full solution_pre cols_pre ss )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank: Z) (ss_2: (@list Z)) (r: Z) (rank_2: Z) (PreH1 : (r >= rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank_2)) (PreH8 : (rank_2 <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH10 : (0 <= r)) (PreH11 : (r <= rows_pre)) (PreH12 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss_2 rank_2 pivots r )) (PreH13 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH14 : (Binary finalmat )) (PreH15 : ((Zlength (finalrhs)) = rows_pre)) (PreH16 : (Binary finalrhs )) (PreH17 : (1 <= rows_pre)) (PreH18 : (rows_pre <= 100)) (PreH19 : (1 <= cols_pre)) (PreH20 : (cols_pre <= 100)) (PreH21 : (Inputs rows_pre cols_pre mm bb )) (PreH22 : (0 <= rank)) (PreH23 : (rank <= rows_pre)) (PreH24 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH25 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH26 : (Binary finalmat )) (PreH27 : ((Zlength (finalrhs)) = rows_pre)) (PreH28 : (Binary finalrhs )) ,
  TT && emp 
|--
  “ (Answer rows_pre cols_pre mm bb ss_2 1 ) ” 
  &&  “ (Binary ss_2 ) ” 
  &&  “ ((Zlength (ss_2)) = cols_pre) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_return_wit_1_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank: Z) (ss_2: (@list Z)) (r: Z) (rank_2: Z) (PreH1 : (r >= rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank_2)) (PreH8 : (rank_2 <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH10 : (0 <= r)) (PreH11 : (r <= rows_pre)) (PreH12 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss_2 rank_2 pivots r )) (PreH13 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH14 : (Binary finalmat )) (PreH15 : ((Zlength (finalrhs)) = rows_pre)) (PreH16 : (Binary finalrhs )) (PreH17 : (1 <= rows_pre)) (PreH18 : (rows_pre <= 100)) (PreH19 : (1 <= cols_pre)) (PreH20 : (cols_pre <= 100)) (PreH21 : (Inputs rows_pre cols_pre mm bb )) (PreH22 : (0 <= rank)) (PreH23 : (rank <= rows_pre)) (PreH24 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH25 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH26 : (Binary finalmat )) (PreH27 : ((Zlength (finalrhs)) = rows_pre)) (PreH28 : (Binary finalrhs )) ,
  (Answer rows_pre cols_pre mm bb ss_2 1 )
.

Definition algoveri_linearsys_gf2_return_wit_1_split_goal_2 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank: Z) (ss_2: (@list Z)) (r: Z) (rank_2: Z) (PreH1 : (r >= rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank_2)) (PreH8 : (rank_2 <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH10 : (0 <= r)) (PreH11 : (r <= rows_pre)) (PreH12 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss_2 rank_2 pivots r )) (PreH13 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH14 : (Binary finalmat )) (PreH15 : ((Zlength (finalrhs)) = rows_pre)) (PreH16 : (Binary finalrhs )) (PreH17 : (1 <= rows_pre)) (PreH18 : (rows_pre <= 100)) (PreH19 : (1 <= cols_pre)) (PreH20 : (cols_pre <= 100)) (PreH21 : (Inputs rows_pre cols_pre mm bb )) (PreH22 : (0 <= rank)) (PreH23 : (rank <= rows_pre)) (PreH24 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH25 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH26 : (Binary finalmat )) (PreH27 : ((Zlength (finalrhs)) = rows_pre)) (PreH28 : (Binary finalrhs )) ,
  (Binary ss_2 )
.

Definition algoveri_linearsys_gf2_return_wit_1_split_goal_3 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (rank: Z) (ss_2: (@list Z)) (r: Z) (rank_2: Z) (PreH1 : (r >= rows_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank_2)) (PreH8 : (rank_2 <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH10 : (0 <= r)) (PreH11 : (r <= rows_pre)) (PreH12 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss_2 rank_2 pivots r )) (PreH13 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH14 : (Binary finalmat )) (PreH15 : ((Zlength (finalrhs)) = rows_pre)) (PreH16 : (Binary finalrhs )) (PreH17 : (1 <= rows_pre)) (PreH18 : (rows_pre <= 100)) (PreH19 : (1 <= cols_pre)) (PreH20 : (cols_pre <= 100)) (PreH21 : (Inputs rows_pre cols_pre mm bb )) (PreH22 : (0 <= rank)) (PreH23 : (rank <= rows_pre)) (PreH24 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH25 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH26 : (Binary finalmat )) (PreH27 : ((Zlength (finalrhs)) = rows_pre)) (PreH28 : (Binary finalrhs )) ,
  ((Zlength (ss_2)) = cols_pre)
.

Definition algoveri_linearsys_gf2_return_wit_2 := 
(
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss_2: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : ((Z.land (Znth r finalrhs 0) 1) <> 0)) (PreH2 : (pivot_col < 0)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank <= rows_pre)) (PreH10 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH11 : (0 <= r)) (PreH12 : (r < rows_pre)) (PreH13 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss_2 rank pivots r )) (PreH14 : (pivot_col = (-1))) (PreH15 : (RowZero cols_pre finalmat r cols_pre )) (PreH16 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH17 : (Binary finalmat )) (PreH18 : ((Zlength (finalrhs)) = rows_pre)) (PreH19 : (Binary finalrhs )) ,
  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full solution_pre cols_pre ss_2 )
|--
  EX (ss: (@list Z))  (rr: (@list Z))  (mat: (@list Z)) ,
  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ ((Zlength (ss)) = cols_pre) ” 
  &&  “ (Binary mat ) ” 
  &&  “ (Binary rr ) ” 
  &&  “ (Binary ss ) ” 
  &&  “ (Answer rows_pre cols_pre mm bb ss 0 ) ”
  &&  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.full solution_pre cols_pre ss )
) \/
(
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss_2: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : ((Z.land (Znth r finalrhs 0) 1) <> 0)) (PreH2 : (pivot_col < 0)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank <= rows_pre)) (PreH10 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH11 : (0 <= r)) (PreH12 : (r < rows_pre)) (PreH13 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss_2 rank pivots r )) (PreH14 : (pivot_col = (-1))) (PreH15 : (RowZero cols_pre finalmat r cols_pre )) (PreH16 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH17 : (Binary finalmat )) (PreH18 : ((Zlength (finalrhs)) = rows_pre)) (PreH19 : (Binary finalrhs )) ,
  TT && emp 
|--
  “ (Answer rows_pre cols_pre mm bb ss_2 0 ) ” 
  &&  “ (Binary ss_2 ) ” 
  &&  “ ((Zlength (ss_2)) = cols_pre) ”
  &&  emp
).

Definition algoveri_linearsys_gf2_return_wit_2_split_goal_1 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss_2: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : ((Z.land (Znth r finalrhs 0) 1) <> 0)) (PreH2 : (pivot_col < 0)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank <= rows_pre)) (PreH10 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH11 : (0 <= r)) (PreH12 : (r < rows_pre)) (PreH13 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss_2 rank pivots r )) (PreH14 : (pivot_col = (-1))) (PreH15 : (RowZero cols_pre finalmat r cols_pre )) (PreH16 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH17 : (Binary finalmat )) (PreH18 : ((Zlength (finalrhs)) = rows_pre)) (PreH19 : (Binary finalrhs )) ,
  (Answer rows_pre cols_pre mm bb ss_2 0 )
.

Definition algoveri_linearsys_gf2_return_wit_2_split_goal_2 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss_2: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : ((Z.land (Znth r finalrhs 0) 1) <> 0)) (PreH2 : (pivot_col < 0)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank <= rows_pre)) (PreH10 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH11 : (0 <= r)) (PreH12 : (r < rows_pre)) (PreH13 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss_2 rank pivots r )) (PreH14 : (pivot_col = (-1))) (PreH15 : (RowZero cols_pre finalmat r cols_pre )) (PreH16 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH17 : (Binary finalmat )) (PreH18 : ((Zlength (finalrhs)) = rows_pre)) (PreH19 : (Binary finalrhs )) ,
  (Binary ss_2 )
.

Definition algoveri_linearsys_gf2_return_wit_2_split_goal_3 := 
forall (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss_2: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : ((Z.land (Znth r finalrhs 0) 1) <> 0)) (PreH2 : (pivot_col < 0)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank <= rows_pre)) (PreH10 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH11 : (0 <= r)) (PreH12 : (r < rows_pre)) (PreH13 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss_2 rank pivots r )) (PreH14 : (pivot_col = (-1))) (PreH15 : (RowZero cols_pre finalmat r cols_pre )) (PreH16 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH17 : (Binary finalmat )) (PreH18 : ((Zlength (finalrhs)) = rows_pre)) (PreH19 : (Binary finalrhs )) ,
  ((Zlength (ss_2)) = cols_pre)
.

Definition algoveri_linearsys_gf2_partial_solve_wit_1 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (r: Z) (pivot: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (pivot = (-1))) (PreH13 : (0 <= ((r * cols_pre ) + col ))) (PreH14 : (((r * cols_pre ) + col ) < (rows_pre * cols_pre ))) (PreH15 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH16 : (ColumnZero cols_pre mat col rank r )) (PreH17 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH18 : (Binary mat )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (pivot = (-1)) ” 
  &&  “ (0 <= ((r * cols_pre ) + col )) ” 
  &&  “ (((r * cols_pre ) + col ) < (rows_pre * cols_pre )) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ (ColumnZero cols_pre mat col rank r ) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ”
  &&  (((matrix_pre + (((r * cols_pre ) + col ) * sizeof(INT)))) # Int  |-> (Znth ((r * cols_pre ) + col ) mat 0))
  **  (IntArray.missing_i matrix_pre ((r * cols_pre ) + col ) 0 (rows_pre * cols_pre ) mat )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
.

Definition algoveri_linearsys_gf2_partial_solve_wit_2 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c < cols_pre)) (PreH14 : (0 <= ((rank * cols_pre ) + c ))) (PreH15 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (0 <= ((pivot * cols_pre ) + c ))) (PreH17 : (((pivot * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH19 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH20 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c )) (PreH21 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH22 : (Binary swapped )) (PreH23 : ((Zlength (rr)) = rows_pre)) (PreH24 : (Binary rr )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c < cols_pre) ” 
  &&  “ (0 <= ((rank * cols_pre ) + c )) ” 
  &&  “ (((rank * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (0 <= ((pivot * cols_pre ) + c )) ” 
  &&  “ (((pivot * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ”
  &&  (((matrix_pre + (((rank * cols_pre ) + c ) * sizeof(INT)))) # Int  |-> (Znth ((rank * cols_pre ) + c ) swapped 0))
  **  (IntArray.missing_i matrix_pre ((rank * cols_pre ) + c ) 0 (rows_pre * cols_pre ) swapped )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
.

Definition algoveri_linearsys_gf2_partial_solve_wit_3 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c < cols_pre)) (PreH14 : (0 <= ((rank * cols_pre ) + c ))) (PreH15 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (0 <= ((pivot * cols_pre ) + c ))) (PreH17 : (((pivot * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH19 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH20 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c )) (PreH21 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH22 : (Binary swapped )) (PreH23 : ((Zlength (rr)) = rows_pre)) (PreH24 : (Binary rr )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c < cols_pre) ” 
  &&  “ (0 <= ((rank * cols_pre ) + c )) ” 
  &&  “ (((rank * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (0 <= ((pivot * cols_pre ) + c )) ” 
  &&  “ (((pivot * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ”
  &&  (((matrix_pre + (((pivot * cols_pre ) + c ) * sizeof(INT)))) # Int  |-> (Znth ((pivot * cols_pre ) + c ) swapped 0))
  **  (IntArray.missing_i matrix_pre ((pivot * cols_pre ) + c ) 0 (rows_pre * cols_pre ) swapped )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
.

Definition algoveri_linearsys_gf2_partial_solve_wit_4 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c < cols_pre)) (PreH14 : (0 <= ((rank * cols_pre ) + c ))) (PreH15 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (0 <= ((pivot * cols_pre ) + c ))) (PreH17 : (((pivot * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH19 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH20 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c )) (PreH21 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH22 : (Binary swapped )) (PreH23 : ((Zlength (rr)) = rows_pre)) (PreH24 : (Binary rr )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c < cols_pre) ” 
  &&  “ (0 <= ((rank * cols_pre ) + c )) ” 
  &&  “ (((rank * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (0 <= ((pivot * cols_pre ) + c )) ” 
  &&  “ (((pivot * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ”
  &&  (((matrix_pre + (((rank * cols_pre ) + c ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i matrix_pre ((rank * cols_pre ) + c ) 0 (rows_pre * cols_pre ) swapped )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
.

Definition algoveri_linearsys_gf2_partial_solve_wit_5 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= c)) (PreH13 : (c < cols_pre)) (PreH14 : (0 <= ((rank * cols_pre ) + c ))) (PreH15 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (0 <= ((pivot * cols_pre ) + c ))) (PreH17 : (((pivot * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH18 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH19 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH20 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c )) (PreH21 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH22 : (Binary swapped )) (PreH23 : ((Zlength (rr)) = rows_pre)) (PreH24 : (Binary rr )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) (replace_Znth (((rank * cols_pre ) + c )) ((Znth ((pivot * cols_pre ) + c ) swapped 0)) (swapped)) )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c < cols_pre) ” 
  &&  “ (0 <= ((rank * cols_pre ) + c )) ” 
  &&  “ (((rank * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (0 <= ((pivot * cols_pre ) + c )) ” 
  &&  “ (((pivot * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot c ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ”
  &&  (((matrix_pre + (((pivot * cols_pre ) + c ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i matrix_pre ((pivot * cols_pre ) + c ) 0 (rows_pre * cols_pre ) (replace_Znth (((rank * cols_pre ) + c )) ((Znth ((pivot * cols_pre ) + c ) swapped 0)) (swapped)) )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
.

Definition algoveri_linearsys_gf2_partial_solve_wit_6 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (swapped: (@list Z)) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH14 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH15 : (Binary swapped )) (PreH16 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH17 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ”
  &&  (((rhs_pre + (rank * sizeof(INT)))) # Int  |-> (Znth rank rr 0))
  **  (IntArray.missing_i rhs_pre rank 0 rows_pre rr )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  (IntArray.undef_full solution_pre cols_pre )
.

Definition algoveri_linearsys_gf2_partial_solve_wit_7 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (swapped: (@list Z)) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH14 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH15 : (Binary swapped )) (PreH16 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH17 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) ,
  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ”
  &&  (((rhs_pre + (pivot * sizeof(INT)))) # Int  |-> (Znth pivot rr 0))
  **  (IntArray.missing_i rhs_pre pivot 0 rows_pre rr )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  (IntArray.undef_full solution_pre cols_pre )
.

Definition algoveri_linearsys_gf2_partial_solve_wit_8 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (swapped: (@list Z)) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH14 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH15 : (Binary swapped )) (PreH16 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH17 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) ,
  (IntArray.full rhs_pre rows_pre rr )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ”
  &&  (((rhs_pre + (rank * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i rhs_pre rank 0 rows_pre rr )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  (IntArray.undef_full solution_pre cols_pre )
.

Definition algoveri_linearsys_gf2_partial_solve_wit_9 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (rank: Z) (col: Z) (pivot: Z) (swapped: (@list Z)) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH13 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH14 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH15 : (Binary swapped )) (PreH16 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH17 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH18 : (Binary swapped )) (PreH19 : ((Zlength (rr)) = rows_pre)) (PreH20 : (Binary rr )) ,
  (IntArray.full rhs_pre rows_pre (replace_Znth (rank) ((Znth pivot rr 0)) (rr)) )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ”
  &&  (((rhs_pre + (pivot * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i rhs_pre pivot 0 rows_pre (replace_Znth (rank) ((Znth pivot rr 0)) (rr)) )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) swapped )
  **  (IntArray.undef_full solution_pre cols_pre )
.

Definition algoveri_linearsys_gf2_partial_solve_wit_10 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (PreH1 : (r <> rank)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank < rows_pre)) (PreH9 : (0 <= col)) (PreH10 : (col < cols_pre)) (PreH11 : (rank <= pivot)) (PreH12 : (pivot < rows_pre)) (PreH13 : (0 <= tmp_rhs)) (PreH14 : (tmp_rhs <= 1)) (PreH15 : (0 <= r)) (PreH16 : (r < rows_pre)) (PreH17 : (0 <= ((r * cols_pre ) + col ))) (PreH18 : (((r * cols_pre ) + col ) < (rows_pre * cols_pre ))) (PreH19 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH20 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH21 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH22 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH23 : (Binary mat )) (PreH24 : ((Zlength (rr)) = rows_pre)) (PreH25 : (Binary rr )) (PreH26 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH27 : (Binary swapped )) (PreH28 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH29 : ((Zlength (elmat)) = (rows_pre * cols_pre ))) (PreH30 : (Binary elmat )) (PreH31 : ((Zlength (elrhs)) = rows_pre)) (PreH32 : (Binary elrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) elmat )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (r <> rank) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= tmp_rhs) ” 
  &&  “ (tmp_rhs <= 1) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (0 <= ((r * cols_pre ) + col )) ” 
  &&  “ (((r * cols_pre ) + col ) < (rows_pre * cols_pre )) ” 
  &&  “ (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r ) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (elmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary elmat ) ” 
  &&  “ ((Zlength (elrhs)) = rows_pre) ” 
  &&  “ (Binary elrhs ) ”
  &&  (((matrix_pre + (((r * cols_pre ) + col ) * sizeof(INT)))) # Int  |-> (Znth ((r * cols_pre ) + col ) elmat 0))
  **  (IntArray.missing_i matrix_pre ((r * cols_pre ) + col ) 0 (rows_pre * cols_pre ) elmat )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
.

Definition algoveri_linearsys_gf2_partial_solve_wit_11 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (added: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= tmp_rhs)) (PreH13 : (tmp_rhs <= 1)) (PreH14 : (0 <= r)) (PreH15 : (r < rows_pre)) (PreH16 : (r <> rank)) (PreH17 : (col <= c)) (PreH18 : (c < cols_pre)) (PreH19 : (0 <= ((r * cols_pre ) + c ))) (PreH20 : (((r * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH21 : (0 <= ((rank * cols_pre ) + c ))) (PreH22 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH23 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH24 : ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1)) (PreH25 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col c )) (PreH26 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH27 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH28 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH29 : (Binary mat )) (PreH30 : ((Zlength (rr)) = rows_pre)) (PreH31 : (Binary rr )) (PreH32 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH33 : (Binary swapped )) (PreH34 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH35 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH36 : (Binary added )) (PreH37 : ((Zlength (elrhs)) = rows_pre)) (PreH38 : (Binary elrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) added )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= tmp_rhs) ” 
  &&  “ (tmp_rhs <= 1) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (r <> rank) ” 
  &&  “ (col <= c) ” 
  &&  “ (c < cols_pre) ” 
  &&  “ (0 <= ((r * cols_pre ) + c )) ” 
  &&  “ (((r * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (0 <= ((rank * cols_pre ) + c )) ” 
  &&  “ (((rank * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r ) ” 
  &&  “ ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1) ” 
  &&  “ (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col c ) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (added)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary added ) ” 
  &&  “ ((Zlength (elrhs)) = rows_pre) ” 
  &&  “ (Binary elrhs ) ”
  &&  (((matrix_pre + (((r * cols_pre ) + c ) * sizeof(INT)))) # Int  |-> (Znth ((r * cols_pre ) + c ) added 0))
  **  (IntArray.missing_i matrix_pre ((r * cols_pre ) + c ) 0 (rows_pre * cols_pre ) added )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
.

Definition algoveri_linearsys_gf2_partial_solve_wit_12 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (added: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= tmp_rhs)) (PreH13 : (tmp_rhs <= 1)) (PreH14 : (0 <= r)) (PreH15 : (r < rows_pre)) (PreH16 : (r <> rank)) (PreH17 : (col <= c)) (PreH18 : (c < cols_pre)) (PreH19 : (0 <= ((r * cols_pre ) + c ))) (PreH20 : (((r * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH21 : (0 <= ((rank * cols_pre ) + c ))) (PreH22 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH23 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH24 : ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1)) (PreH25 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col c )) (PreH26 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH27 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH28 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH29 : (Binary mat )) (PreH30 : ((Zlength (rr)) = rows_pre)) (PreH31 : (Binary rr )) (PreH32 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH33 : (Binary swapped )) (PreH34 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH35 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH36 : (Binary added )) (PreH37 : ((Zlength (elrhs)) = rows_pre)) (PreH38 : (Binary elrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) added )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= tmp_rhs) ” 
  &&  “ (tmp_rhs <= 1) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (r <> rank) ” 
  &&  “ (col <= c) ” 
  &&  “ (c < cols_pre) ” 
  &&  “ (0 <= ((r * cols_pre ) + c )) ” 
  &&  “ (((r * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (0 <= ((rank * cols_pre ) + c )) ” 
  &&  “ (((rank * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r ) ” 
  &&  “ ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1) ” 
  &&  “ (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col c ) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (added)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary added ) ” 
  &&  “ ((Zlength (elrhs)) = rows_pre) ” 
  &&  “ (Binary elrhs ) ”
  &&  (((matrix_pre + (((rank * cols_pre ) + c ) * sizeof(INT)))) # Int  |-> (Znth ((rank * cols_pre ) + c ) added 0))
  **  (IntArray.missing_i matrix_pre ((rank * cols_pre ) + c ) 0 (rows_pre * cols_pre ) added )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
.

Definition algoveri_linearsys_gf2_partial_solve_wit_13 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (added: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (c: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= tmp_rhs)) (PreH13 : (tmp_rhs <= 1)) (PreH14 : (0 <= r)) (PreH15 : (r < rows_pre)) (PreH16 : (r <> rank)) (PreH17 : (col <= c)) (PreH18 : (c < cols_pre)) (PreH19 : (0 <= ((r * cols_pre ) + c ))) (PreH20 : (((r * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH21 : (0 <= ((rank * cols_pre ) + c ))) (PreH22 : (((rank * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH23 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH24 : ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1)) (PreH25 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col c )) (PreH26 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH27 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH28 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH29 : (Binary mat )) (PreH30 : ((Zlength (rr)) = rows_pre)) (PreH31 : (Binary rr )) (PreH32 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH33 : (Binary swapped )) (PreH34 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH35 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH36 : (Binary added )) (PreH37 : ((Zlength (elrhs)) = rows_pre)) (PreH38 : (Binary elrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) added )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= tmp_rhs) ” 
  &&  “ (tmp_rhs <= 1) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (r <> rank) ” 
  &&  “ (col <= c) ” 
  &&  “ (c < cols_pre) ” 
  &&  “ (0 <= ((r * cols_pre ) + c )) ” 
  &&  “ (((r * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (0 <= ((rank * cols_pre ) + c )) ” 
  &&  “ (((rank * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r ) ” 
  &&  “ ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1) ” 
  &&  “ (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col c ) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (added)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary added ) ” 
  &&  “ ((Zlength (elrhs)) = rows_pre) ” 
  &&  “ (Binary elrhs ) ”
  &&  (((matrix_pre + (((r * cols_pre ) + c ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i matrix_pre ((r * cols_pre ) + c ) 0 (rows_pre * cols_pre ) added )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
.

Definition algoveri_linearsys_gf2_partial_solve_wit_14 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (added: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= tmp_rhs)) (PreH13 : (tmp_rhs <= 1)) (PreH14 : (0 <= r)) (PreH15 : (r < rows_pre)) (PreH16 : (r <> rank)) (PreH17 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH18 : ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1)) (PreH19 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH20 : (Binary added )) (PreH21 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col cols_pre )) (PreH22 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH23 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH24 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH25 : (Binary mat )) (PreH26 : ((Zlength (rr)) = rows_pre)) (PreH27 : (Binary rr )) (PreH28 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH29 : (Binary swapped )) (PreH30 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH31 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH32 : (Binary added )) (PreH33 : ((Zlength (elrhs)) = rows_pre)) (PreH34 : (Binary elrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) added )
  **  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= tmp_rhs) ” 
  &&  “ (tmp_rhs <= 1) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (r <> rank) ” 
  &&  “ (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r ) ” 
  &&  “ ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1) ” 
  &&  “ ((Zlength (added)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary added ) ” 
  &&  “ (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col cols_pre ) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (added)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary added ) ” 
  &&  “ ((Zlength (elrhs)) = rows_pre) ” 
  &&  “ (Binary elrhs ) ”
  &&  (((rhs_pre + (r * sizeof(INT)))) # Int  |-> (Znth r elrhs 0))
  **  (IntArray.missing_i rhs_pre r 0 rows_pre elrhs )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) added )
  **  (IntArray.undef_full solution_pre cols_pre )
.

Definition algoveri_linearsys_gf2_partial_solve_wit_15 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (added: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= tmp_rhs)) (PreH13 : (tmp_rhs <= 1)) (PreH14 : (0 <= r)) (PreH15 : (r < rows_pre)) (PreH16 : (r <> rank)) (PreH17 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH18 : ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1)) (PreH19 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH20 : (Binary added )) (PreH21 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col cols_pre )) (PreH22 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH23 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH24 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH25 : (Binary mat )) (PreH26 : ((Zlength (rr)) = rows_pre)) (PreH27 : (Binary rr )) (PreH28 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH29 : (Binary swapped )) (PreH30 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH31 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH32 : (Binary added )) (PreH33 : ((Zlength (elrhs)) = rows_pre)) (PreH34 : (Binary elrhs )) ,
  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) added )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= tmp_rhs) ” 
  &&  “ (tmp_rhs <= 1) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (r <> rank) ” 
  &&  “ (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r ) ” 
  &&  “ ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1) ” 
  &&  “ ((Zlength (added)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary added ) ” 
  &&  “ (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col cols_pre ) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (added)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary added ) ” 
  &&  “ ((Zlength (elrhs)) = rows_pre) ” 
  &&  “ (Binary elrhs ) ”
  &&  (((rhs_pre + (rank * sizeof(INT)))) # Int  |-> (Znth rank elrhs 0))
  **  (IntArray.missing_i rhs_pre rank 0 rows_pre elrhs )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) added )
  **  (IntArray.undef_full solution_pre cols_pre )
.

Definition algoveri_linearsys_gf2_partial_solve_wit_16 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (mat: (@list Z)) (rr: (@list Z)) (pp: PivotMap) (swapped: (@list Z)) (elmat: (@list Z)) (elrhs: (@list Z)) (added: (@list Z)) (rank: Z) (col: Z) (pivot: Z) (tmp_rhs: Z) (r: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank < rows_pre)) (PreH8 : (0 <= col)) (PreH9 : (col < cols_pre)) (PreH10 : (rank <= pivot)) (PreH11 : (pivot < rows_pre)) (PreH12 : (0 <= tmp_rhs)) (PreH13 : (tmp_rhs <= 1)) (PreH14 : (0 <= r)) (PreH15 : (r < rows_pre)) (PreH16 : (r <> rank)) (PreH17 : (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r )) (PreH18 : ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1)) (PreH19 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH20 : (Binary added )) (PreH21 : (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col cols_pre )) (PreH22 : (Gauss rows_pre cols_pre mm bb mat rr rank col pp )) (PreH23 : ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1)) (PreH24 : ((Zlength (mat)) = (rows_pre * cols_pre ))) (PreH25 : (Binary mat )) (PreH26 : ((Zlength (rr)) = rows_pre)) (PreH27 : (Binary rr )) (PreH28 : ((Zlength (swapped)) = (rows_pre * cols_pre ))) (PreH29 : (Binary swapped )) (PreH30 : (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre )) (PreH31 : ((Zlength (added)) = (rows_pre * cols_pre ))) (PreH32 : (Binary added )) (PreH33 : ((Zlength (elrhs)) = rows_pre)) (PreH34 : (Binary elrhs )) ,
  (IntArray.full rhs_pre rows_pre elrhs )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) added )
  **  (IntArray.undef_full solution_pre cols_pre )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank < rows_pre) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col < cols_pre) ” 
  &&  “ (rank <= pivot) ” 
  &&  “ (pivot < rows_pre) ” 
  &&  “ (0 <= tmp_rhs) ” 
  &&  “ (tmp_rhs <= 1) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (r <> rank) ” 
  &&  “ (Eliminating rows_pre cols_pre mm bb elmat elrhs rank col pp r ) ” 
  &&  “ ((Znth (((r * cols_pre ) + col )) (elmat) (0)) = 1) ” 
  &&  “ ((Zlength (added)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary added ) ” 
  &&  “ (AddProgress rows_pre cols_pre (ReadMatrix (cols_pre) (elmat)) (ReadMatrix (cols_pre) (added)) r rank col cols_pre ) ” 
  &&  “ (Gauss rows_pre cols_pre mm bb mat rr rank col pp ) ” 
  &&  “ ((Znth (((pivot * cols_pre ) + col )) (mat) (0)) = 1) ” 
  &&  “ ((Zlength (mat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary mat ) ” 
  &&  “ ((Zlength (rr)) = rows_pre) ” 
  &&  “ (Binary rr ) ” 
  &&  “ ((Zlength (swapped)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary swapped ) ” 
  &&  “ (SwapProgress rows_pre cols_pre (ReadMatrix (cols_pre) (mat)) (ReadMatrix (cols_pre) (swapped)) rank pivot cols_pre ) ” 
  &&  “ ((Zlength (added)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary added ) ” 
  &&  “ ((Zlength (elrhs)) = rows_pre) ” 
  &&  “ (Binary elrhs ) ”
  &&  (((rhs_pre + (r * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i rhs_pre r 0 rows_pre elrhs )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) added )
  **  (IntArray.undef_full solution_pre cols_pre )
.

Definition algoveri_linearsys_gf2_partial_solve_wit_17 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (rank: Z) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (i: Z) (rank_2: Z) (PreH1 : (i < cols_pre)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank_2)) (PreH8 : (rank_2 <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots )) (PreH10 : (0 <= i)) (PreH11 : (i <= cols_pre)) (PreH12 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH13 : (Binary finalmat )) (PreH14 : ((Zlength (finalrhs)) = rows_pre)) (PreH15 : (Binary finalrhs )) (PreH16 : (1 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : (1 <= cols_pre)) (PreH19 : (cols_pre <= 100)) (PreH20 : (Inputs rows_pre cols_pre mm bb )) (PreH21 : (0 <= rank)) (PreH22 : (rank <= rows_pre)) (PreH23 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH24 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH25 : (Binary finalmat )) (PreH26 : ((Zlength (finalrhs)) = rows_pre)) (PreH27 : (Binary finalrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre i (Zeros (i)) )
  **  (IntArray.undef_seg solution_pre i cols_pre )
|--
  “ (i < cols_pre) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank_2) ” 
  &&  “ (rank_2 <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank_2 pivots ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= cols_pre) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ”
  &&  (((solution_pre + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg solution_pre (i + 1 ) cols_pre )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre i (Zeros (i)) )
.

Definition algoveri_linearsys_gf2_partial_solve_wit_18 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (c: Z) (pivot_col: Z) (PreH1 : (1 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : (1 <= cols_pre)) (PreH4 : (cols_pre <= 100)) (PreH5 : (Inputs rows_pre cols_pre mm bb )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= rows_pre)) (PreH8 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH9 : (0 <= r)) (PreH10 : (r < rows_pre)) (PreH11 : (0 <= c)) (PreH12 : (c < cols_pre)) (PreH13 : (pivot_col = (-1))) (PreH14 : (0 <= ((r * cols_pre ) + c ))) (PreH15 : (((r * cols_pre ) + c ) < (rows_pre * cols_pre ))) (PreH16 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH17 : (RowZero cols_pre finalmat r c )) (PreH18 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH19 : (Binary finalmat )) (PreH20 : ((Zlength (finalrhs)) = rows_pre)) (PreH21 : (Binary finalrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c < cols_pre) ” 
  &&  “ (pivot_col = (-1)) ” 
  &&  “ (0 <= ((r * cols_pre ) + c )) ” 
  &&  “ (((r * cols_pre ) + c ) < (rows_pre * cols_pre )) ” 
  &&  “ (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r ) ” 
  &&  “ (RowZero cols_pre finalmat r c ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ”
  &&  (((matrix_pre + (((r * cols_pre ) + c ) * sizeof(INT)))) # Int  |-> (Znth ((r * cols_pre ) + c ) finalmat 0))
  **  (IntArray.missing_i matrix_pre ((r * cols_pre ) + c ) 0 (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
.

Definition algoveri_linearsys_gf2_partial_solve_wit_19 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : (pivot_col < 0)) (PreH2 : (1 <= rows_pre)) (PreH3 : (rows_pre <= 100)) (PreH4 : (1 <= cols_pre)) (PreH5 : (cols_pre <= 100)) (PreH6 : (Inputs rows_pre cols_pre mm bb )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= rows_pre)) (PreH9 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH10 : (0 <= r)) (PreH11 : (r < rows_pre)) (PreH12 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH13 : (pivot_col = (-1))) (PreH14 : (RowZero cols_pre finalmat r cols_pre )) (PreH15 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH16 : (Binary finalmat )) (PreH17 : ((Zlength (finalrhs)) = rows_pre)) (PreH18 : (Binary finalrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (pivot_col < 0) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r ) ” 
  &&  “ (pivot_col = (-1)) ” 
  &&  “ (RowZero cols_pre finalmat r cols_pre ) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ”
  &&  (((rhs_pre + (r * sizeof(INT)))) # Int  |-> (Znth r finalrhs 0))
  **  (IntArray.missing_i rhs_pre r 0 rows_pre finalrhs )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full solution_pre cols_pre ss )
.

Definition algoveri_linearsys_gf2_partial_solve_wit_20 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : (pivot_col >= 0)) (PreH2 : (pivot_col >= 0)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank <= rows_pre)) (PreH10 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH11 : (0 <= r)) (PreH12 : (r < rows_pre)) (PreH13 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH14 : (0 <= pivot_col)) (PreH15 : (pivot_col < cols_pre)) (PreH16 : (RowZero cols_pre finalmat r pivot_col )) (PreH17 : ((Znth (((r * cols_pre ) + pivot_col )) (finalmat) (0)) = 1)) (PreH18 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH19 : (Binary finalmat )) (PreH20 : ((Zlength (finalrhs)) = rows_pre)) (PreH21 : (Binary finalrhs )) ,
  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (pivot_col >= 0) ” 
  &&  “ (pivot_col >= 0) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r ) ” 
  &&  “ (0 <= pivot_col) ” 
  &&  “ (pivot_col < cols_pre) ” 
  &&  “ (RowZero cols_pre finalmat r pivot_col ) ” 
  &&  “ ((Znth (((r * cols_pre ) + pivot_col )) (finalmat) (0)) = 1) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ”
  &&  (((rhs_pre + (r * sizeof(INT)))) # Int  |-> (Znth r finalrhs 0))
  **  (IntArray.missing_i rhs_pre r 0 rows_pre finalrhs )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full solution_pre cols_pre ss )
.

Definition algoveri_linearsys_gf2_partial_solve_wit_21 := 
forall (solution_pre: Z) (rhs_pre: Z) (matrix_pre: Z) (cols_pre: Z) (rows_pre: Z) (bb: (@list Z)) (mm: (@list Z)) (finalmat: (@list Z)) (finalrhs: (@list Z)) (pivots: PivotMap) (ss: (@list Z)) (rank: Z) (r: Z) (pivot_col: Z) (PreH1 : (pivot_col >= 0)) (PreH2 : (pivot_col >= 0)) (PreH3 : (1 <= rows_pre)) (PreH4 : (rows_pre <= 100)) (PreH5 : (1 <= cols_pre)) (PreH6 : (cols_pre <= 100)) (PreH7 : (Inputs rows_pre cols_pre mm bb )) (PreH8 : (0 <= rank)) (PreH9 : (rank <= rows_pre)) (PreH10 : (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots )) (PreH11 : (0 <= r)) (PreH12 : (r < rows_pre)) (PreH13 : (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r )) (PreH14 : (0 <= pivot_col)) (PreH15 : (pivot_col < cols_pre)) (PreH16 : (RowZero cols_pre finalmat r pivot_col )) (PreH17 : ((Znth (((r * cols_pre ) + pivot_col )) (finalmat) (0)) = 1)) (PreH18 : ((Zlength (finalmat)) = (rows_pre * cols_pre ))) (PreH19 : (Binary finalmat )) (PreH20 : ((Zlength (finalrhs)) = rows_pre)) (PreH21 : (Binary finalrhs )) ,
  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
  **  (IntArray.full solution_pre cols_pre ss )
|--
  “ (pivot_col >= 0) ” 
  &&  “ (pivot_col >= 0) ” 
  &&  “ (1 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ (1 <= cols_pre) ” 
  &&  “ (cols_pre <= 100) ” 
  &&  “ (Inputs rows_pre cols_pre mm bb ) ” 
  &&  “ (0 <= rank) ” 
  &&  “ (rank <= rows_pre) ” 
  &&  “ (Finished rows_pre cols_pre mm bb finalmat finalrhs rank pivots ) ” 
  &&  “ (0 <= r) ” 
  &&  “ (r < rows_pre) ” 
  &&  “ (OutputState rows_pre cols_pre mm bb finalmat finalrhs ss rank pivots r ) ” 
  &&  “ (0 <= pivot_col) ” 
  &&  “ (pivot_col < cols_pre) ” 
  &&  “ (RowZero cols_pre finalmat r pivot_col ) ” 
  &&  “ ((Znth (((r * cols_pre ) + pivot_col )) (finalmat) (0)) = 1) ” 
  &&  “ ((Zlength (finalmat)) = (rows_pre * cols_pre )) ” 
  &&  “ (Binary finalmat ) ” 
  &&  “ ((Zlength (finalrhs)) = rows_pre) ” 
  &&  “ (Binary finalrhs ) ”
  &&  (((solution_pre + (pivot_col * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i solution_pre pivot_col 0 cols_pre ss )
  **  (IntArray.full rhs_pre rows_pre finalrhs )
  **  (IntArray.full matrix_pre (rows_pre * cols_pre ) finalmat )
.

Module Type VC_Correct.


Axiom proof_of_algoveri_linearsys_gf2_safety_wit_1 : algoveri_linearsys_gf2_safety_wit_1.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_2 : algoveri_linearsys_gf2_safety_wit_2.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_3 : algoveri_linearsys_gf2_safety_wit_3.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_4 : algoveri_linearsys_gf2_safety_wit_4.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_5 : algoveri_linearsys_gf2_safety_wit_5.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_6 : algoveri_linearsys_gf2_safety_wit_6.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_7 : algoveri_linearsys_gf2_safety_wit_7.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_8 : algoveri_linearsys_gf2_safety_wit_8.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_9 : algoveri_linearsys_gf2_safety_wit_9.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_10 : algoveri_linearsys_gf2_safety_wit_10.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_11 : algoveri_linearsys_gf2_safety_wit_11.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_12 : algoveri_linearsys_gf2_safety_wit_12.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_13 : algoveri_linearsys_gf2_safety_wit_13.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_14 : algoveri_linearsys_gf2_safety_wit_14.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_15 : algoveri_linearsys_gf2_safety_wit_15.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_16 : algoveri_linearsys_gf2_safety_wit_16.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_17 : algoveri_linearsys_gf2_safety_wit_17.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_18 : algoveri_linearsys_gf2_safety_wit_18.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_19 : algoveri_linearsys_gf2_safety_wit_19.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_20 : algoveri_linearsys_gf2_safety_wit_20.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_21 : algoveri_linearsys_gf2_safety_wit_21.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_22 : algoveri_linearsys_gf2_safety_wit_22.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_23 : algoveri_linearsys_gf2_safety_wit_23.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_24 : algoveri_linearsys_gf2_safety_wit_24.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_25 : algoveri_linearsys_gf2_safety_wit_25.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_26 : algoveri_linearsys_gf2_safety_wit_26.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_27 : algoveri_linearsys_gf2_safety_wit_27.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_28 : algoveri_linearsys_gf2_safety_wit_28.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_29 : algoveri_linearsys_gf2_safety_wit_29.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_30 : algoveri_linearsys_gf2_safety_wit_30.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_31 : algoveri_linearsys_gf2_safety_wit_31.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_32 : algoveri_linearsys_gf2_safety_wit_32.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_33 : algoveri_linearsys_gf2_safety_wit_33.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_34 : algoveri_linearsys_gf2_safety_wit_34.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_35 : algoveri_linearsys_gf2_safety_wit_35.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_36 : algoveri_linearsys_gf2_safety_wit_36.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_37 : algoveri_linearsys_gf2_safety_wit_37.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_38 : algoveri_linearsys_gf2_safety_wit_38.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_39 : algoveri_linearsys_gf2_safety_wit_39.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_40 : algoveri_linearsys_gf2_safety_wit_40.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_41 : algoveri_linearsys_gf2_safety_wit_41.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_42 : algoveri_linearsys_gf2_safety_wit_42.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_43 : algoveri_linearsys_gf2_safety_wit_43.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_44 : algoveri_linearsys_gf2_safety_wit_44.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_45 : algoveri_linearsys_gf2_safety_wit_45.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_46 : algoveri_linearsys_gf2_safety_wit_46.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_47 : algoveri_linearsys_gf2_safety_wit_47.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_48 : algoveri_linearsys_gf2_safety_wit_48.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_49 : algoveri_linearsys_gf2_safety_wit_49.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_50 : algoveri_linearsys_gf2_safety_wit_50.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_51 : algoveri_linearsys_gf2_safety_wit_51.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_52 : algoveri_linearsys_gf2_safety_wit_52.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_53 : algoveri_linearsys_gf2_safety_wit_53.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_54 : algoveri_linearsys_gf2_safety_wit_54.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_55 : algoveri_linearsys_gf2_safety_wit_55.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_56 : algoveri_linearsys_gf2_safety_wit_56.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_57 : algoveri_linearsys_gf2_safety_wit_57.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_58 : algoveri_linearsys_gf2_safety_wit_58.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_59 : algoveri_linearsys_gf2_safety_wit_59.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_60 : algoveri_linearsys_gf2_safety_wit_60.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_61 : algoveri_linearsys_gf2_safety_wit_61.
Axiom proof_of_algoveri_linearsys_gf2_safety_wit_62 : algoveri_linearsys_gf2_safety_wit_62.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_1 : algoveri_linearsys_gf2_entail_wit_1.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_2 : algoveri_linearsys_gf2_entail_wit_2.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_3 : algoveri_linearsys_gf2_entail_wit_3.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_4 : algoveri_linearsys_gf2_entail_wit_4.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_5_1 : algoveri_linearsys_gf2_entail_wit_5_1.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_5_2 : algoveri_linearsys_gf2_entail_wit_5_2.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_6 : algoveri_linearsys_gf2_entail_wit_6.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_7 : algoveri_linearsys_gf2_entail_wit_7.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_8 : algoveri_linearsys_gf2_entail_wit_8.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_9 : algoveri_linearsys_gf2_entail_wit_9.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_10 : algoveri_linearsys_gf2_entail_wit_10.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_11 : algoveri_linearsys_gf2_entail_wit_11.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_12 : algoveri_linearsys_gf2_entail_wit_12.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_13 : algoveri_linearsys_gf2_entail_wit_13.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_14 : algoveri_linearsys_gf2_entail_wit_14.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_15 : algoveri_linearsys_gf2_entail_wit_15.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_16_1 : algoveri_linearsys_gf2_entail_wit_16_1.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_16_2 : algoveri_linearsys_gf2_entail_wit_16_2.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_16_3 : algoveri_linearsys_gf2_entail_wit_16_3.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_17 : algoveri_linearsys_gf2_entail_wit_17.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_18_1 : algoveri_linearsys_gf2_entail_wit_18_1.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_18_2 : algoveri_linearsys_gf2_entail_wit_18_2.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_19_1 : algoveri_linearsys_gf2_entail_wit_19_1.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_19_2 : algoveri_linearsys_gf2_entail_wit_19_2.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_20 : algoveri_linearsys_gf2_entail_wit_20.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_21 : algoveri_linearsys_gf2_entail_wit_21.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_22 : algoveri_linearsys_gf2_entail_wit_22.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_23 : algoveri_linearsys_gf2_entail_wit_23.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_24 : algoveri_linearsys_gf2_entail_wit_24.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_25 : algoveri_linearsys_gf2_entail_wit_25.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_26 : algoveri_linearsys_gf2_entail_wit_26.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_27_1 : algoveri_linearsys_gf2_entail_wit_27_1.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_27_2 : algoveri_linearsys_gf2_entail_wit_27_2.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_28_1 : algoveri_linearsys_gf2_entail_wit_28_1.
Axiom proof_of_algoveri_linearsys_gf2_entail_wit_28_2 : algoveri_linearsys_gf2_entail_wit_28_2.
Axiom proof_of_algoveri_linearsys_gf2_return_wit_1 : algoveri_linearsys_gf2_return_wit_1.
Axiom proof_of_algoveri_linearsys_gf2_return_wit_2 : algoveri_linearsys_gf2_return_wit_2.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_1 : algoveri_linearsys_gf2_partial_solve_wit_1.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_2 : algoveri_linearsys_gf2_partial_solve_wit_2.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_3 : algoveri_linearsys_gf2_partial_solve_wit_3.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_4 : algoveri_linearsys_gf2_partial_solve_wit_4.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_5 : algoveri_linearsys_gf2_partial_solve_wit_5.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_6 : algoveri_linearsys_gf2_partial_solve_wit_6.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_7 : algoveri_linearsys_gf2_partial_solve_wit_7.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_8 : algoveri_linearsys_gf2_partial_solve_wit_8.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_9 : algoveri_linearsys_gf2_partial_solve_wit_9.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_10 : algoveri_linearsys_gf2_partial_solve_wit_10.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_11 : algoveri_linearsys_gf2_partial_solve_wit_11.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_12 : algoveri_linearsys_gf2_partial_solve_wit_12.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_13 : algoveri_linearsys_gf2_partial_solve_wit_13.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_14 : algoveri_linearsys_gf2_partial_solve_wit_14.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_15 : algoveri_linearsys_gf2_partial_solve_wit_15.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_16 : algoveri_linearsys_gf2_partial_solve_wit_16.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_17 : algoveri_linearsys_gf2_partial_solve_wit_17.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_18 : algoveri_linearsys_gf2_partial_solve_wit_18.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_19 : algoveri_linearsys_gf2_partial_solve_wit_19.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_20 : algoveri_linearsys_gf2_partial_solve_wit_20.
Axiom proof_of_algoveri_linearsys_gf2_partial_solve_wit_21 : algoveri_linearsys_gf2_partial_solve_wit_21.

End VC_Correct.
