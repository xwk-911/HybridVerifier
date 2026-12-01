Require Import Coq.ZArith.ZArith Coq.Bool.Bool Coq.Lists.List.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.
Definition BoolZ(value:bool):Z:=if value then 1 else 0.
Definition AsBool(value:Z):bool:=Z.eqb value 1.
Definition BinaryValue(value:Z):Prop:=value=0 \/value=1.
Definition Binary(values:list Z):Prop:=Forall BinaryValue values.
Definition Matrix:Type:=Z->Z->bool.
Definition Vector:Type:=Z->bool.
Definition Index(bound value:Z):Prop:=0<=value<bound.
Fixpoint DotN(row x:Vector)(count:nat):bool:=
 match count with O=>false|S k=>xorb(DotN row x k)(andb(row(Z.of_nat k))(x(Z.of_nat k)))end.
Definition Dot(cols:Z)(row x:Vector):bool:=DotN row x(Z.to_nat cols).
Definition Solves(rows cols:Z)(matrix:Matrix)(rhs x:Vector):Prop:=
 forall row,Index rows row->Dot cols(matrix row)x=rhs row.
Definition Equivalent(rows cols:Z)(before:Matrix)(brhs:Vector)(after:Matrix)(arhs:Vector):Prop:=
 forall x,Solves rows cols before brhs x<->Solves rows cols after arhs x.
Definition SwapIndex(a b index:Z):Z:=if Z.eqb index a then b else if Z.eqb index b then a else index.
Definition SwapRows(matrix:Matrix)(a b:Z):Matrix:=fun row=>matrix(SwapIndex a b row).
Definition SwapVector(rhs:Vector)(a b:Z):Vector:=fun row=>rhs(SwapIndex a b row).
Definition AddRow(matrix:Matrix)(target source:Z):Matrix:=
 fun row col=>if Z.eqb row target then xorb(matrix target col)(matrix source col)else matrix row col.
Definition AddRhs(rhs:Vector)(target source:Z):Vector:=
 fun row=>if Z.eqb row target then xorb(rhs target)(rhs source)else rhs row.
Definition SetBit(x:Vector)(index:Z)(value:bool):Vector:=fun col=>if Z.eqb col index then value else x col.
Definition OnlyBit(index:Z)(value:bool):Vector:=fun col=>if Z.eqb col index then value else false.
Definition Support(cols:Z)(pivots:list Z)(x:Vector):Prop:=
 forall col,Index cols col->~In col pivots->x col=false.
Definition ReadMatrix(cols:Z)(values:list Z):Matrix:=fun row col=>AsBool(Znth(row*cols+col)values 0).
Definition ReadVector(values:list Z):Vector:=fun index=>AsBool(Znth index values 0).
Definition Vertices(count:Z):list Z:=map Z.of_nat(seq 0(Z.to_nat count)).
Definition Row(cols:Z)(matrix:list Z)(row:Z):list Z:=map(fun col=>Znth(row*cols+col)matrix 0)(Vertices cols).
Definition AddGF2(a b:Z):Z:=(a+b)mod 2.
Definition MulGF2(a b:Z):Z:=(a*b)mod 2.
Fixpoint SourceDot(row x:list Z)(count:nat):Z:=
 match count with
 | O=>0
 | S k=>if andb(Z.ltb(Z.of_nat k)(Zlength row))(Z.ltb(Z.of_nat k)(Zlength x))
          then AddGF2(MulGF2(Znth(Z.of_nat k)row 0)(Znth(Z.of_nat k)x 0))(SourceDot row x k)
          else SourceDot row x k
 end.
Definition SourceSolution(rows cols:Z)(matrix rhs solution:list Z):Prop:=
 0<rows /\Zlength matrix=rows*cols /\Zlength rhs=rows /\Zlength solution=cols /\Binary solution /\
 forall row,Index rows row->SourceDot(Row cols matrix row)solution(Z.to_nat cols)=Znth row rhs 0.
Definition Inputs(rows cols:Z)(matrix rhs:list Z):Prop:=
 1<=rows<=100 /\1<=cols<=100 /\Zlength matrix=rows*cols /\Zlength rhs=rows /\Binary matrix /\Binary rhs.
Definition Answer(rows cols:Z)(matrix rhs solution:list Z)(result:Z):Prop:=
 (result=1 /\SourceSolution rows cols matrix rhs solution) \/
 (result=0 /\forall candidate,Zlength candidate=cols->Binary candidate->~SourceSolution rows cols matrix rhs candidate).

(* The row-operation invariant records the actual pivot rows, rather than
   assuming the input is already in row echelon form. *)
Definition PivotMap:Type:=Z->Z.
Definition SetPivot(pivots:PivotMap)(row col:Z):PivotMap:=
 fun index=>if Z.eqb index row then col else pivots index.
Definition PivotList(rank:Z)(pivots:PivotMap):list Z:=map pivots(Vertices rank).
Record Echelon(rows cols:Z)(matrix:Matrix)(rank cursor:Z)(pivots:PivotMap):Prop:={
 echelon_rank:0<=rank<=rows;
 echelon_cursor:0<=cursor<=cols;
 echelon_pivots:forall row,Index rank row->
   Index cursor(pivots row) /\matrix row(pivots row)=true /\
   (forall other,Index rows other->other<>row->matrix other(pivots row)=false) /\
   (forall col,0<=col<pivots row->matrix row col=false);
 echelon_remaining:forall row col,rank<=row<rows->Index cursor col->matrix row col=false
}.
Definition PivotColumn(rows:Z)(matrix:Matrix)(rank col:Z):Prop:=
 matrix rank col=true /\forall row,Index rows row->row<>rank->matrix row col=false.
Definition OutputPrefix(rows cols:Z)(matrix:Matrix)(rhs:Vector)(rank:Z)(pivots:PivotMap)
 (processed:Z)(solution:Vector):Prop:=
 Support cols(PivotList rank pivots)solution /\
 forall row,Index processed row->Dot cols(matrix row)solution=rhs row.

Definition Cell(matrix:Matrix)(row col:Z)(value:bool):Matrix:=
 fun other index=>if andb(Z.eqb other row)(Z.eqb index col)then value else matrix other index.
Definition SwapCells(cols:Z)(values:list Z)(a b col:Z):list Z:=
 replace_Znth(b*cols+col)(Znth(a*cols+col)values 0)
  (replace_Znth(a*cols+col)(Znth(b*cols+col)values 0)values).
Definition SwapProgress(rows cols:Z)(before current:Matrix)(a b processed:Z):Prop:=
 forall row col,Index rows row->Index cols col->current row col=
 if Z.ltb col processed then SwapRows before a b row col else before row col.
Definition AddProgress(rows cols:Z)(before current:Matrix)(target source start processed:Z):Prop:=
 forall row col,Index rows row->Index cols col->current row col=
 if andb(Z.eqb row target)(andb(Z.leb start col)(Z.ltb col processed))
 then xorb(before target col)(before source col)else before row col.

Definition Gauss(rows cols:Z)(original orhs matrix rhs:list Z)(rank cursor:Z)(pivots:PivotMap):Prop:=
 Inputs rows cols matrix rhs /\
 Equivalent rows cols(ReadMatrix cols original)(ReadVector orhs)(ReadMatrix cols matrix)(ReadVector rhs) /\
 Echelon rows cols(ReadMatrix cols matrix)rank cursor pivots.
Definition Finished(rows cols:Z)(original orhs matrix rhs:list Z)(rank:Z)(pivots:PivotMap):Prop:=
 exists cursor,Gauss rows cols original orhs matrix rhs rank cursor pivots /\(cursor=cols \/rank=rows).
Definition ColumnZero(cols:Z)(matrix:list Z)(col first last:Z):Prop:=
 forall row,first<=row<last->ReadMatrix cols matrix row col=false.
Definition RowZero(cols:Z)(matrix:list Z)(row last:Z):Prop:=
 forall col,0<=col<last->ReadMatrix cols matrix row col=false.
Definition Eliminating(rows cols:Z)(original orhs matrix rhs:list Z)(rank cursor:Z)(pivots:PivotMap)(processed:Z):Prop:=
 Gauss rows cols original orhs matrix rhs rank cursor pivots /\
 ReadMatrix cols matrix rank cursor=true /\
 forall row,Index processed row->row<>rank->ReadMatrix cols matrix row cursor=false.
Definition OutputState(rows cols:Z)(original orhs matrix rhs solution:list Z)(rank:Z)(pivots:PivotMap)(processed:Z):Prop:=
 Finished rows cols original orhs matrix rhs rank pivots /\
 Zlength solution=cols /\Binary solution /\
 OutputPrefix rows cols(ReadMatrix cols matrix)(ReadVector rhs)rank pivots processed(ReadVector solution).
Definition Zeros(count:Z):list Z:=repeat 0(Z.to_nat count).
