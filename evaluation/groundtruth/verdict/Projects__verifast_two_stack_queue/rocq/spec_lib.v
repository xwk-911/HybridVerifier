Require Import Coq.ZArith.ZArith Coq.Lists.List.
Definition EmptyFlag(xs:list Z)(result:Z):Prop:=result=match xs with nil=>1%Z|_=>0%Z end.
