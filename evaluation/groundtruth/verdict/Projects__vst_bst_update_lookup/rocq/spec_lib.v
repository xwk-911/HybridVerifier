Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Sorting.Sorted.
From AUXLib Require Import ListLib.
Inductive Tree:=BEmpty|BNode(key value:Z)(ltree rtree:Tree).
Fixpoint Keys(t:Tree):list Z:=match t with BEmpty=>nil|BNode k _ l r=>app(Keys l)(cons k(Keys r))end.
Definition Ordered(t:Tree):Prop:=StronglySorted Z.lt(Keys t).
Fixpoint Insert(t:Tree)(x value:Z):Tree:=match t with
 |BEmpty=>BNode x value BEmpty BEmpty
 |BNode k v l r=>if Z.ltb x k then BNode k v(Insert l x value)r
  else if Z.ltb k x then BNode k v l(Insert r x value)else BNode k value l r end.
Fixpoint Lookup(t:Tree)(x:Z):Z:=match t with
 |BEmpty=>0%Z|BNode k v l r=>if Z.ltb x k then Lookup l x else if Z.ltb k x then Lookup r x else v end.
Inductive BContext:=BTop|BLeft(box node key value sibling_ptr:Z)(sibling:Tree)(outer:BContext)
 |BRight(box node key value sibling_ptr:Z)(sibling:Tree)(outer:BContext).
Fixpoint Plug(c:BContext)(focus:Tree):Tree:=match c with
 |BTop=>focus|BLeft _ _ k v _ sibling outer=>Plug outer(BNode k v focus sibling)
 |BRight _ _ k v _ sibling outer=>Plug outer(BNode k v sibling focus)end.
Fixpoint Build(keys values:list Z)(t:Tree){struct keys}:Tree:=match keys,values with
 |k::ks,v::vs=>Build ks vs(Insert t k v)|_,_=>t end.
Definition Built(keys values:list Z)(n:Z):Tree:=Build(sublist 0 n keys)(sublist 0 n values)BEmpty.
Fixpoint LastValue(keys values:list Z)(query previous:Z){struct keys}:Z:=match keys,values with
 |k::ks,v::vs=>LastValue ks vs query(if Z.eqb query k then v else previous)|_,_=>previous end.
Definition MapMatches(t:Tree)(keys values:list Z):Prop:=forall q,Lookup t q=LastValue keys values q 0%Z.
Definition Answers(t:Tree)(queries:list Z):list Z:=map(Lookup t)queries.
Definition Expected(keys values queries:list Z):list Z:=map(fun q=>LastValue keys values q 0%Z)queries.
