From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions
 Consolidate PredicateConsume ResourceProduction Expand ControlExpansion AliasLoad RefiningLoad RefiningExpressions
 ExactLoadFootprint.
Import ListNotations.
Set Implicit Arguments.
Theorem alias_load_footprint_reflect pred nl rho check s w a T n path owned :
 symcheck_sound check ->In path(expand_alias_load check s a T n) ->path_holds rho path ->
 models pred nl rho(expanded_state s(path_out path))w ->
 heap_meaning pred rho(h(freeze(expanded_state s(path_out path))))(wmem w)owned ->
 exists old,heap_meaning pred rho(h(freeze s))(wmem w)old /\
 forall x,owned x <->load_footprint old(denote rho a)x.
Proof.
 intros Sound Member Tests Model Heap; unfold expand_alias_load in Member.
 destruct(expand_lookup check(pi(freeze s))a T(h(freeze s)))as[v|]eqn:Lookup.
 - destruct Member as[<-|[]]; change(heap_meaning pred rho(h(freeze s))(wmem w)owned)in Heap.
   change(models pred nl rho(add_resources s[])w)in Model; rewrite add_resources_nil in Model.
   destruct(@expand_lookup_witness check(pi(freeze s))a T(h(freeze s))v Lookup)as[b[Stored Reason]].
   assert(denote rho a=denote rho b)as Equal.
   { destruct Reason as[Base|Checked]; [apply base_same_sound,Base|].
     exact(Sound _ _ Checked rho(proj1(proj2(proj2(proj2 Model))))). }
   assert(owned(denote rho a))as Own.
   { rewrite Equal; exact(@Consolidate.heap_storage_footprint pred rho(h(freeze s))(Cell b T(Some v))(wmem w)owned Heap Stored). }
   exists owned; split; [exact Heap|intro x; symmetry; apply load_footprint_existing,Own].
 - apply in_app_iff in Member as[Reuse|[<-|[]]].
   + destruct(@alias_candidate_witness _ a T n path Reuse)as[b[v[Stored ->]]].
     change(heap_meaning pred rho(h(freeze s))(wmem w)owned)in Heap.
     inversion Tests as[|t ts Equal Rest]; subst; apply alias_guard_holds in Equal.
     assert(owned(denote rho a))as Own.
     { rewrite Equal; exact(@Consolidate.heap_storage_footprint pred rho(h(freeze s))(Cell b T(Some v))(wmem w)owned Heap Stored). }
     exists owned; split; [exact Heap|intro x; symmetry; apply load_footprint_existing,Own].
   + change(heap_meaning pred rho(Storage(Cell a T(Some(Sym n)))::h(freeze s))(wmem w)owned)in Heap.
     destruct Heap as[cell[old[Disjoint[Join[Cell Old]]]]].
     destruct Cell as[_ [_ Cell]]; exists old; split; [exact Old|].
     intro x; rewrite(Join x),(Cell x); unfold load_footprint; tauto.
Qed.
Theorem refining_load_footprint_reflect pred nl rho check s w a T n path owned :
 symcheck_sound check ->In path(expand_refining_load check s a T n) ->refining_holds rho path ->
 models pred nl rho(refining_state path)w ->
 heap_meaning pred rho(h(freeze(refining_state path)))(wmem w)owned ->
 exists old,heap_meaning pred rho(h(freeze s))(wmem w)old /\
 forall x,owned x <->load_footprint old(denote rho a)x.
Proof.
 intros Sound Member Tests Model Heap; apply in_app_iff in Member as[Old|New].
 - apply in_map_iff in Old as[q[<- Member]].
   eapply alias_load_footprint_reflect; eassumption.
 - apply in_map_iff in New as[[b hs][<- Member]].
   change(heap_meaning pred rho hs(wmem w)owned)in Heap.
   assert(heap_meaning pred rho(h(freeze s))(wmem w)owned)as Old.
   { eapply unknown_candidate_forget; eassumption. }
   inversion Tests as[|t ts Equal Rest]; subst; apply alias_guard_holds in Equal.
   assert(owned(denote rho a))as Own.
   { rewrite Equal.
     exact(@Consolidate.heap_storage_footprint pred rho hs(Cell b T(Some(Sym n)))(wmem w)owned Heap
       (@unknown_candidate_contains _ T(Sym n)b hs Member)). }
   exists owned; split; [exact Old|intro x; symmetry; apply load_footprint_existing,Own].
Qed.
Theorem refining_load_exact_reflection pred nl rho check s w a T n path owned :
 symcheck_sound check ->In path(expand_refining_load check s a T n) ->refining_holds rho path ->
 models pred nl rho(refining_state path)w ->
 heap_meaning pred rho(h(freeze(refining_state path)))(wmem w)owned ->
 exists old,heap_meaning pred rho(h(freeze s))(wmem w)old /\subperm old owned /\
 (forall x,owned x <->load_footprint old(denote rho a)x) /\
 models_cell rho(wmem w)(wperm w)(Cell a T(Some(refining_value path))).
Proof.
 intros Sound Member Tests Model Heap.
 destruct(@refining_load_footprint_reflect pred nl rho check s w a T n path owned Sound Member Tests Model Heap)
 as[old[Old Equal]].
 exists old; split; [exact Old|]. split; [intros x H; apply Equal; left; exact H|].
 split; [exact Equal|eapply refining_load_correct; eassumption].
Qed.
