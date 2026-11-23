From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState MemoryFrame NLFootprintSupport.
From HybridQCP Require Import SeparatedSourceExit.
Import ListNotations.
Set Implicit Arguments.
Definition holds_away(F:SL)w frame :=exists p,subperm p(wperm w) /\disjoint p frame /\F(wmem w)p.
Lemma holds_without_permission F w frame :holds_away F w frame <->holds_in F(world_without_permission w frame).
Proof.
 split.
 - intros[p[Sub[Apart Meaning]]]; exists p; split; [|exact Meaning]. intros a Own; split; [apply Sub,Own|intro Fr; exact(Apart a Own Fr)].
 - intros[p[Sub Meaning]]; exists p; split; [intros a Own; exact(proj1(Sub a Own))|]. split; [intros a Own Fr; exact(proj2(Sub a Own)Fr)|exact Meaning].
Qed.
Definition cached_nl_support_away demand rho s w frame :=
 Forall(fun atom=>Forall(fun a=>wperm w a /\~frame a)(demand(nl_id atom)(terms_denote rho(nl_args atom))))(eta(freeze s)).
Theorem cached_nl_without_permission nl demand rho s w frame :nl_demand_sound nl demand ->
 Forall(fun atom=>nl_holds nl rho atom w)(eta(freeze s)) ->cached_nl_support_away demand rho s w frame ->
 Forall(fun atom=>nl_holds nl rho atom(world_without_permission w frame))(eta(freeze s)).
Proof.
 intros Demand Truth Support; apply Forall_forall; intros atom Member.
 apply Forall_forall with(x:=atom)in Truth; [|exact Member].
 unfold cached_nl_support_away in Support; apply Forall_forall with(x:=atom)in Support; [|exact Member].
 unfold nl_holds in *; eapply Demand; [|exact Support| |exact Truth].
 - apply Forall_forall; intros a InDemand; apply Forall_forall with(x:=a)in Support; [exact(proj1 Support)|exact InDemand].
 - intros a InDemand; reflexivity.
Qed.
Theorem models_without_permission pred nl demand rho s w frame :nl_demand_sound nl demand ->
 models pred nl rho s w ->holds_away(heap_meaning pred rho(h(freeze s)))w frame ->
 Forall(fun r=>holds_away(resource_meaning pred rho r)w frame)(hopt(freeze s)) ->
 cached_nl_support_away demand rho s w frame ->models pred nl rho s(world_without_permission w frame).
Proof.
 intros Demand[Heap[Opt[Env[Path NL]]]]HeapAway OptAway Support.
 split; [apply holds_without_permission,HeapAway|]. split.
 - apply Forall_forall; intros r Member; apply holds_without_permission.
   apply Forall_forall with(x:=r)in OptAway; assumption.
 - split; [exact Env|]. split; [exact Path|]. eapply cached_nl_without_permission; eassumption.
Qed.
