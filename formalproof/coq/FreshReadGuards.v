From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes Expressions AllocationFacts.
Import ListNotations.
Set Implicit Arguments.

(* A fresh read chunk must be outside every represented storage address.
   Solver failure to establish equality is not such evidence. *)
Definition fresh_guard a b := Binary(fun x y=>if Nat.eqb x y then 0 else 1)a b.
Lemma fresh_guard_holds rho a b : denote rho(fresh_guard a b)<>0 <->denote rho a<>denote rho b.
Proof.
  unfold fresh_guard; cbn; destruct(Nat.eqb(denote rho a)(denote rho b))eqn:E;
    [apply Nat.eqb_eq in E|apply Nat.eqb_neq in E]; split; intros; try lia; assumption.
Qed.
Fixpoint fresh_guards hs a := match hs with
  | []=>[] | Storage c::rest=>fresh_guard a(address c)::fresh_guards rest a
  | Predicate _ _::rest=>fresh_guards rest a end.
Lemma fresh_guards_meaning hs : forall rho a,
  Forall(fun t=>denote rho t<>0)(fresh_guards hs a) <->
  forall b T v,In(Storage(Cell b T v))hs ->denote rho a<>denote rho b.
Proof.
  induction hs as[|r hs IH]; intros rho a; cbn.
  - split; [intros H b T v F; contradiction|intro H; constructor].
  - destruct r as[[b T v]|id ts]; cbn.
    + rewrite Forall_cons_iff,fresh_guard_holds,IH; split.
      * intros[Head Tail]c U u[Eq|Member]; [inversion Eq; subst; exact Head|eapply Tail; exact Member].
      * intro H; split; [apply(H b T v); left; reflexivity|intros c U u Member; apply(H c U u); right; exact Member].
    + rewrite IH; split; intros H c U u Member.
      * destruct Member as[Eq|Member]; [discriminate|eapply H; exact Member].
      * apply(H c U u); right; exact Member.
Qed.
Lemma fresh_guards_bounded hs : forall n a,
  below n(flat_map resource_vars hs) ->below n(term_vars a) ->below n(terms_vars(fresh_guards hs a)).
Proof.
  induction hs as[|r hs IH]; intros n a Heap Address; cbn; [intros x H; contradiction|].
  cbn in Heap; apply below_app in Heap as[Head Tail]. destruct r as[[b T[v|]]|id ts]; cbn in *.
  - apply below_app in Head as[B V]; rewrite <-app_assoc; apply below_app; split; [exact Address|].
    apply below_app; split; [exact B|apply IH; assumption].
  - rewrite app_nil_r in Head; rewrite <-app_assoc; apply below_app; split; [exact Address|].
    apply below_app; split; [exact Head|apply IH; assumption].
  - apply IH; assumption.
Qed.
Lemma fresh_guards_from_heap pred rho hs m po a :
  heap_meaning pred rho hs m po ->~po(denote rho a) ->
  Forall(fun t=>denote rho t<>0)(fresh_guards hs a).
Proof.
  intros Heap Outside; apply fresh_guards_meaning; intros b T v Member Equal.
  destruct(@heap_resource_members pred rho hs m po Heap(Storage(Cell b T v))Member)as[pr[Sub Cell]].
  apply Outside; rewrite Equal; apply Sub.
  destruct v; destruct Cell as[N[M Foot]]; apply Foot; reflexivity.
Qed.
