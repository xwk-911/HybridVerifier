From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions
  PredicateConsume QuantifiedAssertions QuantifiedSupport Expand ControlExpansion AliasLoad BoundReadExpressions ReadArguments
  MixedAssertions MixedArgumentExpansion SourceExamples MixedProductionExamples.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import FreshReadGuards.

Definition legacy_bound_control check s env e origin := match resolve_bound_expr env e with
  | Some resolved=>expand_control check s resolved origin|None=>[]end.
Fixpoint legacy_arguments check context env es n := match es with
  | []=>[ArgumentPath[]n[][]]
  | e::es=>flat_map(fun head=>map(prepend_argument head)
      (legacy_arguments check(expanded_state context(path_out head))env es(expanded_next(path_out head))))
      (legacy_bound_control check context env e n)end.
Definition legacy_compile check context env es origin id := close_argument_paths origin id(legacy_arguments check context env es origin).

Definition alias_rho : valuation := fun x=>if Nat.ltb x 2 then 1 else 7.
Definition alias_reads := [BRead(BValue(QFree(Sym 0)))0;BRead(BValue(QFree(Sym 1)))0].
Example alias_source_readable : arguments_evaluate alias_rho[]w_entry alias_reads[7;7].
Proof.
  constructor.
  - eapply BE_read with(p:=1); [constructor; reflexivity|reflexivity|discriminate|reflexivity].
  - constructor; [|constructor].
    eapply BE_read with(p:=1); [constructor; reflexivity|reflexivity|discriminate|reflexivity].
Qed.
Example unknown_alias_duplicates_resource : legacy_arguments no_solver mixed_base[]alias_reads 2=
  [ArgumentPath[Sym 2;Sym 3]4[Storage(Cell(Sym 1)0(Some(Sym 3)));Storage(Cell(Sym 0)0(Some(Sym 2))) ][]].
Proof. reflexivity. Qed.
Theorem old_compilation_excludes_readable_alias pc :
  ~mixed_meaning no_pred(fun _ _ _=>True)alias_rho[]w_entry
    (legacy_compile no_solver mixed_base[]alias_reads 2 0)pc.
Proof.
  intros[[v[u[NL[pa[pb[D[J[First[qa[qb[D2[J2[Second Pure]]]]]]]]]]]]]|[F _]]; [|contradiction].
  destruct First as[N1[M1 Own1]]; destruct Second as[N2[M2 Own2]].
  apply(D 1); [apply Own1; reflexivity|apply J2; left; apply Own2; reflexivity].
Qed.

Example repaired_expansion_keeps_alias_case : expand_arguments no_solver mixed_base[]alias_reads 2=
  [ArgumentPath[Sym 2;Sym 2]3[Storage(Cell(Sym 0)0(Some(Sym 2))) ][AliasLoad.alias_guard(Sym 1)(Sym 0)];
   ArgumentPath[Sym 2;Sym 3]4[Storage(Cell(Sym 1)0(Some(Sym 3)));Storage(Cell(Sym 0)0(Some(Sym 2))) ][fresh_guard(Sym 1)(Sym 0)]].
Proof. reflexivity. Qed.
Theorem repaired_compilation_accepts_readable_alias :
  mixed_meaning no_pred(fun _ _ _=>True)alias_rho[]w_entry
    (compile_arguments_nl no_solver mixed_base[]alias_reads 2 0)(fun a=>a=1).
Proof.
  left; exists 7; split; [exact I|]. exists(fun a=>a=1),(fun _=>False).
  split; [intros a H F; contradiction|]. split; [intro a; tauto|].
  split; [split; [discriminate|split; [reflexivity|intro a; reflexivity]]|].
  split; [constructor; [discriminate|constructor]|intros a F; contradiction].
Qed.
Theorem repaired_alias_cannot_have_two_values pc :
  ~mixed_meaning no_pred(fun _ args _=>args=[7;9])alias_rho[]w_entry
    (compile_arguments_nl no_solver mixed_base[]alias_reads 2 0)pc.
Proof.
  intros[Shared|[Fresh|[F _]]]; [| |contradiction].
  - destruct Shared as[v[Equal Rest]]; change([v;v]=[7;9])in Equal; inversion Equal; congruence.
  - destruct Fresh as[v[u[NL[pa[pb[D[J[First[qa[qb[D2[J2[Second Pure]]]]]]]]]]]]].
    destruct First as[N1[M1 Own1]]; destruct Second as[N2[M2 Own2]].
    apply(D 1); [apply Own1; reflexivity|apply J2; left; apply Own2; reflexivity].
Qed.
