From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes QuantifiedAssertions BoundReadExpressions ReadArguments
 ReadSourceAssertions NLFootprintSupport TemplateCall HybridCallBoundary ObservedSupportedCallFrame.
From HybridQCPWork Require Import ScopedObservedPartialContracts.
Import ListNotations.
Set Implicit Arguments.
Definition fixed_zero_return :function_semantics :=fun _ _ before value after=>value=0 /\after=before.
Definition fixed_zero_pre :=ReadAtom ReadEmp[].
Definition fixed_zero_post :=ReadAtom(ReadPure(fun values=>values=[0;0]))[BValue(QBound 0);BValue(QFree(Sym 0))].
Theorem fixed_zero_has_scoped_contract pred nl demand :
 observed_scoped_partial_contract pred nl demand[0](fun _=>0)fixed_zero_return 0 fixed_zero_pre fixed_zero_post.
Proof.
 intros rho values before logical private value after Scope LogicalSub PrivateSub Apart Pre[Value After]; subst value after.
 split.
 - constructor; [intros a Own; reflexivity|exact PrivateSub|reflexivity].
 - exists(fun _=>False); split.
   + exists[0;0]; split.
     * constructor; [constructor; reflexivity|]. constructor; [|constructor].
       constructor; cbn; f_equal; symmetry; apply(Scope 0); left; reflexivity.
     * split; [reflexivity|intros a H; exact H].
   + split; [intros a H; contradiction|intros a H; contradiction].
Qed.
(* The source return value uses the ambient Sym interpretation. A universal
   assertion valuation contract would incorrectly forget that correspondence. *)
Theorem fixed_zero_lacks_universal_contract pred nl demand :
 ~observed_supported_partial_contract pred nl demand fixed_zero_return 0 fixed_zero_pre fixed_zero_post.
Proof.
 intro Contract.
 set(w:=World(fun _=>None)(fun _=>False)(fun _=>None)).
 assert(read_source_meaning pred(supported_nl nl demand(wperm w))(fun _=>1)[]w fixed_zero_pre(fun _=>False))as Pre.
 { exists[]; split; [constructor|split; [reflexivity|intros a H; exact H]]. }
 destruct(Contract(fun _=>1)[]w(fun _=>False)(fun _=>False)0 w
 ltac:(intros a H; contradiction)ltac:(intros a H; contradiction)ltac:(intros a H; contradiction)Pre ltac:(split; reflexivity))
 as[Effect[returned[Post Rest]]].
 destruct Post as[values[Arguments[Equal Empty]]]; subst values.
 inversion Arguments as[|e v es vs First Tail]; subst.
 inversion Tail as[|e' v' es' vs' Second Last]; subst.
 inversion Second; subst; cbn in *; discriminate.
Qed.
