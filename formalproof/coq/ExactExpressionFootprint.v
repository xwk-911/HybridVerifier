From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions
 PredicateConsume ResourceProduction ProductionBinders QuantifiedSupport Expand ControlExpansion AliasLoad
 AliasExprCoverage RefiningLoad RefiningExpressions GuardedResourceViews ExactLoadFootprint ExpressionReadFootprint.
Import ListNotations.
Set Implicit Arguments.

Theorem refining_expr_exact_footprint e :forall pred nl rho check s w n value reads old,
 symcheck_sound check ->models pred nl rho s w ->bounded_state n s ->below n(expr_vars e) ->
 Forall storage_resource(h(freeze s)) ->expr_locals_covered(gamma(freeze s))e ->
 expression_reads rho w e value reads ->heap_meaning pred rho(h(freeze s))(wmem w)old ->subperm old(wperm w) ->
 exists rho' path,agrees_below n rho rho' /\In path(expand_refining_expr check s e n) /\
 refining_holds rho' path /\models pred nl rho'(refining_state path)w /\denote rho'(refining_value path)=value /\
 heap_meaning pred rho'(h(freeze(refining_state path)))(wmem w)(trace_footprint old reads).
Proof.
 induction e as[t|x T|e IH T|op e IH|op a IHa b IHb];
 intros pred nl rho check s w n value reads old Sound Model State Vars Shape Locals Trace Heap Sub; cbn in Vars,Locals.
 - inversion Trace; subst. exists rho,(RefiningLoadPath s t n []); split; [intros x Lt; reflexivity|].
   split; [left; reflexivity|]. split; [constructor|]. split; [exact Model|]. split; [reflexivity|].
   eapply heap_footprint_equivalent; [intro x; symmetry; apply trace_footprint_nil|exact Heap].
 - destruct Locals as[address Get]; inversion Trace; subst.
   pose proof(@get_local_sound rho(gamma(freeze s))(wenv w)x address(proj1(proj2(proj2 Model)))Get)as Addr.
   match goal with H:wenv w x=Some ?ptr |- _=>assert(ptr=denote rho address)by congruence; subst ptr end.
   destruct(@storage_load_exact pred nl rho check s w address T n value old Sound Model State
     (@get_local_bounded n s x address State Get)Shape Heap Sub ltac:(assumption)ltac:(assumption)ltac:(assumption))
     as[rho'[path[Agree[Member[Tests[Out[Val Result]]]]]]].
   exists rho',path; split; [exact Agree|]. split; [cbn; rewrite Get; exact Member|].
   split; [exact Tests|]. split; [exact Out|]. split; [exact Val|].
   eapply heap_footprint_equivalent; [intro z; symmetry; apply trace_footprint_singleton|exact Result].
 - inversion Trace; subst.
   match goal with E:expression_reads rho w e ?pointer ?rs |- _=>
     destruct(IH pred nl rho check s w n pointer rs old Sound Model State Vars Shape Locals E Heap Sub)
       as[rho1[head[A1[Head[Th[Model1[Value1 Heap1]]]]]]];
     assert(subperm(trace_footprint old rs)(wperm w))as Sub1 by(eapply trace_footprint_owned; eassumption)
   end.
   destruct(@refining_expr_bounded e check s n head State Vars Head)as[Leh[Sh[Vh Bh]]].
   pose proof(proj2(@refining_expr_structure e check s n head Head)Shape)as Shape1.
   destruct(@storage_load_exact pred nl rho1 check(refining_state head)w
     (refining_value head)T(refining_next head)value _ Sound Model1 Sh Vh Shape1 Heap1 Sub1
     ltac:(rewrite Value1; assumption)ltac:(rewrite Value1; assumption)ltac:(rewrite Value1; assumption))
     as[rho2[tail[A2[Tail[Tt[Model2[Value2 Heap2]]]]]]].
   exists rho2,(refining_join(fun _ v=>v)head tail); split; [eapply agrees_compose; eassumption|].
   split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_map; exact Tail]|].
   split; [apply refining_join_holds; split; [eapply refining_holds_shift; eassumption|exact Tt]|].
   split; [exact Model2|]. split; [exact Value2|].
   eapply heap_footprint_equivalent; [|exact Heap2].
   intro z; rewrite Value1; apply trace_footprint_read.
 - inversion Trace; subst.
   match goal with E:expression_reads rho w e ?v ?rs |- _=>
     destruct(IH pred nl rho check s w n v rs old Sound Model State Vars Shape Locals E Heap Sub)
       as[rho'[path[A[Member[Tests[Out[Value Result]]]]]]] end.
   exists rho',(refining_unary op path); split; [exact A|]. split; [apply in_map; exact Member|].
   split; [exact Tests|]. split; [exact Out|]. split; [cbn; rewrite Value; reflexivity|exact Result].
 - apply below_app in Vars as[Va Vb]; destruct Locals as[La Lb]; inversion Trace; subst.
   match goal with E:expression_reads rho w a ?v ?ra |- _=>
     destruct(IHa pred nl rho check s w n v ra old Sound Model State Va Shape La E Heap Sub)
       as[rho1[head[A1[Head[Th[Model1[Value1 Heap1]]]]]]];
     assert(subperm(trace_footprint old ra)(wperm w))as Sub1 by(eapply trace_footprint_owned; eassumption)
   end.
   destruct(@refining_expr_bounded a check s n head State Va Head)as[Leh[Sh[Vh Bh]]].
   destruct(@refining_expr_structure a check s n head Head)as[Gamma KeepShape].
   assert(expr_locals_covered(gamma(freeze(refining_state head)))b)as Lb1 by(rewrite Gamma; exact Lb).
   match goal with E:expression_reads rho w b ?u ?rb |- _=>
     assert(expression_reads rho1 w b u rb)as Trace1 by(eapply expression_reads_agree; [exact E|exact(bounded_agreement Vb A1)]);
     destruct(IHb pred nl rho1 check(refining_state head)w(refining_next head)u rb _ Sound Model1 Sh
       (@below_mono n _ _ Leh Vb)(KeepShape Shape)Lb1 Trace1 Heap1 Sub1)
       as[rho2[tail[A2[Tail[Tt[Model2[Value2 Heap2]]]]]]] end.
   exists rho2,(refining_join(Binary op)head tail); split; [eapply agrees_compose; eassumption|].
   split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_map; exact Tail]|].
   split; [apply refining_join_holds; split; [eapply refining_holds_shift; eassumption|exact Tt]|].
   split; [exact Model2|]. split.
   + cbn; rewrite(@term_below_agree _ rho1 rho2 _ Vh A2),Value1,Value2; reflexivity.
   + eapply heap_footprint_equivalent; [intro z; apply trace_footprint_append|exact Heap2].
Qed.
