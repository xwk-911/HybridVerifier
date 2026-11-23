From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 ProductionBinders QuantifiedSupport AliasExprCoverage BoundReadExpressions ReadArguments ArgumentCoverage
 RefiningLoad RefiningExpressions RefiningControl RefiningArguments GuardedResourceViews
 ExpressionReadFootprint ControlReadFootprint ArgumentReadFootprint ExactControlFootprint.
Import ListNotations.
Set Implicit Arguments.
Theorem refining_bound_exact_footprint pred nl rho check s w env e n value reads old :
 symcheck_sound check ->models pred nl rho s w ->bounded_state n s ->below n(terms_vars env) ->below n(bound_expr_vars e) ->
 Forall storage_resource(h(freeze s)) ->bound_locals_covered(gamma(freeze s))env e ->
 bound_reads rho env w e value reads ->heap_meaning pred rho(h(freeze s))(wmem w)old ->subperm old(wperm w) ->
 exists rho' p,agrees_below n rho rho' /\In p(expand_refining_bound check s env e n) /\refining_holds rho' p /\
 models pred nl rho'(refining_state p)w /\denote rho'(refining_value p)=value /\
 heap_meaning pred rho'(h(freeze(refining_state p)))(wmem w)(trace_footprint old reads).
Proof.
 intros Sound Model State Env Vars Shape Locals[resolved[Run Trace]]Heap Sub.
 destruct(@refining_control_exact_footprint resolved pred nl rho check s w n value reads old Sound Model State
   (@resolve_bound_expr_bounded e env resolved n Env Vars Run)Shape(Locals resolved Run)Trace Heap Sub)
   as[rho'[p[A[Member Rest]]]].
 exists rho',p; split; [exact A|]. split; [unfold expand_refining_bound; rewrite Run; exact Member|exact Rest].
Qed.
Theorem refining_arguments_exact_footprint es :forall pred nl rho check s w env n values reads old,
 symcheck_sound check ->models pred nl rho s w ->bounded_state n s ->below n(terms_vars env) ->below n(arguments_vars es) ->
 Forall storage_resource(h(freeze s)) ->argument_locals_covered(gamma(freeze s))env es ->
 argument_reads rho env w es values reads ->heap_meaning pred rho(h(freeze s))(wmem w)old ->subperm old(wperm w) ->
 exists rho' p,agrees_below n rho rho' /\In p(expand_refining_arguments check s env es n) /\refined_arguments_hold rho' p /\
 models pred nl rho'(refined_context p)w /\terms_denote rho'(refined_arguments p)=values /\
 heap_meaning pred rho'(h(freeze(refined_context p)))(wmem w)(trace_footprint old reads).
Proof.
 induction es as[|e es IH]; intros pred nl rho check s w env n values reads old Sound Model State Env Vars Shape Locals Trace Heap Sub.
 - inversion Trace; subst; exists rho,(RefiningArgumentPath[]n s[]); split; [intros x Lt; reflexivity|].
   split; [left; reflexivity|]. split; [constructor|]. split; [exact Model|]. split; [reflexivity|].
   eapply heap_footprint_equivalent; [intro x; symmetry; apply trace_footprint_nil|exact Heap].
 - inversion Trace as[|ee rest val vals rh rt HeadTrace TailTrace]; subst; inversion Locals as[|a rest Le Les]; subst.
   change(below n(bound_expr_vars e++arguments_vars es))in Vars; apply below_app in Vars as[Ve Ves].
   match goal with E:bound_reads rho env w e ?v ?rh |- _=>
     destruct(@refining_bound_exact_footprint pred nl rho check s w env e n v rh old Sound Model State Env Ve Shape Le E Heap Sub)
       as[rho1[head[A1[Head[Th[Model1[Value1 Heap1]]]]]]];
     assert(subperm(trace_footprint old rh)(wperm w))as Sub1 by(eapply bound_trace_footprint_owned; eassumption) end.
   destruct(@refining_bound_bounded check s env e n head State Env Ve Head)as[Leh[Sh[Vh Bh]]].
   destruct(@refining_bound_structure check s env e n head Head)as[Gamma KeepShape].
   assert(argument_locals_covered(gamma(freeze(refining_state head)))env es)as Les1 by(rewrite Gamma; exact Les).
   match goal with E:argument_reads rho env w es ?vs ?rt |- _=>
     assert(argument_reads rho1 env w es vs rt)as Trace1 by(eapply argument_reads_agree; [exact E|exact Env|exact Ves|exact A1]);
     destruct(IH pred nl rho1 check(refining_state head)w env(refining_next head)vs rt _ Sound Model1 Sh
       (@below_mono n _ _ Leh Env)(@below_mono n _ _ Leh Ves)(KeepShape Shape)Les1 Trace1 Heap1 Sub1)
       as[rho2[tail[A2[Tail[Tt[Model2[Value2 Heap2]]]]]]] end.
   exists rho2,(refining_prepend head tail); split; [eapply agrees_compose; eassumption|].
   split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_map; exact Tail]|].
   split; [apply refining_prepend_holds; split; [eapply refining_holds_shift; eassumption|exact Tt]|].
   split; [exact Model2|]. split.
   + change(denote rho2(refining_value head)::terms_denote rho2(refined_arguments tail)=val::vals).
     rewrite(@term_below_agree _ rho1 rho2 _ Vh A2),Value1,Value2; reflexivity.
   + eapply heap_footprint_equivalent; [intro x; apply trace_footprint_append|exact Heap2].
Qed.
