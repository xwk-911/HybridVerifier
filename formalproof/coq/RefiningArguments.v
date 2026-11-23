From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 PredicateConsume ResourceProduction ProductionBinders QuantifiedSupport Expand ControlExpansion AliasExprCoverage
 BoundReadExpressions ReadArguments ArgumentCoverage RefiningLoad RefiningExpressions RefiningControl.
Import ListNotations.
Set Implicit Arguments.

Definition expand_refining_bound check s env e n := match resolve_bound_expr env e with
 |Some resolved=>expand_refining_control check s resolved n|None=>[]end.
Lemma refining_bound_forget pred nl rho check s w env e n p :
 In p(expand_refining_bound check s env e n) ->models pred nl rho(refining_state p)w ->models pred nl rho s w.
Proof.
 unfold expand_refining_bound; destruct(resolve_bound_expr env e); intros Member Model;
 [eapply refining_control_forget; eassumption|contradiction].
Qed.
Theorem refining_bound_correct pred nl rho check s w env e n p :
 symcheck_sound check ->In p(expand_refining_bound check s env e n) ->refining_holds rho p ->
 models pred nl rho(refining_state p)w ->
 bound_evaluates rho(map(denote rho)env)w e(denote rho(refining_value p)).
Proof.
 intros Sound Member Tests Model; unfold expand_refining_bound in Member.
 destruct(resolve_bound_expr env e)as[resolved|]eqn:Res; [|contradiction].
 apply(@resolved_bound_evaluation e env resolved rho w _ Res); eapply refining_control_correct; eassumption.
Qed.
Lemma refining_bound_bounded check s env e n p :
 bounded_state n s ->below n(terms_vars env) ->below n(bound_expr_vars e) ->
 In p(expand_refining_bound check s env e n) ->refining_scoped n p.
Proof.
 intros State Env Vars Member; unfold expand_refining_bound in Member.
 destruct(resolve_bound_expr env e)as[resolved|]eqn:Res; [|contradiction].
 eapply refining_control_bounded; [exact State|exact(@resolve_bound_expr_bounded e env resolved n Env Vars Res)|exact Member].
Qed.
Lemma refining_bound_structure check s env e n p :
 In p(expand_refining_bound check s env e n) ->
 gamma(freeze(refining_state p))=gamma(freeze s) /\
 (Forall storage_resource(h(freeze s))->Forall storage_resource(h(freeze(refining_state p)))).
Proof.
 unfold expand_refining_bound; destruct(resolve_bound_expr env e); intro Member;
 [eapply refining_control_structure; eassumption|contradiction].
Qed.
Theorem refining_bound_coverage pred nl rho check s w env e n value :
 symcheck_sound check ->models pred nl rho s w ->bounded_state n s ->below n(terms_vars env) ->below n(bound_expr_vars e) ->
 bound_expr_scoped(length env)e ->Forall storage_resource(h(freeze s)) ->bound_locals_covered(gamma(freeze s))env e ->
 bound_evaluates rho(map(denote rho)env)w e value ->
 exists rho' p,agrees_below n rho rho' /\In p(expand_refining_bound check s env e n) /\refining_holds rho' p /\
 models pred nl rho'(refining_state p)w /\denote rho'(refining_value p)=value.
Proof.
 intros Sound Model State Env Vars Scope Shape Locals Eval.
 destruct(scoped_bound_expr_resolves e env Scope)as[resolved Res].
 assert(cevaluates rho w resolved value)as E by(apply(@resolved_bound_evaluation e env resolved rho w value Res); exact Eval).
 destruct(@refining_control_coverage resolved pred nl rho check s w n value Sound Model State
  (@resolve_bound_expr_bounded e env resolved n Env Vars Res)Shape(Locals resolved Res)E)as[rho'[p[A[Member Rest]]]].
 exists rho',p; split; [exact A|]. split; [unfold expand_refining_bound; rewrite Res; exact Member|exact Rest].
Qed.

Record refining_argument_path := RefiningArgumentPath {
 refined_arguments:list term; refined_next:nat; refined_context:state; refined_tests:list term }.
Definition refined_arguments_hold rho p := Forall(fun t=>denote rho t<>0)(refined_tests p).
Definition refining_prepend head tail := RefiningArgumentPath
 (refining_value head::refined_arguments tail)(refined_next tail)(refined_context tail)
 (refining_tests head++refined_tests tail).
Fixpoint expand_refining_arguments check context env es n := match es with
 |[]=>[RefiningArgumentPath[]n context[]]
 |e::es=>flat_map(fun head=>map(refining_prepend head)
   (expand_refining_arguments check(refining_state head)env es(refining_next head)))
   (expand_refining_bound check context env e n)end.
Lemma refining_prepend_holds rho head tail :
 refined_arguments_hold rho(refining_prepend head tail) <->refining_holds rho head /\refined_arguments_hold rho tail.
Proof. unfold refined_arguments_hold,refining_holds; cbn; apply Forall_app. Qed.
Theorem refining_arguments_forget es : forall pred nl rho check context w env n p,
 In p(expand_refining_arguments check context env es n) ->
 models pred nl rho(refined_context p)w ->models pred nl rho context w.
Proof.
 induction es as[|e es IH]; intros pred nl rho check context w env n p Member Model; cbn in Member.
 - destruct Member as[<-|[]]; exact Model.
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   eapply refining_bound_forget; [exact Head|]. eapply IH; [exact Tail|exact Model].
Qed.
Theorem refining_arguments_correct es : forall pred nl rho check context w env n p,
 symcheck_sound check ->In p(expand_refining_arguments check context env es n) ->refined_arguments_hold rho p ->
 models pred nl rho(refined_context p)w ->
 arguments_evaluate rho(map(denote rho)env)w es(terms_denote rho(refined_arguments p)).
Proof.
 induction es as[|e es IH]; intros pred nl rho check context w env n p Sound Member Tests Model; cbn in Member.
 - destruct Member as[<-|[]]; constructor.
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   apply refining_prepend_holds in Tests as[Th Tt]; constructor.
   + eapply refining_bound_correct; [exact Sound|exact Head|exact Th|].
     eapply refining_arguments_forget; [exact Tail|exact Model].
   + exact(IH pred nl rho check(refining_state head)w env(refining_next head)tail Sound Tail Tt Model).
Qed.
Theorem refining_arguments_bounded es : forall check context env n p,
 bounded_state n context ->below n(terms_vars env) ->below n(arguments_vars es) ->
 In p(expand_refining_arguments check context env es n) ->
 n<=refined_next p /\bounded_state(refined_next p)(refined_context p) /\
 below(refined_next p)(terms_vars(refined_arguments p)) /\below(refined_next p)(terms_vars(refined_tests p)).
Proof.
 induction es as[|e es IH]; intros check context env n p State Env Vars Member; cbn in Member.
 - destruct Member as[<-|[]]; split; [cbn; lia|]. split; [exact State|]. split; intros x F; contradiction.
 - change(below n(bound_expr_vars e++arguments_vars es))in Vars; apply below_app in Vars as[Expr Rest].
   apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   destruct(@refining_bound_bounded check context env e n head State Env Expr Head)as[Leh[Sh[Vh Th]]].
   destruct(IH check(refining_state head)env(refining_next head)tail Sh
    (@below_mono n _ _ Leh Env)(@below_mono n _ _ Leh Rest)Tail)as[Let[St[Vt Tt]]].
   split; [cbn; lia|]. split; [exact St|]. split.
   + change(below(refined_next tail)(term_vars(refining_value head)++terms_vars(refined_arguments tail))).
     apply below_app; split; [eapply below_mono; eauto|exact Vt].
   + unfold terms_vars; cbn; rewrite flat_map_app; apply below_app; split; [eapply below_mono; eauto|exact Tt].
Qed.
Theorem refining_arguments_structure es : forall check context env n p,
 In p(expand_refining_arguments check context env es n) ->
 gamma(freeze(refined_context p))=gamma(freeze context) /\
 (Forall storage_resource(h(freeze context))->Forall storage_resource(h(freeze(refined_context p)))).
Proof.
 induction es as[|e es IH]; intros check context env n p Member; cbn in Member.
 - destruct Member as[<-|[]]; split; [reflexivity|auto].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   destruct(@refining_bound_structure check context env e n head Head)as[Gh Sh].
   destruct(IH check(refining_state head)env(refining_next head)tail Tail)as[Gt St].
   split; [cbn; congruence|auto].
Qed.
Theorem refining_arguments_arity es : forall check context env n p,
 In p(expand_refining_arguments check context env es n) ->length(refined_arguments p)=length es.
Proof.
 induction es as[|e es IH]; intros check context env n p Member; cbn in Member.
 - destruct Member as[<-|[]]; reflexivity.
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   cbn; f_equal; eapply IH; exact Tail.
Qed.
Theorem refining_arguments_coverage es : forall pred nl rho check s w env n values,
 symcheck_sound check ->models pred nl rho s w ->bounded_state n s ->below n(terms_vars env) ->below n(arguments_vars es) ->
 arguments_scoped(length env)es ->Forall storage_resource(h(freeze s)) ->argument_locals_covered(gamma(freeze s))env es ->
 arguments_evaluate rho(map(denote rho)env)w es values ->
 exists rho' p,agrees_below n rho rho' /\In p(expand_refining_arguments check s env es n) /\refined_arguments_hold rho' p /\
 models pred nl rho'(refined_context p)w /\terms_denote rho'(refined_arguments p)=values.
Proof.
 induction es as[|e es IH]; intros pred nl rho check s w env n values Sound Model State Env Vars Scope Shape Locals Eval.
 - inversion Eval; subst; exists rho,(RefiningArgumentPath[]n s[]); split; [intros x Lt; reflexivity|].
   split; [left; reflexivity|]. split; [constructor|]. split; [exact Model|reflexivity].
 - inversion Eval; subst; inversion Scope as[|a rest Se Ses]; subst; inversion Locals as[|a rest Le Les]; subst.
   change(below n(bound_expr_vars e++arguments_vars es))in Vars; apply below_app in Vars as[Ve Ves].
   match goal with E:bound_evaluates rho(map(denote rho)env)w e ?v |- _=>
    destruct(@refining_bound_coverage pred nl rho check s w env e n v Sound Model State Env Ve Se Shape Le E)
     as[rho1[head[A1[Head[Th[Model1 Value1]]]]]] end.
   destruct(@refining_bound_bounded check s env e n head State Env Ve Head)as[Leh[Sh[Vh Bh]]].
   destruct(@refining_bound_structure check s env e n head Head)as[Gamma KeepShape].
   assert(argument_locals_covered(gamma(freeze(refining_state head)))env es)as Les1 by(rewrite Gamma; exact Les).
   match goal with E:Forall2(bound_evaluates rho(map(denote rho)env)w)es ?vs |- _=>
    assert(arguments_evaluate rho1(map(denote rho1)env)w es vs)as Eval1 by
     (apply(@arguments_evaluate_below_agree es env n rho rho1 w vs Ses Env Ves A1); exact E);
    destruct(IH pred nl rho1 check(refining_state head)w env(refining_next head)vs Sound Model1 Sh
     (@below_mono n _ _ Leh Env)(@below_mono n _ _ Leh Ves)Ses(KeepShape Shape)Les1 Eval1)
     as[rho2[tail[A2[Tail[Tt[Model2 Value2]]]]]] end.
   exists rho2,(refining_prepend head tail); split; [eapply agrees_compose; eassumption|].
   split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_map; exact Tail]|].
   split; [apply refining_prepend_holds; split; [eapply refining_holds_shift; eassumption|exact Tt]|].
   split; [exact Model2|].
   change(denote rho2(refining_value head)::terms_denote rho2(refined_arguments tail)=y::l').
   rewrite(@term_below_agree _ rho1 rho2 _ Vh A2),Value1,Value2; reflexivity.
Qed.
