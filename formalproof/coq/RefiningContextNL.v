From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders ResourceProduction Expand ControlExpansion
 BoundReadExpressions ReadArguments ArgumentCoverage SourceArgumentCompilation MixedAssertions MixedClosure MixedReadExpansion
 RefiningLoad RefiningExpressions RefiningControl RefiningArguments RefiningHeapOrigin.
Import ListNotations.
Set Implicit Arguments.

Definition heap_update_only s out := out=with_heaps s(h(freeze out))(hopt(freeze s)).
Lemma heap_update_only_refl s : heap_update_only s s.
Proof. destruct s as[[b ns hs os gs ps]log]; reflexivity. Qed.
Lemma heap_update_only_trans s mid out : heap_update_only s mid ->heap_update_only mid out ->heap_update_only s out.
Proof.
 unfold heap_update_only; intros A B; rewrite A in B; cbn in B.
 rewrite B; destruct s as[[b ns hs os gs ps]log]; reflexivity.
Qed.
Lemma refining_load_shell check s a T n p : In p(expand_refining_load check s a T n) ->heap_update_only s(refining_state p).
Proof.
 intro Member; apply in_app_iff in Member as[Old|New];
 [apply in_map_iff in Old as[q[<- Member]]|apply in_map_iff in New as[[b hs][<- Member]]]; reflexivity.
Qed.
Lemma refining_expr_shell e : forall check s n p,In p(expand_refining_expr check s e n) ->heap_update_only s(refining_state p).
Proof.
 induction e as[t|x T|e IH T|op e IH|op a IHa b IHb]; intros check s n p Member; cbn in Member.
 - destruct Member as[<-|[]]; apply heap_update_only_refl.
 - destruct(get_local x(gamma(freeze s))); [eapply refining_load_shell; eassumption|contradiction].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   eapply heap_update_only_trans; [eapply IH; exact Head|cbn; eapply refining_load_shell; exact Tail].
 - apply in_map_iff in Member as[head[<- Head]]; exact(IH check s n head Head).
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   eapply heap_update_only_trans; [eapply IHa; exact Head|cbn; eapply IHb; exact Tail].
Qed.
Lemma refining_control_shell e : forall check s n p,In p(expand_refining_control check s e n) ->heap_update_only s(refining_state p).
Proof.
 induction e as[e|g IHg a IHa b IHb|op e IH|op a IHa b IHb|e IH T]; intros check s n p Member; cbn in Member.
 - eapply refining_expr_shell; eassumption.
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_app_iff in Tail as[A|B].
   + apply in_map_iff in A as[tail[<- Tail]]; eapply heap_update_only_trans; [eapply IHg; exact Head|cbn; eapply IHa; exact Tail].
   + apply in_map_iff in B as[tail[<- Tail]]; eapply heap_update_only_trans; [eapply IHg; exact Head|cbn; eapply IHb; exact Tail].
 - apply in_map_iff in Member as[head[<- Head]]; exact(IH check s n head Head).
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   eapply heap_update_only_trans; [eapply IHa; exact Head|cbn; eapply IHb; exact Tail].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   eapply heap_update_only_trans; [eapply IH; exact Head|cbn; eapply refining_load_shell; exact Tail].
Qed.
Lemma refining_arguments_shell es : forall check s env n p,
 In p(expand_refining_arguments check s env es n) ->heap_update_only s(refined_context p).
Proof.
 induction es as[|e es IH]; intros check s env n p Member; cbn in Member.
 - destruct Member as[<-|[]]; apply heap_update_only_refl.
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   eapply heap_update_only_trans; [|cbn; eapply IH; exact Tail].
   unfold expand_refining_bound in Head; destruct(resolve_bound_expr env e); [eapply refining_control_shell; exact Head|contradiction].
Qed.
Lemma heap_update_only_model pred nl rho s out w owned :
 heap_update_only s out ->models pred nl rho s w ->
 heap_meaning pred rho(h(freeze out))(wmem w)owned ->subperm owned(wperm w) ->models pred nl rho out w.
Proof.
 intros Shell[Old Rest]Heap Sub; rewrite Shell; split; [exists owned; auto|exact Rest].
Qed.

(* This formula owns the ENTIRE expanded context. It is not the transfer-only
   assertion: the retained prefix/suffix partition remains explicit below. *)
Definition open_refining_context id p := HNL id(map QFree(refined_arguments p))
 (quote_read_body(h(freeze(refined_context p)))(refined_tests p)).
Definition close_refining_context origin id p := close_mixed origin(refined_next p-origin)(open_refining_context id p).
Fixpoint close_refining_contexts origin id ps := match ps with
 |[]=>HPhi(QAtom(QRelation(fun _=>False)[]))
 |p::ps=>HOr(close_refining_context origin id p)(close_refining_contexts origin id ps)end.
Definition compile_refining_context check s env es origin id :=
 close_refining_contexts origin id(expand_refining_arguments check s env es origin).
Lemma open_refining_context_meaning pred nl rho env w id p owned :
 mixed_meaning pred nl rho env w(open_refining_context id p)owned <->
 nl id(terms_denote rho(refined_arguments p))w /\
 heap_meaning pred rho(h(freeze(refined_context p)))(wmem w)owned /\refined_arguments_hold rho p.
Proof. unfold open_refining_context; cbn[mixed_meaning]; rewrite eval_free_terms,quote_read_body_meaning; reflexivity. Qed.
Lemma open_refining_context_bounded n id p :
 bounded_state n(refined_context p) ->below n(terms_vars(refined_arguments p)) ->below n(terms_vars(refined_tests p)) ->
 below n(hformula_vars(open_refining_context id p)).
Proof.
 intros State Values Tests; unfold open_refining_context; cbn[hformula_vars].
 rewrite free_term_vars,quote_read_body_vars; apply below_app; split; [exact Values|].
 apply below_app; split; [apply bound_h,State|exact Tests].
Qed.
Lemma closed_refining_context_meaning pred nl rho w origin id p owned :
 origin<=refined_next p ->below(refined_next p)(hformula_vars(open_refining_context id p)) ->
 mixed_meaning pred nl rho[]w(close_refining_context origin id p)owned <->
 exists rho',agrees_below origin rho rho' /\nl id(terms_denote rho'(refined_arguments p))w /\
 heap_meaning pred rho'(h(freeze(refined_context p)))(wmem w)owned /\refined_arguments_hold rho' p.
Proof.
 intros Le Bound; unfold close_refining_context; rewrite close_mixed_meaning by
 (replace(origin+(refined_next p-origin))with(refined_next p)by lia; exact Bound).
 unfold expanded_mixed_meaning; setoid_rewrite open_refining_context_meaning; reflexivity.
Qed.
Lemma close_refining_contexts_member pred nl rho w origin id ps owned :
 mixed_meaning pred nl rho[]w(close_refining_contexts origin id ps)owned <->
 exists p,In p ps /\mixed_meaning pred nl rho[]w(close_refining_context origin id p)owned.
Proof.
 induction ps as[|p ps IH]; cbn[mixed_meaning close_refining_contexts]; [cbn; unfold pure; firstorder|].
 rewrite IH; split.
 - intros[H|[q[Member H]]]; [exists p|exists q]; cbn; auto.
 - intros[q[[<-|Member]H]]; [left; exact H|right; exists q; auto].
Qed.
Lemma compile_refining_context_bounded check s env es origin id :
 below origin(hformula_vars(compile_refining_context check s env es origin id)).
Proof.
 unfold compile_refining_context; induction(expand_refining_arguments check s env es origin)as[|p ps IH]; cbn.
 - intros x F; contradiction.
 - apply below_app; split; [apply close_mixed_bounded|exact IH].
Qed.
Theorem source_refining_context_compile pred nl rho check s w env es origin id :
 symcheck_sound check ->models pred nl rho s w ->bounded_state origin s ->
 below origin(terms_vars env) ->below origin(arguments_vars es) ->arguments_scoped(length env)es ->
 Forall storage_resource(h(freeze s)) ->argument_locals_covered(gamma(freeze s))env es ->
 source_argument_nl nl rho env w es id ->exists owned,
 mixed_meaning pred nl rho[]w(compile_refining_context check s env es origin id)owned /\subperm owned(wperm w).
Proof.
 intros Sound Model State Env Vars Scope Shape Locals[values[Eval NL]].
 destruct(@refining_arguments_coverage es pred nl rho check s w env origin values
 Sound Model State Env Vars Scope Shape Locals Eval)as[rho'[p[Agree[Member[Tests[Out Values]]]]]].
 destruct(proj1 Out)as[owned[Sub Heap]]; exists owned; split; [|exact Sub].
 apply close_refining_contexts_member; exists p; split; [exact Member|].
 destruct(@refining_arguments_bounded es check s env origin p State Env Vars Member)as[Le[St[Vt Tt]]].
 apply(@closed_refining_context_meaning pred nl rho w origin id p owned Le
 (@open_refining_context_bounded _ id p St Vt Tt)); exists rho'; split; [exact Agree|].
 split; [rewrite Values; exact NL|auto].
Qed.
Theorem compiled_refining_context_evaluates pred nl rho check s w env es origin id owned :
 symcheck_sound check ->models pred nl rho s w ->bounded_state origin s ->
 below origin(terms_vars env) ->below origin(arguments_vars es) ->arguments_scoped(length env)es ->
 mixed_meaning pred nl rho[]w(compile_refining_context check s env es origin id)owned ->subperm owned(wperm w) ->
 source_argument_nl nl rho env w es id.
Proof.
 intros Sound Model State Env Vars Scope Formula Sub; apply close_refining_contexts_member in Formula as[p[Member Formula]].
 destruct(@refining_arguments_bounded es check s env origin p State Env Vars Member)as[Le[St[Vt Tt]]].
 apply(@closed_refining_context_meaning pred nl rho w origin id p owned Le
 (@open_refining_context_bounded _ id p St Vt Tt))in Formula.
 destruct Formula as[rho'[Agree[NL[Heap Tests]]]].
 assert(models pred nl rho' s w)as Old.
 { apply(@snapshot_agree pred nl rho rho'(freeze s)w(bounded_agreement State Agree)); exact Model. }
 assert(models pred nl rho'(refined_context p)w)as Out.
 { eapply heap_update_only_model; [eapply refining_arguments_shell; exact Member|exact Old|exact Heap|exact Sub]. }
 exists(terms_denote rho'(refined_arguments p)); split; [|exact NL].
 apply(@arguments_evaluate_below_agree es env origin rho rho' w _ Scope Env Vars Agree).
 exact(@refining_arguments_correct es pred nl rho' check s w env origin p Sound Member Tests Out).
Qed.
Theorem source_refining_context_equivalent pred nl rho check s w env es origin id :
 symcheck_sound check ->models pred nl rho s w ->bounded_state origin s ->
 below origin(terms_vars env) ->below origin(arguments_vars es) ->arguments_scoped(length env)es ->
 Forall storage_resource(h(freeze s)) ->argument_locals_covered(gamma(freeze s))env es ->
 (source_argument_nl nl rho env w es id <->exists owned,
 mixed_meaning pred nl rho[]w(compile_refining_context check s env es origin id)owned /\subperm owned(wperm w)).
Proof.
 intros Sound Model State Env Vars Scope Shape Locals; split.
 - eapply source_refining_context_compile; eassumption.
 - intros[owned[Formula Sub]]; eapply compiled_refining_context_evaluates; eassumption.
Qed.

Theorem compiled_refining_context_partition pred nl rho check s w env es origin id owned :
 bounded_state origin s ->below origin(terms_vars env) ->below origin(arguments_vars es) ->
 mixed_meaning pred nl rho[]w(compile_refining_context check s env es origin id)owned ->
 exists rho' p added retained,agrees_below origin rho rho' /\
 In p(expand_refining_arguments check s env es origin) /\nl id(terms_denote rho'(refined_arguments p))w /\
 heap_meaning pred rho'(refinement_delta(h(freeze s))(h(freeze(refined_context p))))(wmem w)added /\
 heap_meaning pred rho'(refinement_base(h(freeze s))(h(freeze(refined_context p))))(wmem w)retained /\
 heap_meaning pred rho'(h(freeze s))(wmem w)retained /\disjoint added retained /\joins added retained owned.
Proof.
 intros State Env Vars Formula; apply close_refining_contexts_member in Formula as[p[Member Formula]].
 destruct(@refining_arguments_bounded es check s env origin p State Env Vars Member)as[Le[St[Vt Tt]]].
 apply(@closed_refining_context_meaning pred nl rho w origin id p owned Le
 (@open_refining_context_bounded _ id p St Vt Tt))in Formula.
 destruct Formula as[rho'[Agree[NL[Heap Tests]]]].
 destruct(@refining_arguments_footprints pred rho' check s env es origin p(wmem w)owned Member Heap)
 as[added[retained[Delta[Base[Old[Apart Join]]]]]].
 exists rho',p,added,retained; split; [exact Agree|]. split; [exact Member|]. split; [exact NL|].
 split; [exact Delta|]. split; [exact Base|]. split; [exact Old|auto].
Qed.

From HybridQCP Require Import MixedProduction BranchCPS.
Definition clear_ordinary_context s := with_heaps s[](hopt(freeze s)).
Definition produce_refining_context check context env es origin id log Q :=
 produce_mixed check(clear_ordinary_context context)
 (compile_refining_context check context env es origin id)origin log Q.
Lemma clear_ordinary_context_model pred nl rho s w :
 models pred nl rho s w ->models pred nl rho(clear_ordinary_context s)w.
Proof.
 intros[Old Rest]; split; [|exact Rest]. exists(fun _=>False); split; intros a F; contradiction.
Qed.
Lemma clear_ordinary_context_bounded n s : bounded_state n s ->bounded_state n(clear_ordinary_context s).
Proof.
 intros Bound x Member; apply Bound; unfold snapshot_vars; apply in_or_app; right; exact Member.
Qed.
Theorem produce_refining_context_sound pred nl rho check context w env es origin id log Q final :
 symcheck_sound check ->models pred nl rho context w ->heap_wf(freeze context) ->bounded_state origin context ->
 below origin(terms_vars env) ->below origin(arguments_vars es) ->arguments_scoped(length env)es ->
 Forall storage_resource(h(freeze context)) ->argument_locals_covered(gamma(freeze context))env es ->
 source_argument_nl nl rho env w es id ->(forall next,preserves_log(Q next)) ->
 produce_refining_context check context env es origin id log Q=(true,final) ->log_valid pred nl final ->
 exists rho' next out pout owned ll lf,
 agrees_below origin rho rho' /\origin<=next /\bounded_state next out /\
 models pred nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning pred rho'(h(freeze out))(wmem w)pout /\joins(fun _=>False)owned pout /\
 Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Model Wf State Env Vars Scope Shape Locals Source Keep Run Valid.
 destruct(@source_refining_context_compile pred nl rho check context w env es origin id
 Sound Model State Env Vars Scope Shape Locals Source)as[owned[Formula Sub]].
 destruct(@produce_mixed_sound pred nl rho check(clear_ordinary_context context)w
 (compile_refining_context check context env es origin id)origin(fun _=>False)owned log Q final
 Sound(clear_ordinary_context_model Model)Wf(clear_ordinary_context_bounded State)
 (@compile_refining_context_bounded check context env es origin id)
 ltac:(intros a F; contradiction)ltac:(intros a F; contradiction)Formula Sub
 ltac:(intros a H F; contradiction)Keep Run Valid)
 as[rho'[next[out[pout[ll[lf Facts]]]]]].
 exists rho',next,out,pout,owned,ll,lf; exact Facts.
Qed.
