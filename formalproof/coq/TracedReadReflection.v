From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 Expand ControlExpansion AliasLoad RefiningLoad RefiningExpressions RefiningControl RefiningArguments
 BoundReadExpressions ReadArguments ExpressionReadFootprint ControlReadFootprint ArgumentReadFootprint TracedHeapOrigin.
Import ListNotations.
Set Implicit Arguments.
Theorem refining_expr_traced_reflect e :forall pred nl rho check s w n path,
 symcheck_sound check ->In path(expand_refining_expr check s e n) ->refining_holds rho path ->
 models pred nl rho(refining_state path)w ->exists reads,
 expression_reads rho w e(denote rho(refining_value path))reads /\
 traced_heap_origin rho(h(freeze s))(h(freeze(refining_state path)))reads.
Proof.
 induction e as[t|x T|e IH T|op e IH|op a IHa b IHb];
 intros pred nl rho check s w n path Sound Member Tests Model; cbn in Member.
 - destruct Member as[<-|[]]; exists []; split; [constructor|apply traced_origin_refl].
 - destruct(get_local x(gamma(freeze s)))as[address|]eqn:Get; [|contradiction].
   destruct(@refining_load_correct pred nl rho check s w address T n path Sound Member Tests Model)as[Own[NZ Read]].
   pose proof(@refining_load_forget pred nl rho check s w address T n path Member Model)as Before.
   exists[denote rho address]; split.
   + eapply XR_local; [eapply get_local_sound; [exact(proj1(proj2(proj2 Before)))|exact Get]|exact Own|exact NZ|exact Read].
   + eapply refining_load_traced_origin; exact Member.
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   apply refining_join_holds in Tests as[Th Tt].
   destruct(@refining_load_correct pred nl rho check(refining_state head)w(refining_value head)T(refining_next head)tail Sound Tail Tt Model)as[Own[NZ Read]].
   pose proof(@refining_load_forget pred nl rho check(refining_state head)w(refining_value head)T(refining_next head)tail Tail Model)as ModelHead.
   destruct(IH pred nl rho check s w n head Sound Head Th ModelHead)as[reads[Trace Origin]].
   exists(reads++[denote rho(refining_value head)]); split.
   + eapply XR_read; eassumption.
   + eapply traced_origin_trans; [exact Origin|cbn; eapply refining_load_traced_origin; exact Tail].
 - apply in_map_iff in Member as[head[<- Head]].
   destruct(IH pred nl rho check s w n head Sound Head Tests Model)as[reads[Trace Origin]].
   exists reads; split; [constructor; exact Trace|exact Origin].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   apply refining_join_holds in Tests as[Th Tt].
   destruct(IHb pred nl rho check(refining_state head)w(refining_next head)tail Sound Tail Tt Model)as[rb[TraceB OriginB]].
   pose proof(@refining_expr_forget b pred nl rho check(refining_state head)w(refining_next head)tail Tail Model)as ModelHead.
   destruct(IHa pred nl rho check s w n head Sound Head Th ModelHead)as[ra[TraceA OriginA]].
   exists(ra++rb); split; [constructor; assumption|eapply traced_origin_trans; eassumption].
Qed.
Theorem refining_control_traced_reflect e :forall pred nl rho check s w n path,
 symcheck_sound check ->In path(expand_refining_control check s e n) ->refining_holds rho path ->
 models pred nl rho(refining_state path)w ->exists reads,
 control_reads rho w e(denote rho(refining_value path))reads /\
 traced_heap_origin rho(h(freeze s))(h(freeze(refining_state path)))reads.
Proof.
 induction e as[e|g IHg a IHa b IHb|op e IH|op a IHa b IHb|e IH T];
 intros pred nl rho check s w n path Sound Member Tests Model; cbn in Member.
 - destruct(@refining_expr_traced_reflect e pred nl rho check s w n path Sound Member Tests Model)as[reads[Trace Origin]].
   exists reads; split; [constructor; exact Trace|exact Origin].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_app_iff in Tail as[Yes|No].
   + apply in_map_iff in Yes as[tail[<- Tail]]; apply refining_guard_holds in Tests as[Th[Guard Tt]].
     destruct(IHa pred nl rho check(refining_state head)w(refining_next head)tail Sound Tail Tt Model)as[ra[TraceA OriginA]].
     pose proof(@refining_control_forget a pred nl rho check(refining_state head)w(refining_next head)tail Tail Model)as ModelHead.
     destruct(IHg pred nl rho check s w n head Sound Head Th ModelHead)as[rg[TraceG OriginG]].
     exists(rg++ra); split; [eapply CR_true; eassumption|eapply traced_origin_trans; eassumption].
   + apply in_map_iff in No as[tail[<- Tail]]; apply refining_guard_holds in Tests as[Th[Guard Tt]].
     destruct(IHb pred nl rho check(refining_state head)w(refining_next head)tail Sound Tail Tt Model)as[rb[TraceB OriginB]].
     pose proof(@refining_control_forget b pred nl rho check(refining_state head)w(refining_next head)tail Tail Model)as ModelHead.
     destruct(IHg pred nl rho check s w n head Sound Head Th ModelHead)as[rg[TraceG OriginG]].
     exists(rg++rb); split.
     * apply CR_false; [rewrite <-Guard; exact TraceG|exact TraceB].
     * eapply traced_origin_trans; eassumption.
 - apply in_map_iff in Member as[head[<- Head]].
   destruct(IH pred nl rho check s w n head Sound Head Tests Model)as[reads[Trace Origin]].
   exists reads; split; [constructor; exact Trace|exact Origin].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   apply refining_join_holds in Tests as[Th Tt].
   destruct(IHb pred nl rho check(refining_state head)w(refining_next head)tail Sound Tail Tt Model)as[rb[TraceB OriginB]].
   pose proof(@refining_control_forget b pred nl rho check(refining_state head)w(refining_next head)tail Tail Model)as ModelHead.
   destruct(IHa pred nl rho check s w n head Sound Head Th ModelHead)as[ra[TraceA OriginA]].
   exists(ra++rb); split; [constructor; assumption|eapply traced_origin_trans; eassumption].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   apply refining_join_holds in Tests as[Th Tt].
   destruct(@refining_load_correct pred nl rho check(refining_state head)w(refining_value head)T(refining_next head)tail Sound Tail Tt Model)as[Own[NZ Read]].
   pose proof(@refining_load_forget pred nl rho check(refining_state head)w(refining_value head)T(refining_next head)tail Tail Model)as ModelHead.
   destruct(IH pred nl rho check s w n head Sound Head Th ModelHead)as[reads[Trace Origin]].
   exists(reads++[denote rho(refining_value head)]); split.
   + eapply CR_read; eassumption.
   + eapply traced_origin_trans; [exact Origin|cbn; eapply refining_load_traced_origin; exact Tail].
Qed.
Theorem refining_bound_traced_reflect pred nl rho check s w env e n path :
 symcheck_sound check ->In path(expand_refining_bound check s env e n) ->refining_holds rho path ->
 models pred nl rho(refining_state path)w ->exists reads,
 bound_reads rho env w e(denote rho(refining_value path))reads /\
 traced_heap_origin rho(h(freeze s))(h(freeze(refining_state path)))reads.
Proof.
 intros Sound Member Tests Model; unfold expand_refining_bound in Member.
 destruct(resolve_bound_expr env e)as[resolved|]eqn:Run; [|contradiction].
 destruct(@refining_control_traced_reflect resolved pred nl rho check s w n path Sound Member Tests Model)as[reads[Trace Origin]].
 exists reads; split; [exists resolved; auto|exact Origin].
Qed.
Theorem refining_arguments_traced_reflect es :forall pred nl rho check s w env n path,
 symcheck_sound check ->In path(expand_refining_arguments check s env es n) ->refined_arguments_hold rho path ->
 models pred nl rho(refined_context path)w ->exists reads,
 argument_reads rho env w es(terms_denote rho(refined_arguments path))reads /\
 traced_heap_origin rho(h(freeze s))(h(freeze(refined_context path)))reads.
Proof.
 induction es as[|e es IH]; intros pred nl rho check s w env n path Sound Member Tests Model; cbn in Member.
 - destruct Member as[<-|[]]; exists []; split; [constructor|apply traced_origin_refl].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   apply refining_prepend_holds in Tests as[Th Tt].
   destruct(IH pred nl rho check(refining_state head)w env(refining_next head)tail Sound Tail Tt Model)as[rt[TraceT OriginT]].
   pose proof(@refining_arguments_forget es pred nl rho check(refining_state head)w env(refining_next head)tail Tail Model)as ModelHead.
   destruct(@refining_bound_traced_reflect pred nl rho check s w env e n head Sound Head Th ModelHead)as[rh[TraceH OriginH]].
   exists(rh++rt); split; [constructor; assumption|eapply traced_origin_trans; eassumption].
Qed.
