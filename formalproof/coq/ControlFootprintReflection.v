From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 Expand ControlExpansion AliasLoad RefiningLoad RefiningExpressions RefiningControl ExactLoadFootprint
 ExpressionReadFootprint ControlReadFootprint LoadFootprintReflection ExpressionFootprintReflection.
Import ListNotations.
Set Implicit Arguments.
Theorem refining_control_footprint_reflect e :forall pred nl rho check s w n path owned,
 symcheck_sound check ->In path(expand_refining_control check s e n) ->refining_holds rho path ->
 models pred nl rho(refining_state path)w ->heap_meaning pred rho(h(freeze(refining_state path)))(wmem w)owned ->
 exists old reads,heap_meaning pred rho(h(freeze s))(wmem w)old /\
 control_reads rho w e(denote rho(refining_value path))reads /\
 forall x,owned x <->trace_footprint old reads x.
Proof.
 induction e as[e|g IHg a IHa b IHb|op e IH|op a IHa b IHb|e IH T];
 intros pred nl rho check s w n path owned Sound Member Tests Model Heap; cbn in Member.
 - destruct(@refining_expr_footprint_reflect e pred nl rho check s w n path owned Sound Member Tests Model Heap)
     as[old[reads[Old[Trace Equal]]]].
   exists old,reads; split; [exact Old|]. split; [constructor; exact Trace|exact Equal].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_app_iff in Tail as[Yes|No].
   + apply in_map_iff in Yes as[tail[<- Tail]]; apply refining_guard_holds in Tests as[Th[Guard Tt]].
     destruct(IHa pred nl rho check(refining_state head)w(refining_next head)tail owned Sound Tail Tt Model Heap)
       as[middle[ra[Middle[TraceA EqualA]]]].
     pose proof(@refining_control_forget a pred nl rho check(refining_state head)w(refining_next head)tail Tail Model)as ModelHead.
     destruct(IHg pred nl rho check s w n head middle Sound Head Th ModelHead Middle)as[old[rg[Old[TraceG EqualG]]]].
     exists old,(rg++ra); split; [exact Old|]. split.
     * eapply CR_true; [exact TraceG|exact Guard|exact TraceA].
     * eapply trace_footprint_reflection_compose; eassumption.
   + apply in_map_iff in No as[tail[<- Tail]]; apply refining_guard_holds in Tests as[Th[Guard Tt]].
     destruct(IHb pred nl rho check(refining_state head)w(refining_next head)tail owned Sound Tail Tt Model Heap)
       as[middle[rb[Middle[TraceB EqualB]]]].
     pose proof(@refining_control_forget b pred nl rho check(refining_state head)w(refining_next head)tail Tail Model)as ModelHead.
     destruct(IHg pred nl rho check s w n head middle Sound Head Th ModelHead Middle)as[old[rg[Old[TraceG EqualG]]]].
     exists old,(rg++rb); split; [exact Old|]. split.
     * apply CR_false; [rewrite <-Guard; exact TraceG|exact TraceB].
     * eapply trace_footprint_reflection_compose; eassumption.
 - apply in_map_iff in Member as[head[<- Head]].
   destruct(IH pred nl rho check s w n head owned Sound Head Tests Model Heap)as[old[reads[Old[Trace Equal]]]].
   exists old,reads; split; [exact Old|]. split; [constructor; exact Trace|exact Equal].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   apply refining_join_holds in Tests as[Th Tt].
   destruct(IHb pred nl rho check(refining_state head)w(refining_next head)tail owned Sound Tail Tt Model Heap)
     as[middle[rb[Middle[TraceB EqualB]]]].
   pose proof(@refining_control_forget b pred nl rho check(refining_state head)w(refining_next head)tail Tail Model)as ModelHead.
   destruct(IHa pred nl rho check s w n head middle Sound Head Th ModelHead Middle)as[old[ra[Old[TraceA EqualA]]]].
   exists old,(ra++rb); split; [exact Old|]. split.
   + constructor; assumption.
   + eapply trace_footprint_reflection_compose; eassumption.

 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   apply refining_join_holds in Tests as[Th Tt].
   destruct(@refining_load_exact_reflection pred nl rho check(refining_state head)w(refining_value head)T
     (refining_next head)tail owned Sound Tail Tt Model Heap)as[middle[Middle[Sub[EqualTail[Own[NZ Read]]]]]].
   pose proof(@refining_load_forget pred nl rho check(refining_state head)w(refining_value head)T(refining_next head)tail Tail Model)as ModelHead.
   destruct(IH pred nl rho check s w n head middle Sound Head Th ModelHead Middle)as[old[reads[Old[Trace EqualHead]]]].
   exists old,(reads++[denote rho(refining_value head)]); split; [exact Old|]. split.
   + eapply CR_read; [exact Trace|exact Own|exact NZ|exact Read].
   + eapply load_trace_reflection_compose; eassumption.
Qed.
