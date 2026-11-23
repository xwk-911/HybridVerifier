From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions
 Expand ControlExpansion AliasLoad RefiningLoad RefiningExpressions ExactLoadFootprint
 ExpressionReadFootprint LoadFootprintReflection.
Import ListNotations.
Set Implicit Arguments.
Lemma trace_footprint_reflection_compose old middle owned head tail :
 (forall x,middle x <->trace_footprint old head x) ->
 (forall x,owned x <->trace_footprint middle tail x) ->
 forall x,owned x <->trace_footprint old(head++tail)x.
Proof.
 intros Head Tail x; rewrite(Tail x); unfold trace_footprint; rewrite(Head x),in_app_iff.
 unfold trace_footprint; tauto.
Qed.
Lemma load_trace_reflection_compose old middle owned reads address :
 (forall x,middle x <->trace_footprint old reads x) ->
 (forall x,owned x <->load_footprint middle address x) ->
 forall x,owned x <->trace_footprint old(reads++[address])x.
Proof.
 intros Head Tail x; rewrite(Tail x); unfold load_footprint; rewrite(Head x).
 change(load_footprint(trace_footprint old reads)address x <->trace_footprint old(reads++[address])x).
 apply trace_footprint_read.
Qed.
Theorem refining_expr_footprint_reflect e :forall pred nl rho check s w n path owned,
 symcheck_sound check ->In path(expand_refining_expr check s e n) ->refining_holds rho path ->
 models pred nl rho(refining_state path)w ->heap_meaning pred rho(h(freeze(refining_state path)))(wmem w)owned ->
 exists old reads,heap_meaning pred rho(h(freeze s))(wmem w)old /\
 expression_reads rho w e(denote rho(refining_value path))reads /\
 forall x,owned x <->trace_footprint old reads x.
Proof.
 induction e as[t|x T|e IH T|op e IH|op a IHa b IHb];
 intros pred nl rho check s w n path owned Sound Member Tests Model Heap; cbn in Member.
 - destruct Member as[<-|[]]; exists owned,[]; split; [exact Heap|].
   split; [constructor|intro x; symmetry; apply trace_footprint_nil].
 - destruct(get_local x(gamma(freeze s)))as[address|]eqn:Get; [|contradiction].
   destruct(@refining_load_exact_reflection pred nl rho check s w address T n path owned Sound Member Tests Model Heap)
     as[old[Old[Sub[Equal[Own[NZ Read]]]]]].
   pose proof(@refining_load_forget pred nl rho check s w address T n path Member Model)as Before.
   exists old,[denote rho address]; split; [exact Old|]. split.
   + eapply XR_local; [eapply get_local_sound; [exact(proj1(proj2(proj2 Before)))|exact Get]|exact Own|exact NZ|exact Read].
   + intro z; rewrite(Equal z); symmetry; apply trace_footprint_singleton.
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   apply refining_join_holds in Tests as[Th Tt].
   destruct(@refining_load_exact_reflection pred nl rho check(refining_state head)w(refining_value head)T
     (refining_next head)tail owned Sound Tail Tt Model Heap)as[middle[Middle[Sub[EqualTail[Own[NZ Read]]]]]].
   pose proof(@refining_load_forget pred nl rho check(refining_state head)w(refining_value head)T(refining_next head)tail Tail Model)as ModelHead.
   destruct(IH pred nl rho check s w n head middle Sound Head Th ModelHead Middle)as[old[reads[Old[Trace EqualHead]]]].
   exists old,(reads++[denote rho(refining_value head)]); split; [exact Old|]. split.
   + eapply XR_read; [exact Trace|exact Own|exact NZ|exact Read].
   + eapply load_trace_reflection_compose; eassumption.
 - apply in_map_iff in Member as[head[<- Head]].
   destruct(IH pred nl rho check s w n head owned Sound Head Tests Model Heap)as[old[reads[Old[Trace Equal]]]].
   exists old,reads; split; [exact Old|]. split; [constructor; exact Trace|exact Equal].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   apply refining_join_holds in Tests as[Th Tt].
   destruct(IHb pred nl rho check(refining_state head)w(refining_next head)tail owned Sound Tail Tt Model Heap)
     as[middle[rb[Middle[TraceB EqualB]]]].
   pose proof(@refining_expr_forget b pred nl rho check(refining_state head)w(refining_next head)tail Tail Model)as ModelHead.
   destruct(IHa pred nl rho check s w n head middle Sound Head Th ModelHead Middle)as[old[ra[Old[TraceA EqualA]]]].
   exists old,(ra++rb); split; [exact Old|]. split.
   + constructor; assumption.
   + eapply trace_footprint_reflection_compose; eassumption.
Qed.
