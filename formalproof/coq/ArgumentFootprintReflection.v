From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 BoundReadExpressions ReadArguments RefiningLoad RefiningExpressions RefiningControl RefiningArguments
 ExpressionReadFootprint ControlReadFootprint ArgumentReadFootprint ExpressionFootprintReflection ControlFootprintReflection.
Import ListNotations.
Set Implicit Arguments.
Theorem refining_bound_footprint_reflect pred nl rho check s w env e n path owned :
 symcheck_sound check ->In path(expand_refining_bound check s env e n) ->refining_holds rho path ->
 models pred nl rho(refining_state path)w ->heap_meaning pred rho(h(freeze(refining_state path)))(wmem w)owned ->
 exists old reads,heap_meaning pred rho(h(freeze s))(wmem w)old /\
 bound_reads rho env w e(denote rho(refining_value path))reads /\
 forall x,owned x <->trace_footprint old reads x.
Proof.
 intros Sound Member Tests Model Heap; unfold expand_refining_bound in Member.
 destruct(resolve_bound_expr env e)as[resolved|]eqn:Run; [|contradiction].
 destruct(@refining_control_footprint_reflect resolved pred nl rho check s w n path owned Sound Member Tests Model Heap)
 as[old[reads[Old[Trace Equal]]]].
 exists old,reads; split; [exact Old|]. split; [exists resolved; auto|exact Equal].
Qed.
Theorem refining_arguments_footprint_reflect es :forall pred nl rho check s w env n path owned,
 symcheck_sound check ->In path(expand_refining_arguments check s env es n) ->refined_arguments_hold rho path ->
 models pred nl rho(refined_context path)w ->heap_meaning pred rho(h(freeze(refined_context path)))(wmem w)owned ->
 exists old reads,heap_meaning pred rho(h(freeze s))(wmem w)old /\
 argument_reads rho env w es(terms_denote rho(refined_arguments path))reads /\
 forall x,owned x <->trace_footprint old reads x.
Proof.
 induction es as[|e es IH]; intros pred nl rho check s w env n path owned Sound Member Tests Model Heap; cbn in Member.
 - destruct Member as[<-|[]]; exists owned,[]; split; [exact Heap|].
   split; [constructor|intro x; symmetry; apply trace_footprint_nil].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   apply refining_prepend_holds in Tests as[Th Tt].
   destruct(IH pred nl rho check(refining_state head)w env(refining_next head)tail owned Sound Tail Tt Model Heap)
     as[middle[rt[Middle[TraceT EqualT]]]].
   pose proof(@refining_arguments_forget es pred nl rho check(refining_state head)w env(refining_next head)tail Tail Model)as ModelHead.
   destruct(@refining_bound_footprint_reflect pred nl rho check s w env e n head middle Sound Head Th ModelHead Middle)
     as[old[rh[Old[TraceH EqualH]]]].
   exists old,(rh++rt); split; [exact Old|]. split.
   + constructor; assumption.
   + eapply trace_footprint_reflection_compose; eassumption.
Qed.
Theorem refining_arguments_footprint_no_extra es pred nl rho check s w env n path owned :
 symcheck_sound check ->In path(expand_refining_arguments check s env es n) ->refined_arguments_hold rho path ->
 models pred nl rho(refined_context path)w ->heap_meaning pred rho(h(freeze(refined_context path)))(wmem w)owned ->
 exists old reads,heap_meaning pred rho(h(freeze s))(wmem w)old /\subperm old owned /\
 argument_reads rho env w es(terms_denote rho(refined_arguments path))reads /\
 (forall x,owned x <->trace_footprint old reads x) /\
 (forall x,owned x ->~old x ->In x reads).
Proof.
 intros Sound Member Tests Model Heap.
 destruct(@refining_arguments_footprint_reflect es pred nl rho check s w env n path owned Sound Member Tests Model Heap)
 as[old[reads[Old[Trace Equal]]]].
 exists old,reads; split; [exact Old|]. split; [intros x H; apply Equal; left; exact H|].
 split; [exact Trace|]. split; [exact Equal|]. intros x Owned NotOld; apply Equal in Owned; destruct Owned; [contradiction|assumption].
Qed.
