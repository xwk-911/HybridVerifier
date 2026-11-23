From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ProduceCPS
 PredicateConsume PredicatePrecision QuantifiedAssertions MixedAssertions ReadArguments BoundReadExpressions
 RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningDelta RefiningPathConsume
 CheckedArgumentExposure TracedHeapOrigin TracedReadReflection TaggedReadPartition TaggedHeapRefinement.
Import ListNotations.
Set Implicit Arguments.
Definition restore_refining_base context path out :=with_heaps out
 (refinement_base(h(freeze context))(h(freeze(refined_context path))))(hopt(freeze out)).
Definition consume_refining_fixed_frame pred nl cert check loc context env es id path s plan log Q :=
 check_argument_exposure pred context env es loc log(fun _ logs=>
 consume_refining_path pred nl cert check loc context id path s plan logs
 (fun out ll=>Q(restore_refining_base context path out)ll)).
Lemma consume_refining_fixed_frame_keeps pred nl cert check loc context env es id path s plan log Q :
 preserves_log Q ->forall v,In v log ->In v(snd(consume_refining_fixed_frame pred nl cert check loc context env es id path s plan log Q)).
Proof.
 intro Keep; apply check_argument_exposure_keeps; intros checked logs; apply consume_refining_path_keeps.
 intros out ll; apply Keep.
Qed.
Theorem consume_refining_fixed_frame_sound pred nl rho cert check loc context env es n id path s w total plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 models pred nl rho context w ->In path(expand_refining_arguments check context env es n) ->
 heap_meaning pred rho(h(freeze context))(wmem w)total ->subperm total(wperm w) ->
 preserves_log Q ->consume_refining_fixed_frame pred nl cert check loc context env es id path s plan log Q=(true,final) ->
 log_valid pred nl final ->exists pc out ll lf,
 arguments_evaluate rho(map(denote rho)env)w es(terms_denote rho(refined_arguments path)) /\
 nl id(terms_denote rho(refined_arguments path))w /\subperm pc(wperm w) /\
 heap_meaning pred rho(refinement_delta(h(freeze context))(h(freeze(refined_context path))))(wmem w)pc /\
 disjoint pc total /\subperm total(wperm(transfer w pc)) /\
 h(freeze out)=refinement_base(h(freeze context))(h(freeze(refined_context path))) /\
 heap_meaning pred rho(h(freeze out))(wmem w)total /\symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Context Member Old SubTotal Keep Run Valid.
 assert(preserves_log(fun out ll=>Q(restore_refining_base context path out)ll))as KeepRestored by(intros out ll; apply Keep).
 destruct(@check_argument_exposure_sound pred nl rho context w env es loc log
 (fun _ logs=>consume_refining_path pred nl cert check loc context id path s plan logs
 (fun out ll=>Q(restore_refining_base context path out)ll))final Context
 ltac:(intros checked logs; apply consume_refining_path_keeps,KeepRestored)Run Valid)
 as(checked & logs & Freeze & Goal & Step & Input).
 destruct Goal as[Locals Coverage].
 destruct(@consume_refining_path_certificate pred nl rho cert check loc context id path s w plan logs
 (fun out ll=>Q(restore_refining_base context path out)ll)final Model KeepRestored Step Valid)
 as[owned[SubFull Full]].
 apply open_refining_context_meaning in Full as[NL[Heap Tests]].
 assert(models pred nl rho(refined_context path)w)as Expanded.
 { eapply heap_update_only_model; [eapply refining_arguments_shell; exact Member|exact Context|exact Heap|exact SubFull]. }
 destruct(@refining_arguments_traced_reflect es pred nl rho check context w env n path Sound Member Tests Expanded)
 as[reads[Trace Origin]].
 destruct(@consume_refining_path_sound pred nl rho cert check loc context env es n id path s w plan logs
 (fun out ll=>Q(restore_refining_base context path out)ll)final Sound Policy Model Wf Context Member KeepRestored Step Valid)
 as(pc & retained & out & ll & lf & Eval & NL' & Sub & Delta & Base & Before & Apart & Retained & After & Wout & Next & VL & VF).
 pose proof(@exposed_delta_disjoint pred rho(h(freeze context))(h(freeze(refined_context path)))reads(wmem w)pc _ total
 Origin(@refining_arguments_delta_initialized check context env es n path Member)
 (Coverage total _ reads Old Trace)Delta Base Apart)as FixedApart.
 assert(subperm total(wperm(transfer w pc)))as FixedSub.
 { intros x Owned; split; [apply SubTotal,Owned|intro Taken; exact(FixedApart x Taken Owned)]. }
 destruct(refined_heap_partition(@refining_arguments_origin es check context env n path Member))as[Shape Ref].
 assert(heap_meaning pred rho(refinement_base(h(freeze context))(h(freeze(refined_context path))))(wmem w)total)as FixedBase.
 { eapply resources_refine_rebuild; eassumption. }
 exists pc,(restore_refining_base context path out),ll,lf.
 split; [exact Eval|]; split; [exact NL'|]; split; [exact Sub|]; split; [exact Delta|]; split; [exact FixedApart|].
 split; [exact FixedSub|]; split; [reflexivity|]; split; [exact FixedBase|]; split.
 - destruct After as[Ordinary Rest]; split; [exists total; split; [exact FixedSub|exact FixedBase]|exact Rest].
 - split; [exact Wout|]; split; [exact Next|]; split; assumption.
Qed.

From HybridQCP Require Import TaggedHeapPartition.
Definition consume_tagged_refining_frame pred nl cert check loc context tags env es id path s plan log K :=
 consume_refining_fixed_frame pred nl cert check loc context env es id path s plan log
 (fun out ll=>K out(refine_tags tags(h(freeze out)))ll).
Theorem consume_tagged_refining_frame_sound pred nl rho cert check loc context tags env es n id path s w logical private total plan log K final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 models pred nl rho context w ->In path(expand_refining_arguments check context env es n) ->map snd tags=h(freeze context) ->
 heap_meaning pred rho(partition_side true tags)(wmem w)logical ->heap_meaning pred rho(partition_side false tags)(wmem w)private ->
 disjoint logical private ->joins logical private total ->subperm total(wperm w) ->
 (forall out tags ll v,In v ll ->In v(snd(K out tags ll))) ->
 consume_tagged_refining_frame pred nl cert check loc context tags env es id path s plan log K=(true,final) ->log_valid pred nl final ->
 exists pc out restored ll lf,
 arguments_evaluate rho(map(denote rho)env)w es(terms_denote rho(refined_arguments path)) /\
 nl id(terms_denote rho(refined_arguments path))w /\subperm pc(wperm w) /\
 disjoint pc total /\subperm total(wperm(transfer w pc)) /\
 map snd restored=h(freeze out) /\heap_meaning pred rho(partition_side true restored)(wmem w)logical /\
 heap_meaning pred rho(partition_side false restored)(wmem w)private /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 K out restored ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Context Member Shape L P D J Sub Keep Run Valid.
 assert(heap_meaning pred rho(h(freeze context))(wmem w)total)as Old by(rewrite <-Shape; eapply partition_heap_join; eassumption).
 destruct(@consume_refining_fixed_frame_sound pred nl rho cert check loc context env es n id path s w total plan log
 (fun out ll=>K out(refine_tags tags(h(freeze out)))ll)final Sound Policy Model Wf Context Member Old Sub
 ltac:(intros out ll; apply Keep)Run Valid)
 as(pc & out & ll & lf & Eval & NL & Subpc & Delta & Apart & Retained & Restored & Heap & After & Wout & Next & VL & VF).
 destruct(refined_heap_partition(@refining_arguments_origin es check context env n path Member))as[Parts Ref].
 assert(Forall2 resource_refines(map snd tags)(h(freeze out)))as Refined by(rewrite Shape,Restored; exact Ref).
 destruct(@refine_tags_fixed_partition pred rho tags(h(freeze out))(wmem w)logical private total Refined L P Heap)as[L' P'].
 exists pc,out,(refine_tags tags(h(freeze out))),ll,lf.
 split; [exact Eval|]; split; [exact NL|]; split; [exact Subpc|]; split; [exact Apart|]; split; [exact Retained|].
 split; [apply refine_tags_erasure,Refined|]; split; [exact L'|]; split; [exact P'|]; split; [exact After|].
 split; [exact Wout|]; split; [exact Next|]; split; assumption.
Qed.
