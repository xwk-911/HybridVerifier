From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions MixedMatching MixedConsumeCPS MixedClosure ElaborationClosure ReadArguments ArgumentCoverage
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningDelta RefiningExplicitConsume RefiningExplicitResources
 ResourceCaseAlgebra MixedViewCompilation ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments
 ReadResourceSeeds ReadSeedParameters SeededReadCaseExpansion.
Import ListNotations.
Set Implicit Arguments.
Fixpoint read_condition_atoms cs args :=match cs with
 |[]=>[]
 |c::rest=>let tail:=read_condition_atoms rest(skipn(length(read_condition_arguments c))args)in
   match c with ReadNLCondition id es=>NLAtom id(firstn(length es)args)::tail|ReadGuardCondition _ _=>tail end end.
Definition seeded_case_atoms c start :=read_condition_atoms(read_case_conditions c)
 (skipn(length(read_spine_arguments(read_case_spine c)))(read_seed_parameters c start)).
Lemma read_condition_atoms_sound cs :forall nl rho w args,
 read_conditions_values nl w cs(terms_denote rho args) ->Forall(fun a=>nl_holds nl rho a w)(read_condition_atoms cs args).
Proof.
 induction cs as[|c cs IH]; intros nl rho w args Conditions; [constructor|].
 cbn[read_conditions_values]in Conditions; destruct Conditions as[Head Tail].
 unfold terms_denote in Head,Tail; rewrite firstn_map in Head; rewrite skipn_map in Tail.
 destruct c as[id es|g positive]; cbn[read_condition_atoms read_condition_arguments];
 [constructor; [exact Head|apply IH,Tail]|apply IH,Tail].
Qed.
Lemma seeded_case_atoms_sound nl rho w c start :
 read_case_constraints nl w c(terms_denote rho(read_seed_parameters c start)) ->
 Forall(fun a=>nl_holds nl rho a w)(seeded_case_atoms c start).
Proof.
 intros[Spine Conditions]; apply read_condition_atoms_sound.
 unfold terms_denote in *; rewrite <-skipn_map; exact Conditions.
Qed.
Definition seeded_transfer context c start path :=quote_case_nls(seeded_case_atoms c start)
 (ResourceCase(refinement_delta(h(freeze context))(h(freeze(refined_context path))))(fun _=>True)[]).
Lemma seeded_transfer_meaning pred nl rho w context c start path pc :
 mixed_meaning pred nl rho[]w(seeded_transfer context c start path)pc <->
 heap_meaning pred rho(refinement_delta(h(freeze context))(h(freeze(refined_context path))))(wmem w)pc /\
 Forall(fun a=>nl_holds nl rho a w)(seeded_case_atoms c start).
Proof. unfold seeded_transfer; rewrite quote_case_nls_meaning; unfold case_meaning; cbn; tauto. Qed.
Definition seeded_path_vc pred nl loc s c start path :=HVC loc(freeze s)
 (fun rho w=>exists owned,subperm owned(wperm w) /\
 heap_meaning pred rho(h(freeze(refined_context path)))(wmem w)owned /\seeded_case_checks nl rho w c start path).
Definition certified_seeded_state pred nl loc s c start path :=
 with_heaps(State(freeze s)(seeded_path_vc pred nl loc s c start path::vcs s))
 (h(freeze(refined_context path)))(hopt(freeze s)).
Definition consume_seeded_path pred nl cert check loc context c start path s plan log Q :=
 consume_mixed pred nl cert check(fun _=>true)loc(certified_seeded_state pred nl loc s c start path)
 (seeded_transfer context c start path)plan(seeded_path_vc pred nl loc s c start path::log)Q.
Lemma consume_seeded_path_keeps pred nl cert check loc context c start path s plan log Q :
 preserves_log Q ->forall vc,In vc log ->In vc(snd(consume_seeded_path pred nl cert check loc context c start path s plan log Q)).
Proof. intros Keep vc Member; apply consume_mixed_keeps_log; [exact Keep|right; exact Member]. Qed.
Lemma consume_seeded_path_certificate pred nl rho cert check loc context c start path s w plan log Q final :
 models pred nl rho s w ->preserves_log Q ->
 consume_seeded_path pred nl cert check loc context c start path s plan log Q=(true,final) ->log_valid pred nl final ->
 exists owned,subperm owned(wperm w) /\heap_meaning pred rho(h(freeze(refined_context path)))(wmem w)owned /\seeded_case_checks nl rho w c start path.
Proof.
 intros Model Keep Run Valid.
 assert(In(seeded_path_vc pred nl loc s c start path)final)as Member.
 { pose proof(@consume_mixed_keeps_log pred nl cert check(fun _=>true)loc
   (certified_seeded_state pred nl loc s c start path)(seeded_transfer context c start path)plan
   (seeded_path_vc pred nl loc s c start path::log)Q Keep(seeded_path_vc pred nl loc s c start path)(or_introl eq_refl))as InFinal.
   change(In(seeded_path_vc pred nl loc s c start path)(snd(consume_seeded_path pred nl cert check loc context c start path s plan log Q)))in InFinal.
   rewrite Run in InFinal; exact InFinal. }
 apply Forall_forall with(x:=seeded_path_vc pred nl loc s c start path)in Valid; [exact(Valid rho w Model)|exact Member].
Qed.
Lemma seeded_path_shell check context c start rs path :
 In(rs,path)(expand_seeded_read_case check context c start) ->heap_update_only context(refined_context path).
Proof.
 unfold expand_seeded_read_case; destruct(prepare_read_seed c start)as[resources|]; [|contradiction].
 intro Member; apply in_map_iff in Member as[p[Eq Member]]; inversion Eq; subst.
 eapply heap_update_only_trans with(mid:=add_resources context rs).
 - unfold heap_update_only,add_resources; reflexivity.
 - eapply refining_arguments_shell; exact Member.
Qed.
Lemma seeded_path_transfer_shape check context c start rs path :
 read_spine_storage(read_case_spine c) ->In(rs,path)(expand_seeded_read_case check context c start) ->
 Forall storage_resource(refinement_delta(h(freeze context))(h(freeze(refined_context path)))).
Proof.
 intros Shape; unfold expand_seeded_read_case; destruct(prepare_read_seed c start)as[resources|]eqn:Seed; [|contradiction].
 intro Member; apply in_map_iff in Member as[p[Eq Member]]; inversion Eq; subst.
 eapply explicit_storage_transfer_shape.
 - eapply read_spine_seed_storage; eassumption.
 - exact(@refining_arguments_read_origin(read_case_arguments c)check(add_resources context rs)[](read_seed_next c start)path Member).
Qed.
Theorem consume_seeded_path_sound pred nl rho cert check loc context c start rs path s w plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 models pred nl rho context w ->bounded_state start context ->below start(read_case_vars c) ->read_case_scoped 0 c ->
 read_spine_storage(read_case_spine c) ->In(rs,path)(expand_seeded_read_case check context c start) ->
 preserves_log Q ->consume_seeded_path pred nl cert check loc context c start path s plan log Q=(true,final) ->log_valid pred nl final ->
 exists logical_owned pc retained out ll lf,
 read_case_meaning pred nl rho[]w c logical_owned /\subperm logical_owned pc /\subperm pc(wperm w) /\
 heap_meaning pred rho(refinement_delta(h(freeze context))(h(freeze(refined_context path))))(wmem w)pc /\
 heap_meaning pred rho(h(freeze context))(wmem w)retained /\disjoint pc retained /\subperm retained(wperm(transfer w pc)) /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Context State Vars Scope Shape Member Keep Run Valid.
 destruct(@consume_seeded_path_certificate pred nl rho cert check loc context c start path s w plan log Q final Model Keep Run Valid)
 as[owned[SubFull[Heap Tests]]].
 assert(models pred nl rho(refined_context path)w)as PathModel.
 { eapply heap_update_only_model; [eapply seeded_path_shell; exact Member|exact Context|exact Heap|exact SubFull]. }
 destruct(@seeded_read_case_partition pred nl rho rho check context w c start rs path owned Sound State Vars Scope
 ltac:(intros x H; reflexivity)Member PathModel Tests Heap SubFull)
 as[logical_owned[pd[pb[Source[Included[Delta[Private[Apart[Join[SubSource Retained]]]]]]]]]].
 assert(models pred nl rho(certified_seeded_state pred nl loc s c start path)w)as Certified.
 { destruct Model as[Old Rest]; split; [exists owned; auto|exact Rest]. }
 destruct(@consume_mixed_sound pred nl rho cert check(fun _=>true)loc
 (certified_seeded_state pred nl loc s c start path)w(seeded_transfer context c start path)plan
 (seeded_path_vc pred nl loc s c start path::log)Q final Sound Policy Certified Wf Keep Run Valid)
 as[pc[out[ll[lf[Sub[Target[After[Wout[Next[VL VF]]]]]]]]]].
 apply seeded_transfer_meaning in Target as[Actual NL].
 pose proof(@storage_heap_footprint_unique pred rho _ (wmem w)pc pd
 (@seeded_path_transfer_shape check context c start rs path Shape Member)Actual Delta)as Equal.
 assert(disjoint pc pb)as Disjoint by(intros a A B; apply(Apart a); [apply Equal,A|exact B]).
 exists logical_owned,pc,pb,out,ll,lf; split; [exact Source|].
 split; [intros a Own; apply Equal,Included,Own|]. split; [exact Sub|]. split; [exact Actual|].
 split; [exact Private|]. split; [exact Disjoint|]. split.
 - intros a Own; split; [apply SubFull,Join; right; exact Own|intro Taken; exact(Disjoint a Taken Own)].
 - split; [exact After|]. split; [exact Wout|auto].
Qed.
