From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions MixedMatching MixedConsumeCPS MixedClosure ElaborationClosure ReadArguments ArgumentCoverage
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningWitnesses RefiningExplicitConsume
 ResourceCaseAlgebra MixedViewCompilation ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments
 ReadResourceSeeds ReadSeedParameters SeededReadCaseExpansion SeededReadConsume SeededReadCompilation.
Import ListNotations.
Set Implicit Arguments.
Definition witness_seed_parameters c start witnesses :=map(witness_term start witnesses)(read_seed_parameters c start).
Lemma witness_seeded_path_meaning pred nl rho w c params path start witnesses owned :
 mixed_meaning pred nl rho[]w(open_seeded_path c(map(witness_term start witnesses)params)(witness_path start witnesses path))owned <->
 mixed_meaning pred nl(env_valuation start rho(terms_denote rho witnesses))[]w(open_seeded_path c params path)owned.
Proof.
 rewrite !open_seeded_path_meaning; cbn[refined_arguments witness_path refined_context freeze with_heaps h].
 rewrite witness_heap_meaning,!witness_terms_meaning.
 unfold refined_arguments_hold; cbn[refined_tests witness_path]; rewrite witness_tests_meaning; reflexivity.
Qed.
Lemma witnessed_seeded_path_closed pred nl rho w check context c start rs path witnesses owned :
 bounded_state start context ->below start(read_case_vars c) ->In(rs,path)(expand_seeded_read_case check context c start) ->
 mixed_meaning pred nl rho[]w(open_seeded_path c(witness_seed_parameters c start witnesses)(witness_path start witnesses path))owned ->
 mixed_meaning pred nl rho[]w(close_seeded_path c start path)owned.
Proof.
 intros State Vars Member Formula; apply witness_seeded_path_meaning in Formula.
 apply(@closed_seeded_path_meaning pred nl rho w check context c start rs path owned State Vars Member).
 exists(env_valuation start rho(terms_denote rho witnesses)); split; [apply env_valuation_agrees|].
 apply open_seeded_path_meaning in Formula; exact Formula.
Qed.
Lemma witness_seeded_delta private path start witnesses :
 refinement_delta private(h(freeze(refined_context(witness_path start witnesses path))))=
 map(witness_resource start witnesses)(refinement_delta private(h(freeze(refined_context path)))).
Proof. unfold refinement_delta; cbn[refined_context witness_path freeze with_heaps h]; rewrite length_map,firstn_map; reflexivity. Qed.
Definition witnessed_seed_transfer context c start path witnesses :=quote_case_nls(read_parameter_atoms c(witness_seed_parameters c start witnesses))
 (ResourceCase(refinement_delta(h(freeze context))(h(freeze(refined_context(witness_path start witnesses path)))))(fun _=>True)[]).
Lemma witnessed_seed_transfer_meaning pred nl rho w context c start path witnesses pc :
 mixed_meaning pred nl rho[]w(witnessed_seed_transfer context c start path witnesses)pc <->
 heap_meaning pred rho(refinement_delta(h(freeze context))(h(freeze(refined_context(witness_path start witnesses path)))))(wmem w)pc /\
 Forall(fun a=>nl_holds nl rho a w)(read_parameter_atoms c(witness_seed_parameters c start witnesses)).
Proof. unfold witnessed_seed_transfer; rewrite quote_case_nls_meaning; unfold case_meaning; cbn; tauto. Qed.
Definition witnessed_seed_vc pred nl loc s c start path witnesses :=HVC loc(freeze s)
 (mixed_goal pred nl(open_seeded_path c(witness_seed_parameters c start witnesses)(witness_path start witnesses path))).
Definition certified_witnessed_seed pred nl loc s c start path witnesses :=
 with_heaps(State(freeze s)(witnessed_seed_vc pred nl loc s c start path witnesses::vcs s))
 (h(freeze(refined_context(witness_path start witnesses path))))(hopt(freeze s)).
Definition consume_witnessed_seed pred nl cert check loc context c start path witnesses s plan log Q :=
 consume_mixed pred nl cert check(fun _=>true)loc(certified_witnessed_seed pred nl loc s c start path witnesses)
 (witnessed_seed_transfer context c start path witnesses)plan(witnessed_seed_vc pred nl loc s c start path witnesses::log)Q.
Lemma consume_witnessed_seed_certificate pred nl rho cert check loc context c start path witnesses s w plan log Q final :
 models pred nl rho s w ->preserves_log Q ->
 consume_witnessed_seed pred nl cert check loc context c start path witnesses s plan log Q=(true,final) ->log_valid pred nl final ->
 exists owned,subperm owned(wperm w) /\
 mixed_meaning pred nl rho[]w(open_seeded_path c(witness_seed_parameters c start witnesses)(witness_path start witnesses path))owned.
Proof.
 intros Model Keep Run Valid.
 assert(In(witnessed_seed_vc pred nl loc s c start path witnesses)final)as Member.
 { pose proof(@consume_mixed_keeps_log pred nl cert check(fun _=>true)loc
   (certified_witnessed_seed pred nl loc s c start path witnesses)(witnessed_seed_transfer context c start path witnesses)plan
   (witnessed_seed_vc pred nl loc s c start path witnesses::log)Q Keep(witnessed_seed_vc pred nl loc s c start path witnesses)(or_introl eq_refl))as InFinal.
   change(In(witnessed_seed_vc pred nl loc s c start path witnesses)(snd(consume_witnessed_seed pred nl cert check loc context c start path witnesses s plan log Q)))in InFinal.
   rewrite Run in InFinal; exact InFinal. }
 apply Forall_forall with(x:=witnessed_seed_vc pred nl loc s c start path witnesses)in Valid; [exact(Valid rho w Model)|exact Member].
Qed.
Theorem consume_witnessed_seed_sound pred nl rho cert check loc context c start rs path witnesses s w plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 models pred nl rho context w ->bounded_state start context ->below start(read_case_vars c) ->read_case_scoped 0 c ->
 read_spine_storage(read_case_spine c) ->In(rs,path)(expand_seeded_read_case check context c start) ->
 preserves_log Q ->consume_witnessed_seed pred nl cert check loc context c start path witnesses s plan log Q=(true,final) ->log_valid pred nl final ->
 exists owned logical_owned pc retained out ll lf,
 mixed_meaning pred nl rho[]w(compile_seeded_case check context c start)owned /\subperm owned(wperm w) /\
 read_case_meaning pred nl rho[]w c logical_owned /\subperm logical_owned pc /\subperm pc(wperm w) /\
 heap_meaning pred rho(refinement_delta(h(freeze context))(h(freeze(refined_context(witness_path start witnesses path)))))(wmem w)pc /\
 heap_meaning pred rho(h(freeze context))(wmem w)retained /\disjoint pc retained /\subperm retained(wperm(transfer w pc)) /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Context State Vars Scope Shape Member Keep Run Valid.
 destruct(@consume_witnessed_seed_certificate pred nl rho cert check loc context c start path witnesses s w plan log Q final Model Keep Run Valid)
 as[owned[SubFull Formula]].
 assert(mixed_meaning pred nl rho[]w(compile_seeded_case check context c start)owned)as Closed.
 { apply close_seeded_paths_member; exists rs,path; split; [exact Member|]. eapply witnessed_seeded_path_closed; eassumption. }
 pose proof Formula as Raw; apply witness_seeded_path_meaning in Raw; apply open_seeded_path_meaning in Raw as[Heap Tests].
 set(rho':=env_valuation start rho(terms_denote rho witnesses)).
 assert(agrees_below start rho rho')as Agree by apply env_valuation_agrees.
 assert(models pred nl rho' context w)as Old by(apply(@snapshot_agree pred nl rho rho'(freeze context)w(bounded_agreement State Agree)); exact Context).
 assert(models pred nl rho'(refined_context path)w)as PathModel.
 { eapply heap_update_only_model; [eapply seeded_path_shell; exact Member|exact Old|exact Heap|exact SubFull]. }
 destruct(@seeded_read_case_partition pred nl rho rho' check context w c start rs path owned Sound State Vars Scope Agree Member PathModel Tests Heap SubFull)
 as[logical_owned[pd[pb[Source[Included[Delta[Private[Apart[Join[SubSource Retained]]]]]]]]]].
 apply open_seeded_path_meaning in Formula as[WitnessHeap WitnessChecks].
 assert(models pred nl rho(certified_witnessed_seed pred nl loc s c start path witnesses)w)as Certified.
 { destruct Model as[OldModel Rest]; split; [exists owned; auto|exact Rest]. }
 destruct(@consume_mixed_sound pred nl rho cert check(fun _=>true)loc
 (certified_witnessed_seed pred nl loc s c start path witnesses)w(witnessed_seed_transfer context c start path witnesses)plan
 (witnessed_seed_vc pred nl loc s c start path witnesses::log)Q final Sound Policy Certified Wf Keep Run Valid)
 as[pc[out[ll[lf[Sub[Target[After[Wout[Next[VL VF]]]]]]]]]].
 apply witnessed_seed_transfer_meaning in Target as[Actual NL].
 pose proof Actual as ActualRaw; rewrite witness_seeded_delta in ActualRaw; apply witness_heap_meaning in ActualRaw.
 pose proof(@storage_heap_footprint_unique pred rho' _ (wmem w)pc pd
 (@seeded_path_transfer_shape check context c start rs path Shape Member)ActualRaw Delta)as Equal.
 assert(disjoint pc pb)as Disjoint by(intros a A B; apply(Apart a); [apply Equal,A|exact B]).
 exists owned,logical_owned,pc,pb,out,ll,lf; split; [exact Closed|]. split; [exact SubFull|]. split; [exact Source|].
 split; [intros a Own; apply Equal,Included,Own|]. split; [exact Sub|]. split; [exact Actual|]. split.
 - apply(@heap_agree pred rho rho'(h(freeze context))(bounded_agreement(bound_h State)Agree)); exact Private.
 - split; [exact Disjoint|]. split.
   + intros a Own; split; [apply SubFull,Join; right; exact Own|intro Taken; exact(Disjoint a Taken Own)].
   + split; [exact After|]. split; [exact Wout|auto].
Qed.
Definition consume_seeded_choice pred nl cert check loc context c start choice witnesses s plan log Q :=
 match nth_error(expand_seeded_read_case check context c start)choice with
 |None=>(false,log)
 |Some(rs,path)=>if Nat.eqb(length witnesses)(refined_next path-start)
   then consume_witnessed_seed pred nl cert check loc context c start path witnesses s plan log Q else(false,log)end.
Theorem consume_seeded_choice_sound pred nl rho cert check loc context c start choice witnesses s w plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 models pred nl rho context w ->bounded_state start context ->below start(read_case_vars c) ->read_case_scoped 0 c ->
 read_spine_storage(read_case_spine c) ->preserves_log Q ->
 consume_seeded_choice pred nl cert check loc context c start choice witnesses s plan log Q=(true,final) ->log_valid pred nl final ->
 exists owned logical_owned pc retained out ll lf,
 mixed_meaning pred nl rho[]w(compile_seeded_case check context c start)owned /\subperm owned(wperm w) /\
 read_case_meaning pred nl rho[]w c logical_owned /\subperm logical_owned pc /\subperm pc(wperm w) /\
 heap_meaning pred rho(h(freeze context))(wmem w)retained /\disjoint pc retained /\subperm retained(wperm(transfer w pc)) /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Context State Vars Scope Shape Keep Run Valid; unfold consume_seeded_choice in Run.
 destruct(nth_error(expand_seeded_read_case check context c start)choice)as[[rs path]|]eqn:Choice; [|discriminate].
 destruct(Nat.eqb(length witnesses)(refined_next path-start))eqn:Arity; [|discriminate].
 destruct(@consume_witnessed_seed_sound pred nl rho cert check loc context c start rs path witnesses s w plan log Q final
 Sound Policy Model Wf Context State Vars Scope Shape ltac:(eapply nth_error_In; exact Choice)Keep Run Valid)
 as[owned[logical_owned[pc[retained[out[ll[lf[Closed[SubFull[Source[Included[Sub[Delta[Private[Apart[Retained[After[Wout[Next[VL VF]]]]]]]]]]]]]]]]]]]].
 exists owned,logical_owned,pc,retained,out,ll,lf; tauto.
Qed.
