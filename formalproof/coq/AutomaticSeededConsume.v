From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions MixedMatching MixedConsumeCPS MixedClosure ElaborationClosure ReadArguments ArgumentCoverage
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningWitnesses RefiningExplicitConsume
 ResourceCaseAlgebra MixedViewCompilation ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments
 ReadResourceSeeds ReadSeedParameters SeededReadCaseExpansion SeededReadConsume SeededReadCompilation SeededWitnessConsume AutomaticSeededSource.
Import ListNotations.
Set Implicit Arguments.
(* origin starts at the original source binders; seed starts AFTER them. *)
Definition source_seed_parameters c seed origin witnesses :=map(witness_term origin witnesses)(read_seed_parameters c seed).
Definition source_seed_open c seed origin path witnesses :=
 open_seeded_path c(source_seed_parameters c seed origin witnesses)(witness_path origin witnesses path).
Definition source_seed_transfer context c seed origin path witnesses :=quote_case_nls(read_parameter_atoms c(source_seed_parameters c seed origin witnesses))
 (ResourceCase(refinement_delta(h(freeze context))(h(freeze(refined_context(witness_path origin witnesses path)))))(fun _=>True)[]).
Definition source_seed_vc pred nl loc s c seed origin path witnesses :=HVC loc(freeze s)(mixed_goal pred nl(source_seed_open c seed origin path witnesses)).
Definition source_seed_certified pred nl loc s c seed origin path witnesses :=
 with_heaps(State(freeze s)(source_seed_vc pred nl loc s c seed origin path witnesses::vcs s))
 (h(freeze(refined_context(witness_path origin witnesses path))))(hopt(freeze s)).
Definition consume_source_seed_path pred nl cert check loc context c seed origin path witnesses s plan log Q :=
 consume_mixed pred nl cert check(fun _=>true)loc(source_seed_certified pred nl loc s c seed origin path witnesses)
 (source_seed_transfer context c seed origin path witnesses)plan(source_seed_vc pred nl loc s c seed origin path witnesses::log)Q.
Lemma source_seed_transfer_meaning pred nl rho w context c seed origin path witnesses pc :
 mixed_meaning pred nl rho[]w(source_seed_transfer context c seed origin path witnesses)pc <->
 heap_meaning pred rho(refinement_delta(h(freeze context))(h(freeze(refined_context(witness_path origin witnesses path)))))(wmem w)pc /\
 Forall(fun a=>nl_holds nl rho a w)(read_parameter_atoms c(source_seed_parameters c seed origin witnesses)).
Proof. unfold source_seed_transfer; rewrite quote_case_nls_meaning; unfold case_meaning; cbn; tauto. Qed.
Theorem consume_source_seed_path_evidence pred nl rho cert check loc context c seed origin path witnesses s w plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->preserves_log Q ->
 consume_source_seed_path pred nl cert check loc context c seed origin path witnesses s plan log Q=(true,final) ->log_valid pred nl final ->
 exists owned pc out ll lf,subperm owned(wperm w) /\
 mixed_meaning pred nl rho[]w(source_seed_open c seed origin path witnesses)owned /\subperm pc(wperm w) /\
 heap_meaning pred rho(refinement_delta(h(freeze context))(h(freeze(refined_context(witness_path origin witnesses path)))))(wmem w)pc /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Keep Run Valid.
 assert(In(source_seed_vc pred nl loc s c seed origin path witnesses)final)as Member.
 { pose proof(@consume_mixed_keeps_log pred nl cert check(fun _=>true)loc
   (source_seed_certified pred nl loc s c seed origin path witnesses)(source_seed_transfer context c seed origin path witnesses)plan
   (source_seed_vc pred nl loc s c seed origin path witnesses::log)Q Keep(source_seed_vc pred nl loc s c seed origin path witnesses)(or_introl eq_refl))as InFinal.
   change(In(source_seed_vc pred nl loc s c seed origin path witnesses)(snd(consume_source_seed_path pred nl cert check loc context c seed origin path witnesses s plan log Q)))in InFinal.
   rewrite Run in InFinal; exact InFinal. }
 pose proof Valid as FullValid; apply Forall_forall with(x:=source_seed_vc pred nl loc s c seed origin path witnesses)in FullValid; [|exact Member].
 destruct(FullValid rho w Model)as[owned[SubFull Formula]].
 pose proof Formula as Full; apply open_seeded_path_meaning in Full as[Heap Tests].
 assert(models pred nl rho(source_seed_certified pred nl loc s c seed origin path witnesses)w)as Certified.
 { destruct Model as[Old Rest]; split; [exists owned; auto|exact Rest]. }
 destruct(@consume_mixed_sound pred nl rho cert check(fun _=>true)loc
 (source_seed_certified pred nl loc s c seed origin path witnesses)w(source_seed_transfer context c seed origin path witnesses)plan
 (source_seed_vc pred nl loc s c seed origin path witnesses::log)Q final Sound Policy Certified Wf Keep Run Valid)
 as[pc[out[ll[lf[Sub[Target[After[Wout[Next[VL VF]]]]]]]]]].
 apply source_seed_transfer_meaning in Target as[Delta NL].
 exists owned,pc,out,ll,lf; tauto.
Qed.
Definition consume_seeded_source pred nl cert check loc context env f origin case_choice path_choice witnesses s plan log Q :=
 match automatic_read_source_cases env f origin with
 |None=>(false,log)
 |Some(cases,seed)=>match nth_error cases case_choice with
   |None=>(false,log)
   |Some c=>match nth_error(expand_seeded_read_case check context c seed)path_choice with
     |None=>(false,log)
     |Some(rs,path)=>if Nat.eqb(length witnesses)(refined_next path-origin)
       then consume_source_seed_path pred nl cert check loc context c seed origin path witnesses s plan log Q else(false,log)
     end end end.
Theorem consume_seeded_source_sound pred nl rho cert check loc context env f origin case_choice path_choice witnesses s w plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 models pred nl rho context w ->bounded_state origin context ->below origin(terms_vars env) ->below origin(read_formula_vars f) ->
 (forall cases seed c,automatic_read_source_cases env f origin=Some(cases,seed) ->nth_error cases case_choice=Some c ->read_spine_storage(read_case_spine c)) ->
 preserves_log Q ->consume_seeded_source pred nl cert check loc context env f origin case_choice path_choice witnesses s plan log Q=(true,final) ->
 log_valid pred nl final ->exists owned logical_owned pc retained out ll lf,
 mixed_meaning pred nl rho[]w(compile_seeded_source check context env f origin)owned /\subperm owned(wperm w) /\
 read_source_meaning pred nl rho(map(denote rho)env)w f logical_owned /\subperm logical_owned pc /\subperm pc(wperm w) /\
 heap_meaning pred rho(h(freeze context))(wmem w)retained /\disjoint pc retained /\subperm retained(wperm(transfer w pc)) /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Context State Env Vars Shape Keep Run Valid; unfold consume_seeded_source in Run.
 destruct(automatic_read_source_cases env f origin)as[[cases seed]|]eqn:Generated; [|discriminate].
 destruct(nth_error cases case_choice)as[c|]eqn:Case; [|discriminate].
 destruct(nth_error(expand_seeded_read_case check context c seed)path_choice)as[[rs path]|]eqn:Path; [|discriminate].
 destruct(Nat.eqb(length witnesses)(refined_next path-origin))eqn:Arity; [|discriminate].
 specialize(Shape cases seed c eq_refl Case).
 assert(In c cases)as CaseMember by(eapply nth_error_In; exact Case).
 assert(In(rs,path)(expand_seeded_read_case check context c seed))as PathMember by(eapply nth_error_In; exact Path).
 destruct(@automatic_read_cases_bounded env f origin cases seed Env Vars Generated)as[Le[Bounds Scopes]].
 apply Forall_forall with(x:=c)in Bounds; [|exact CaseMember]. apply Forall_forall with(x:=c)in Scopes; [|exact CaseMember].
 pose proof(@below_mono origin seed _ Le State)as SeedState.
 destruct(@consume_source_seed_path_evidence pred nl rho cert check loc context c seed origin path witnesses s w plan log Q final
 Sound Policy Model Wf Keep Run Valid)as[owned[pc[out[ll[lf[SubFull[Formula[Sub[Actual[After[Wout[Next[VL VF]]]]]]]]]]]]].
 unfold source_seed_open,source_seed_parameters in Formula; apply witness_seeded_path_meaning in Formula.
 apply open_seeded_path_meaning in Formula as[Heap Tests].
 set(rho1:=env_valuation origin rho(terms_denote rho witnesses)).
 assert(agrees_below origin rho rho1)as Agree by apply env_valuation_agrees.
 assert(models pred nl rho1 context w)as Context1 by(apply(@snapshot_agree pred nl rho rho1(freeze context)w(bounded_agreement State Agree)); exact Context).
 assert(models pred nl rho1(refined_context path)w)as PathModel by
 (eapply heap_update_only_model; [eapply seeded_path_shell; exact PathMember|exact Context1|exact Heap|exact SubFull]).
 destruct(@seeded_read_case_partition pred nl rho1 rho1 check context w c seed rs path owned Sound SeedState Bounds Scopes
 ltac:(intros x H; reflexivity)PathMember PathModel Tests Heap SubFull)
 as[logical_owned[pd[retained[Source[Included[Delta[Private[Apart[Join[SubSource Retained]]]]]]]]]].
 assert(mixed_meaning pred nl rho[]w(compile_seeded_source check context env f origin)owned)as Closed.
 { apply(@compiled_seeded_source_cases pred nl rho w check context env f origin cases seed owned Env Vars Generated).
   exists rho1; split; [exact Agree|]. exists c; split; [exact CaseMember|].
   apply close_seeded_paths_member; exists rs,path; split; [exact PathMember|].
   apply(@closed_seeded_path_meaning pred nl rho1 w check context c seed rs path owned SeedState Bounds PathMember).
   exists rho1; split; [intros x H; reflexivity|auto]. }
 assert(read_source_meaning pred nl rho(map(denote rho)env)w f logical_owned)as Original.
 { apply(@automatic_read_cases_meaning pred nl rho env f origin cases seed w logical_owned Env Vars Generated).
   exists rho1; split; [exact Agree|exists c; auto]. }
 rewrite witness_seeded_delta in Actual; apply witness_heap_meaning in Actual.
 pose proof(@storage_heap_footprint_unique pred rho1 _ (wmem w)pc pd
 (@seeded_path_transfer_shape check context c seed rs path Shape PathMember)Actual Delta)as Equal.
 assert(disjoint pc retained)as Disjoint by(intros a A B; apply(Apart a); [apply Equal,A|exact B]).
 exists owned,logical_owned,pc,retained,out,ll,lf; split; [exact Closed|]. split; [exact SubFull|]. split; [exact Original|].
 split; [intros a Own; apply Equal,Included,Own|]. split; [exact Sub|]. split.
 - apply(@heap_agree pred rho rho1(h(freeze context))(bounded_agreement(bound_h State)Agree)); exact Private.
 - split; [exact Disjoint|]. split.
   + intros a Own; split; [apply SubFull,Join; right; exact Own|intro Taken; exact(Disjoint a Taken Own)].
   + split; [exact After|]. split; [exact Wout|tauto].
Qed.
