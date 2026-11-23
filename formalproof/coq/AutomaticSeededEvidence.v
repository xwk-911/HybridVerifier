From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS
 PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions MixedMatching MixedConsumeCPS ElaborationClosure RefiningArguments RefiningContextNL RefiningWitnesses
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadSeedParameters SeededReadCaseExpansion SeededReadCompilation
 SeededWitnessConsume AutomaticSeededSource AutomaticSeededConsume.
Import ListNotations.
Set Implicit Arguments.
Lemma consume_source_seed_path_keeps pred nl cert check loc context c seed origin path witnesses s plan log Q :
 preserves_log Q ->forall vc,In vc log ->In vc(snd(consume_source_seed_path pred nl cert check loc context c seed origin path witnesses s plan log Q)).
Proof. intros Keep vc Member; apply consume_mixed_keeps_log; [exact Keep|right; exact Member]. Qed.
Lemma consume_seeded_source_keeps pred nl cert check loc context env f origin case_choice path_choice witnesses s plan log Q :
 preserves_log Q ->forall vc,In vc log ->In vc(snd(consume_seeded_source pred nl cert check loc context env f origin case_choice path_choice witnesses s plan log Q)).
Proof.
 intros Keep vc Member; unfold consume_seeded_source.
 destruct(automatic_read_source_cases env f origin)as[[cases seed]|]; [|exact Member].
 destruct(nth_error cases case_choice)as[c|]; [|exact Member].
 destruct(nth_error(expand_seeded_read_case check context c seed)path_choice)as[[rs path]|]; [|exact Member].
 destruct(Nat.eqb(length witnesses)(refined_next path-origin)); [apply consume_source_seed_path_keeps; assumption|exact Member].
Qed.
(* General source reflection does not require footprint precision. It does not
   identify the source footprint with the actual transferred footprint. *)
Theorem consume_seeded_source_reflects pred nl rho cert check loc context env f origin case_choice path_choice witnesses s w plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 models pred nl rho context w ->bounded_state origin context ->below origin(terms_vars env) ->below origin(read_formula_vars f) ->
 preserves_log Q ->consume_seeded_source pred nl cert check loc context env f origin case_choice path_choice witnesses s plan log Q=(true,final) ->
 log_valid pred nl final ->exists owned logical_owned pc out ll lf,
 mixed_meaning pred nl rho[]w(compile_seeded_source check context env f origin)owned /\subperm owned(wperm w) /\
 read_source_meaning pred nl rho(map(denote rho)env)w f logical_owned /\subperm logical_owned(wperm w) /\subperm pc(wperm w) /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Context State Env Vars Keep Run Valid; unfold consume_seeded_source in Run.
 destruct(automatic_read_source_cases env f origin)as[[cases seed]|]eqn:Generated; [|discriminate].
 destruct(nth_error cases case_choice)as[c|]eqn:Case; [|discriminate].
 destruct(nth_error(expand_seeded_read_case check context c seed)path_choice)as[[rs path]|]eqn:Path; [|discriminate].
 destruct(Nat.eqb(length witnesses)(refined_next path-origin))eqn:Arity; [|discriminate].
 assert(In c cases)as CaseMember by(eapply nth_error_In; exact Case).
 assert(In(rs,path)(expand_seeded_read_case check context c seed))as PathMember by(eapply nth_error_In; exact Path).
 destruct(@automatic_read_cases_bounded env f origin cases seed Env Vars Generated)as[Le[Bounds Scopes]].
 apply Forall_forall with(x:=c)in Bounds; [|exact CaseMember].
 destruct(@consume_source_seed_path_evidence pred nl rho cert check loc context c seed origin path witnesses s w plan log Q final
 Sound Policy Model Wf Keep Run Valid)as[owned[pc[out[ll[lf[SubFull[Formula[Sub[Actual[After[Wout[Next[VL VF]]]]]]]]]]]]].
 unfold source_seed_open,source_seed_parameters in Formula; apply witness_seeded_path_meaning in Formula.
 apply open_seeded_path_meaning in Formula as[Heap Tests].
 set(rho1:=env_valuation origin rho(terms_denote rho witnesses)).
 assert(mixed_meaning pred nl rho[]w(compile_seeded_source check context env f origin)owned)as Closed.
 { apply(@compiled_seeded_source_cases pred nl rho w check context env f origin cases seed owned Env Vars Generated).
   exists rho1; split; [apply env_valuation_agrees|]. exists c; split; [exact CaseMember|].
   apply close_seeded_paths_member; exists rs,path; split; [exact PathMember|].
   apply(@closed_seeded_path_meaning pred nl rho1 w check context c seed rs path owned(@below_mono origin seed _ Le State)Bounds PathMember).
   exists rho1; split; [intros x H; reflexivity|auto]. }
 destruct(@compiled_seeded_source_reflection pred nl rho check context w env f origin owned Sound Context State Env Vars Closed SubFull)
 as (logical_owned & transferred & retained & Source & Included & Private & Apart & Join & SubSource & Retained).
 exists owned,logical_owned,pc,out,ll,lf; tauto.
Qed.
