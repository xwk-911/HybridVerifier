From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume ResourceProduction
 QuantifiedAssertions QuantifiedSupport ProductionBinders ElaborationClosure SourceArgumentCompilation SharedResourceCompilation
 MixedAssertions MixedClosure ReadArguments ArgumentCoverage GroupedReadArguments
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningWitnesses
 ResourceCaseAlgebra MixedViewCompilation ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments
 ReadResourceSeeds ReadSeedParameters SeededReadCaseExpansion SeededReadConsume.
Import ListNotations.
Set Implicit Arguments.
Fixpoint read_pure_conditions cs values :=match cs with
 |[]=>values=[]
 |c::rest=>(match c with ReadNLCondition _ _=>True|ReadGuardCondition _ positive=>
   match firstn(length(read_condition_arguments c))values with [v]=>if positive then v<>0 else v=0|_=>False end end) /\
   read_pure_conditions rest(skipn(length(read_condition_arguments c))values)end.
Definition read_pure_constraints c values :=
 read_spine_tests(read_case_spine c)(firstn(length(read_spine_arguments(read_case_spine c)))values) /\
 read_pure_conditions(read_case_conditions c)(skipn(length(read_spine_arguments(read_case_spine c)))values).
Definition read_parameter_atoms c params :=read_condition_atoms(read_case_conditions c)
 (skipn(length(read_spine_arguments(read_case_spine c)))params).
Lemma read_condition_atoms_complete cs :forall nl rho w args,
 read_conditions_values nl w cs(terms_denote rho args) <->
 read_pure_conditions cs(terms_denote rho args) /\Forall(fun a=>nl_holds nl rho a w)(read_condition_atoms cs args).
Proof.
 induction cs as[|c cs IH]; intros nl rho w args; cbn[read_conditions_values read_pure_conditions read_condition_atoms].
 - split; [intro H; split; [exact H|constructor]|tauto].
 - unfold terms_denote; rewrite firstn_map,skipn_map; fold (terms_denote rho (skipn (length (read_condition_arguments c)) args)); rewrite IH.
   destruct c as[id es|g positive]; cbn[read_condition_values read_condition_arguments];
   [rewrite Forall_cons_iff|]; tauto.
Qed.
Lemma read_parameter_constraints nl rho w c params :
 read_case_constraints nl w c(terms_denote rho params) <->
 read_pure_constraints c(terms_denote rho params) /\Forall(fun a=>nl_holds nl rho a w)(read_parameter_atoms c params).
Proof.
 unfold read_case_constraints,read_pure_constraints,read_parameter_atoms.
 unfold terms_denote; rewrite skipn_map.
 fold (terms_denote rho (skipn (length (read_spine_arguments (read_case_spine c))) params)).
 rewrite read_condition_atoms_complete; tauto.
Qed.
Definition seeded_value_relation c nparams nargs values :=
 read_pure_constraints c(firstn nparams values) /\
 firstn nargs(skipn nparams values)=firstn nparams values /\
 Forall(fun v=>v<>0)(skipn nargs(skipn nparams values)).
Definition open_seeded_path c params path :=quote_case_nls(read_parameter_atoms c params)
 (ResourceCase(h(freeze(refined_context path)))
 (seeded_value_relation c(length params)(length(refined_arguments path)))
 (params++refined_arguments path++refined_tests path)).
Lemma seeded_firstn_app {A:Type}(xs ys:list A) :firstn(length xs)(xs++ys)=xs.
Proof. rewrite firstn_app,firstn_all,Nat.sub_diag; cbn; apply app_nil_r. Qed.
Lemma seeded_skipn_app {A:Type}(xs ys:list A) :skipn(length xs)(xs++ys)=ys.
Proof. rewrite skipn_app,skipn_all,Nat.sub_diag; reflexivity. Qed.
Lemma seeded_value_relation_meaning rho c params path :
 seeded_value_relation c(length params)(length(refined_arguments path))
 (terms_denote rho(params++refined_arguments path++refined_tests path)) <->
 read_pure_constraints c(terms_denote rho params) /\
 terms_denote rho(refined_arguments path)=terms_denote rho params /\refined_arguments_hold rho path.
Proof.
 unfold seeded_value_relation,terms_denote; rewrite !map_app.
 replace(length params)with(length(map(denote rho)params))by apply length_map.
 rewrite seeded_firstn_app,seeded_skipn_app.
 replace(length(refined_arguments path))with(length(map(denote rho)(refined_arguments path)))by apply length_map.
 rewrite seeded_firstn_app,seeded_skipn_app,Forall_map; reflexivity.
Qed.
Lemma open_seeded_path_meaning pred nl rho w c params path owned :
 mixed_meaning pred nl rho[]w(open_seeded_path c params path)owned <->
 heap_meaning pred rho(h(freeze(refined_context path)))(wmem w)owned /\
 read_case_constraints nl w c(terms_denote rho params) /\
 terms_denote rho(refined_arguments path)=terms_denote rho params /\refined_arguments_hold rho path.
Proof.
 unfold open_seeded_path; rewrite quote_case_nls_meaning; unfold case_meaning; cbn[case_relation case_terms case_resources].
 rewrite seeded_value_relation_meaning,read_parameter_constraints; tauto.
Qed.
Lemma read_condition_atoms_bounded cs :forall n args,below n(terms_vars args) ->
 below n(flat_map(fun a=>terms_vars(nl_args a))(read_condition_atoms cs args)).
Proof.
 induction cs as[|c cs IH]; intros n args Bound; [intros x F; contradiction|].
 destruct c as[id es|g positive]; cbn[read_condition_atoms flat_map nl_args].
 - apply below_app; split; [apply terms_prefix_bounded,Bound|apply IH,terms_suffix_bounded,Bound].
 - apply IH,terms_suffix_bounded,Bound.
Qed.
Lemma open_seeded_path_bounded n c params path :
 below n(terms_vars params) ->bounded_state n(refined_context path) ->
 below n(terms_vars(refined_arguments path)) ->below n(terms_vars(refined_tests path)) ->
 below n(hformula_vars(open_seeded_path c params path)).
Proof.
 intros Params State Args Tests; apply quote_case_nls_bounded.
 - unfold case_vars; cbn[case_resources case_terms]; apply below_app; split; [apply bound_h,State|].
   unfold terms_vars; rewrite !flat_map_app; apply below_app; split; [exact Params|apply below_app; auto].
 - apply read_condition_atoms_bounded,terms_suffix_bounded,Params.
Qed.
Lemma seeded_read_case_bounds check context c start rs path :bounded_state start context ->below start(read_case_vars c) ->
 In(rs,path)(expand_seeded_read_case check context c start) ->
 read_seed_next c start<=refined_next path /\bounded_state(refined_next path)(refined_context path) /\
 below(refined_next path)(terms_vars(refined_arguments path)) /\below(refined_next path)(terms_vars(refined_tests path)).
Proof.
 intros State Vars; unfold expand_seeded_read_case; destruct(prepare_read_seed c start)as[resources|]eqn:Seed; [|contradiction].
 intro Member; apply in_map_iff in Member as[p[Eq Member]]; inversion Eq; subst.
 eapply refining_arguments_bounded; [apply add_resources_bounded| | |exact Member].
 - apply(@below_mono start(read_seed_next c start)); [unfold read_seed_next; lia|exact State].
 - apply prepared_read_seed_bounded,Seed.
 - intros x F; contradiction.
 - rewrite read_case_arguments_vars; apply(@below_mono start(read_seed_next c start)); [unfold read_seed_next; lia|exact Vars].
Qed.
Definition close_seeded_path c start path :=close_mixed start(refined_next path-start)(open_seeded_path c(read_seed_parameters c start)path).
Lemma closed_seeded_path_meaning pred nl rho w check context c start rs path owned :
 bounded_state start context ->below start(read_case_vars c) ->In(rs,path)(expand_seeded_read_case check context c start) ->
 (mixed_meaning pred nl rho[]w(close_seeded_path c start path)owned <->
 exists rho',agrees_below start rho rho' /\heap_meaning pred rho'(h(freeze(refined_context path)))(wmem w)owned /\seeded_case_checks nl rho' w c start path).
Proof.
 intros State Vars Member; destruct(@seeded_read_case_bounds check context c start rs path State Vars Member)as[Le[St[A T]]].
 assert(start<=refined_next path)as Low by(unfold read_seed_next in Le; lia).
 unfold close_seeded_path; rewrite close_mixed_meaning.
 - unfold expanded_mixed_meaning; setoid_rewrite open_seeded_path_meaning; reflexivity.
 - replace(start+(refined_next path-start))with(refined_next path)by lia; apply open_seeded_path_bounded; try assumption.
   apply(@below_mono(read_seed_next c start)(refined_next path)); [exact Le|apply fresh_read_parameters_bounded].
Qed.
Fixpoint close_seeded_paths c start (paths:list(list resource*refining_argument_path)) :=match paths with
 |[]=>HPhi(QAtom(QRelation(fun _=>False)[]))
 |(_,path)::rest=>HOr(close_seeded_path c start path)(close_seeded_paths c start rest)end.
Definition compile_seeded_case check context c start :=close_seeded_paths c start(expand_seeded_read_case check context c start).
Lemma close_seeded_paths_member pred nl rho w c start paths owned :
 mixed_meaning pred nl rho[]w(close_seeded_paths c start paths)owned <->
 exists rs path,In(rs,path)paths /\mixed_meaning pred nl rho[]w(close_seeded_path c start path)owned.
Proof.
 induction paths as[|[rs path]rest IH]; cbn[close_seeded_paths mixed_meaning].
 - cbn; unfold pure; firstorder.
 - rewrite IH; split.
   + intros[H|[r[p[M H]]]]; [exists rs,path|exists r,p]; cbn; auto.
   + intros[r[p[[Eq|M]H]]]; [inversion Eq; subst; left; exact H|right; exists r,p; auto].
Qed.
Lemma compile_seeded_case_bounded check context c start :below start(hformula_vars(compile_seeded_case check context c start)).
Proof.
 unfold compile_seeded_case; induction(expand_seeded_read_case check context c start)as[|[rs path]rest IH]; cbn.
 - intros x F; contradiction.
 - apply below_app; split; [apply close_mixed_bounded|exact IH].
Qed.
Theorem source_seeded_case_compiles pred nl rho check context w c start logical_owned private_owned :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->below start(read_case_vars c) ->read_case_scoped 0 c ->
 Forall storage_resource(h(freeze context)) ->read_spine_storage(read_case_spine c) ->
 argument_locals_covered(gamma(freeze context))[](read_case_arguments c) ->
 read_case_meaning pred nl rho[]w c logical_owned ->heap_meaning pred rho(h(freeze context))(wmem w)private_owned ->
 subperm private_owned(wperm w) ->subperm logical_owned(wperm w) ->disjoint logical_owned private_owned ->
 exists owned,mixed_meaning pred nl rho[]w(compile_seeded_case check context c start)owned /\subperm owned(wperm w).
Proof.
 intros Sound Model State Vars Scope PrivateShape Shape Locals Source Private SubPrivate SubSource Apart.
 destruct(@seeded_read_case_coverage pred nl rho check context w c start logical_owned private_owned
 Sound Model State Vars Scope PrivateShape Shape Locals Source Private SubPrivate SubSource Apart)
 as[rho'[rs[path[Agree[Member[Out[Tests Heap]]]]]]].
 destruct(proj1 Out)as[owned[Sub Full]]; exists owned; split; [|exact Sub].
 apply close_seeded_paths_member; exists rs,path; split; [exact Member|].
 apply(@closed_seeded_path_meaning pred nl rho w check context c start rs path owned State Vars Member).
 exists rho'; auto.
Qed.
Theorem compiled_seeded_case_source pred nl rho check context w c start owned :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->below start(read_case_vars c) ->read_case_scoped 0 c ->
 mixed_meaning pred nl rho[]w(compile_seeded_case check context c start)owned ->subperm owned(wperm w) ->
 exists logical_owned transferred retained,
 read_case_meaning pred nl rho[]w c logical_owned /\subperm logical_owned transferred /\
 heap_meaning pred rho(h(freeze context))(wmem w)retained /\disjoint transferred retained /\joins transferred retained owned /\
 subperm logical_owned(wperm w) /\subperm retained(wperm(transfer w transferred)).
Proof.
 intros Sound Context State Vars Scope Formula Sub; apply close_seeded_paths_member in Formula as[rs[path[Member Formula]]].
 apply(@closed_seeded_path_meaning pred nl rho w check context c start rs path owned State Vars Member)in Formula.
 destruct Formula as[rho'[Agree[Heap Tests]]].
 assert(models pred nl rho' context w)as Old by(apply(@snapshot_agree pred nl rho rho'(freeze context)w(bounded_agreement State Agree)); exact Context).
 assert(models pred nl rho'(refined_context path)w)as Out by(eapply heap_update_only_model; [eapply seeded_path_shell; exact Member|exact Old|exact Heap|exact Sub]).
 destruct(@seeded_read_case_partition pred nl rho rho' check context w c start rs path owned Sound State Vars Scope Agree Member Out Tests Heap Sub)
 as[logical_owned[transferred[retained[Source[Included[Delta[Private[Apart[Join[SubSource Keep]]]]]]]]]].
 exists logical_owned,transferred,retained; split; [exact Source|]. split; [exact Included|]. split.
 - apply(@heap_agree pred rho rho'(h(freeze context))(bounded_agreement(bound_h State)Agree)); exact Private.
 - auto.
Qed.
