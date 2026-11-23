From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes QuantifiedAssertions QuantifiedSupport ProductionBinders
 BoundReadExpressions ReadArguments ArgumentCoverage RefiningLoad MixedAssertions ReadSourceAssertions
 AutomaticSeededSource ExpressionReadFootprint SourceValueReadTrace SourceFootprintReflection ExactSourceFootprint.
Import ListNotations.
Set Implicit Arguments.
Theorem source_compilation_exact_characterization pred nl rho check context w env f start owned :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->read_formula_scoped(length env)f ->
 Forall storage_resource(h(freeze context)) ->seeded_source_coverage context env f start ->
 ((mixed_meaning pred nl rho[]w(compile_seeded_source check context env f start)owned /\subperm owned(wperm w)) <->
 exists logical private reads,source_value_trace pred nl rho(map(denote rho)env)w f logical reads /\
 heap_meaning pred rho(h(freeze context))(wmem w)private /\disjoint logical private /\
 subperm logical(wperm w) /\subperm private(wperm w) /\
 (forall x,owned x <->logical x \/private x \/In x reads)).
Proof.
 intros Sound Model State Env Vars Scope Shape Coverage; split.
 - intros[Formula Sub].
   destruct(@compiled_seeded_source_exact_footprint pred nl rho check context w env f start owned Sound Model State Env Vars Formula Sub)
   as[logical[private[reads[Source[Private[Apart Equal]]]]]].
   exists logical,private,reads; split; [exact Source|]. split; [exact Private|]. split; [exact Apart|].
   split; [intros x Own; apply Sub,Equal; auto|]. split; [intros x Own; apply Sub,Equal; auto|exact Equal].
 - intros[logical[private[reads[Source[Private[Apart[SubLogical[SubPrivate Equal]]]]]]]].
   destruct(@source_seeded_exact_footprint pred nl rho check context w env f start logical private reads
     Sound Model State Env Vars Scope Shape Coverage Source Private SubPrivate SubLogical Apart)as[Formula Sub].
   assert(forall x,trace_footprint(fun x=>logical x \/private x)reads x <->owned x)as Eq.
   { intro x; rewrite(Equal x); unfold trace_footprint; tauto. }
   split.
   + eapply compiled_seeded_source_permission_equivalent; [exact State|exact Env|exact Vars|exact Eq|exact Formula].
   + intros x Own; apply Sub,Eq,Own.
Qed.
Theorem source_compilation_checker_origin_independent pred nl rho check1 check2 context w env f start1 start2 owned :
 symcheck_sound check1 ->symcheck_sound check2 ->models pred nl rho context w ->
 bounded_state start1 context ->bounded_state start2 context ->
 below start1(terms_vars env) ->below start2(terms_vars env) ->
 below start1(read_formula_vars f) ->below start2(read_formula_vars f) ->read_formula_scoped(length env)f ->
 Forall storage_resource(h(freeze context)) ->seeded_source_coverage context env f start1 ->seeded_source_coverage context env f start2 ->
 ((mixed_meaning pred nl rho[]w(compile_seeded_source check1 context env f start1)owned /\subperm owned(wperm w)) <->
 (mixed_meaning pred nl rho[]w(compile_seeded_source check2 context env f start2)owned /\subperm owned(wperm w))).
Proof.
 intros Sound1 Sound2 Model State1 State2 Env1 Env2 Vars1 Vars2 Scope Shape Coverage1 Coverage2.
 rewrite(@source_compilation_exact_characterization pred nl rho check1 context w env f start1 owned Sound1 Model State1 Env1 Vars1 Scope Shape Coverage1).
 rewrite(@source_compilation_exact_characterization pred nl rho check2 context w env f start2 owned Sound2 Model State2 Env2 Vars2 Scope Shape Coverage2).
 reflexivity.
Qed.
