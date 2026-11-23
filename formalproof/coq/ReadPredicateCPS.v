From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions MixedMatching RefiningLoad
 ReadSourceAssertions ReadSourceCases AutomaticSeededSource AutomaticSeededProduction AutomaticSeededConsume AutomaticSeededEvidence ReadPredicateDeclarations.
Import ListNotations.
Set Implicit Arguments.
Definition produce_read_predicate check context d args start log Q :=
 if Nat.eqb(length args)(read_predicate_arity d)then produce_seeded_source check context args(read_predicate_body d)start log Q else(false,log).
Definition consume_read_predicate pred nl cert check loc context d args start case_choice path_choice witnesses s plan log Q :=
 if Nat.eqb(length args)(read_predicate_arity d)then consume_seeded_source pred nl cert check loc context args(read_predicate_body d)start
 case_choice path_choice witnesses s plan log Q else(false,log).
Theorem produce_read_predicate_sound pred nl rho check context w d args start pc po log Q final :
 read_predicate_agreement pred nl d ->read_predicate_scoped d ->symcheck_sound check ->
 models pred nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars args) ->below start(read_formula_vars(read_predicate_body d)) ->
 Forall storage_resource(h(freeze context)) ->seeded_source_coverage context args(read_predicate_body d)start ->
 pred(read_predicate_id d)(terms_denote rho args)(wmem w)pc ->subperm pc(wperm w) ->
 heap_meaning pred rho(h(freeze context))(wmem w)po ->subperm po(wperm w) ->disjoint pc po ->
 (forall next,preserves_log(Q next)) ->produce_read_predicate check context d args start log Q=(true,final) ->log_valid pred nl final ->
 exists rho' next out pout owned ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning pred rho'(h(freeze out))(wmem w)pout /\joins(fun _=>False)owned pout /\
 Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Agreement Scope Sound Model Wf Bound Args Vars Shape Coverage Block Subc Heap Subo Apart Keep Run Valid.
 unfold produce_read_predicate in Run; destruct(Nat.eqb(length args)(read_predicate_arity d))eqn:Arity; [apply Nat.eqb_eq in Arity|discriminate].
 eapply(@produce_seeded_source_sound pred nl rho check context w args(read_predicate_body d)start pc po log Q final); try eassumption.
 - rewrite Arity; exact Scope.
 - apply(Agreement rho(terms_denote rho args)w pc); [unfold terms_denote; rewrite length_map; exact Arity|exact Subc|exact Block].
Qed.
Theorem consume_read_predicate_sound pred nl rho cert check loc context w d args start case_choice path_choice witnesses s plan log Q final :
 read_predicate_agreement pred nl d ->symcheck_sound check ->policy_sound pred cert ->
 models pred nl rho s w ->heap_wf(freeze s) ->models pred nl rho context w ->bounded_state start context ->
 below start(terms_vars args) ->below start(read_formula_vars(read_predicate_body d)) ->preserves_log Q ->
 consume_read_predicate pred nl cert check loc context d args start case_choice path_choice witnesses s plan log Q=(true,final) ->log_valid pred nl final ->
 exists owned block_owned pc out ll lf,
 mixed_meaning pred nl rho[]w(compile_read_predicate check context d args start)owned /\subperm owned(wperm w) /\
 pred(read_predicate_id d)(terms_denote rho args)(wmem w)block_owned /\subperm block_owned(wperm w) /\subperm pc(wperm w) /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Agreement Sound Policy Model Wf Context Bound Args Vars Keep Run Valid.
 unfold consume_read_predicate in Run; destruct(Nat.eqb(length args)(read_predicate_arity d))eqn:Arity; [apply Nat.eqb_eq in Arity|discriminate].
 destruct(@consume_seeded_source_reflects pred nl rho cert check loc context args(read_predicate_body d)start case_choice path_choice witnesses s w plan log Q final
 Sound Policy Model Wf Context Bound Args Vars Keep Run Valid)
 as(owned & block_owned & pc & out & ll & lf & Closed & SubFull & Source & SubBlock & Sub & Rest).
 exists owned,block_owned,pc,out,ll,lf; split; [exact Closed|]. split; [exact SubFull|]. split; [|tauto].
 apply(Agreement rho(terms_denote rho args)w block_owned); [unfold terms_denote; rewrite length_map; exact Arity|exact SubBlock|exact Source].
Qed.
