From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions MixedProduction MemoryFrame PredicateFormulaLocality
 ReadSourceAssertions AutomaticSeededSource ReadPredicateDeclarations RecursiveReadPredicates RecursiveReadPredicateCPS
 NLFootprintSupport SupportedRecursiveConsume SupportedPredicateDeclarations ReadDeclarationSyntax.
Import ListNotations.
Set Implicit Arguments.
Theorem mixed_supported_transport pred nl demand rho env w w' f p :
 predicates_local pred ->nl_demand_sound nl demand ->subperm p(wperm w) ->subperm p(wperm w') ->
 memory_agrees p(wmem w)(wmem w') ->mixed_supported pred nl demand rho env w f p ->
 mixed_supported pred nl demand rho env w' f p.
Proof.
 intros Local Demand Old New Mem Body; eapply mixed_nl_world_map; [exact Local|exact Mem| | |exact Body].
 - intros a Own; exact Own.
 - intros id args[Condition Support]; split; [|exact Support].
   apply(Demand id args w w').
   + rewrite Forall_forall in *; intros a Member; apply Old,Support,Member.
   + rewrite Forall_forall in *; intros a Member; apply New,Support,Member.
   + intros a Member; apply Mem; rewrite Forall_forall in Support; apply Support,Member.
   + exact Condition.
Qed.
Lemma recursive_block_arity check table nl id args m p :recursive_read_predicates check table nl id args m p ->
 length args=read_predicate_arity(table id).
Proof.
 intro Block; apply recursive_read_predicate_unfold in Block.
 unfold recursive_predicate_step,owned_formula,recursive_body_formula in Block.
 destruct(Nat.eqb(length args)(read_predicate_arity(table id)))eqn:E; [apply Nat.eqb_eq,E|destruct Block as[F Empty]; contradiction].
Qed.
Theorem certified_recursive_body_ambient check table nl demand id args rho w p :
 nl_footprint_local nl ->nl_demand_sound nl demand ->declaration_supported check table nl demand id ->
 subperm p(wperm w) ->recursive_read_predicates check table nl id args(wmem w)p ->
 length args=read_predicate_arity(table id) /\
 mixed_meaning(recursive_read_predicates check table nl)nl rho[]w(recursive_body_formula check table id args)p.
Proof.
 intros Local Demand Certified Sub Block.
 pose proof(recursive_block_arity Block)as Arity; split; [exact Arity|].
 apply recursive_read_predicate_unfold in Block.
 pose proof(Certified predicate_zero_valuation(World(wmem w)p(fun _=>None))args Arity p ltac:(intros a H; exact H)Block)as Supported.
 pose proof(@mixed_supported_transport(recursive_read_predicates check table nl)nl demand predicate_zero_valuation[]
 (World(wmem w)p(fun _=>None))w(recursive_body_formula check table id args)p
 (@recursive_read_predicates_local check table nl Local)Demand ltac:(intros a H; exact H)Sub ltac:(intros a H; reflexivity)Supported)as Ambient.
 apply(@recursive_body_valuation check table id args _ nl predicate_zero_valuation rho w p).
 eapply mixed_supported_forget; [apply recursive_read_predicates_local,Local|exact Ambient].
Qed.
Theorem certified_recursive_source check table nl demand id args rho w p :
 symcheck_sound check ->below 0(read_formula_vars(read_predicate_body(table id))) ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->declaration_supported check table nl demand id ->
 subperm p(wperm w) ->recursive_read_predicates check table nl id args(wmem w)p ->
 length args=read_predicate_arity(table id) /\exists logical_owned,subperm logical_owned p /\
 read_source_meaning(recursive_read_predicates check table nl)nl rho args w(read_predicate_body(table id))logical_owned.
Proof.
 intros Sound Vars Local Demand Certified Sub Block.
 destruct(@certified_recursive_body_ambient check table nl demand id args rho w p Local Demand Certified Sub Block)as[Arity Body].
 split; [exact Arity|]. unfold recursive_body_formula in Body.
 assert(Nat.eqb(length args)(read_predicate_arity(table id))=true)as E by(apply Nat.eqb_eq,Arity).
 rewrite E in Body.
 destruct(@compiled_seeded_source_reflection(recursive_read_predicates check table nl)nl rho check owned_predicate_context w
 (map Lit args)(read_predicate_body(table id))0 p Sound(owned_predicate_context_model _ _ _ _)
 ltac:(intros x F; contradiction)(literal_arguments_bounded args)Vars Body Sub)
 as(logical_owned & transferred & retained & Source & Included & Private & Apart & Join & SubSource & Keep).
 exists logical_owned; split; [intros a Own; apply Join; left; apply Included,Own|].
 rewrite literal_arguments_values in Source; exact Source.
Qed.
Theorem verified_scoped_recursive_source check table nl demand id args rho w p checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 verify_scoped_declaration check table nl demand id checker=true ->
 subperm p(wperm w) ->recursive_read_predicates check table nl id args(wmem w)p ->
 length args=read_predicate_arity(table id) /\exists logical_owned,subperm logical_owned p /\
 read_source_meaning(recursive_read_predicates check table nl)nl rho args w(read_predicate_body(table id))logical_owned.
Proof.
 intros Checker Sound Local Demand Accepted Sub Block.
 destruct(@verify_scoped_declaration_sound check table nl demand id checker Checker Accepted)as[Scope[Vars[Id Certified]]].
 eapply certified_recursive_source; eassumption.
Qed.
Theorem produce_certified_recursive_sound check table nl demand rho s w id args start po pc log Q final :
 symcheck_sound check ->nl_footprint_local nl ->nl_demand_sound nl demand ->declaration_supported check table nl demand id ->
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
 recursive_read_predicates check table nl id args(wmem w)pc ->subperm pc(wperm w) ->disjoint pc po ->
 (forall next,preserves_log(Q next)) ->produce_recursive_body check table nl s id args start log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho' next out pout ll lf,agrees_below start rho rho' /\start<=next /\bounded_state next out /\
 models(recursive_read_predicates check table nl)nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning(recursive_read_predicates check table nl)rho'(h(freeze out))(wmem w)pout /\joins po pc pout /\
 Q next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Sound Local Demand Certified Model Wf Bound Heap Subo Block Subc Apart Keep Run Valid.
 destruct(@certified_recursive_body_ambient check table nl demand id args rho w pc Local Demand Certified Subc Block)as[Arity Body].
 eapply produce_mixed_sound; try eassumption.
 apply(@below_mono 0 start); [lia|apply recursive_body_bounded].
Qed.
