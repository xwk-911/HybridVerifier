From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions MixedProduction MixedMatching MixedConsumeCPS
 MemoryFrame PredicateFormulaLocality AutomaticSeededSource RecursiveReadPredicates.
Import ListNotations.
Set Implicit Arguments.
Lemma recursive_body_bounded check table id args :below 0(hformula_vars(recursive_body_formula check table id args)).
Proof. unfold recursive_body_formula; destruct(Nat.eqb _ _); [apply compile_seeded_source_bounded|intros x F; contradiction]. Qed.
Lemma recursive_body_valuation check table id args pred nl rho rho' w p :
 mixed_meaning pred nl rho[]w(recursive_body_formula check table id args)p <->
 mixed_meaning pred nl rho'[]w(recursive_body_formula check table id args)p.
Proof. apply mixed_meaning_agree; intros x Member; pose proof(recursive_body_bounded check table id args x Member); lia. Qed.
Theorem recursive_body_in_world check table nl id args rho w p :nl_footprint_local nl ->
 nl_world_preserved nl(World(wmem w)p(fun _=>None))w ->
 recursive_read_predicates check table nl id args(wmem w)p ->
 mixed_meaning(recursive_read_predicates check table nl)nl rho[]w(recursive_body_formula check table id args)p.
Proof.
 intros Local NL Block; apply recursive_read_predicate_unfold in Block.
 apply(@recursive_body_valuation check table id args _ nl predicate_zero_valuation rho w p).
 eapply mixed_meaning_memory_frame; [apply recursive_read_predicates_local,Local| | |exact NL|exact Block].
 - intros a Own; reflexivity.
 - intros a Own; exact Own.
Qed.
Theorem recursive_body_from_world check table nl id args rho w p :nl_footprint_local nl ->
 nl_world_preserved nl w(World(wmem w)p(fun _=>None)) ->
 mixed_meaning(recursive_read_predicates check table nl)nl rho[]w(recursive_body_formula check table id args)p ->
 recursive_read_predicates check table nl id args(wmem w)p.
Proof.
 intros Local NL Body; apply recursive_read_predicate_unfold.
 unfold recursive_predicate_step,owned_formula.
 apply(@recursive_body_valuation check table id args _ nl rho predicate_zero_valuation(World(wmem w)p(fun _=>None))p).
 eapply mixed_meaning_memory_frame; [apply recursive_read_predicates_local,Local| | |exact NL|exact Body].
 - intros a Own; reflexivity.
 - intros a Own; exact Own.
Qed.
Definition produce_recursive_body check table (nl:nl_interpretation) s id args start log Q :=
 produce_mixed check s(recursive_body_formula check table id args)start log Q.
Theorem produce_recursive_body_sound check table nl rho s w id args start po pc log Q final :
 symcheck_sound check ->nl_footprint_local nl ->
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
 recursive_read_predicates check table nl id args(wmem w)pc ->subperm pc(wperm w) ->disjoint pc po ->
 nl_world_preserved nl(World(wmem w)pc(fun _=>None))w ->
 (forall next,preserves_log(Q next)) ->produce_recursive_body check table nl s id args start log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho' next out pout ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\
 models(recursive_read_predicates check table nl)nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning(recursive_read_predicates check table nl)rho'(h(freeze out))(wmem w)pout /\joins po pc pout /\
 Q next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Sound Local Model Wf Bound Heap Subo Block Subc Apart NL Keep Run Valid.
 eapply produce_mixed_sound; try eassumption.
 - apply(@below_mono 0 start); [lia|apply recursive_body_bounded].
 - apply recursive_body_in_world; assumption.
Qed.
Definition consume_recursive_body check table nl cert keep loc s id args plan log Q :=
 consume_mixed(recursive_read_predicates check table nl)nl cert check keep loc s(recursive_body_formula check table id args)plan log Q.
Theorem consume_recursive_body_sound check table nl rho cert keep loc s w id args plan log Q final :
 symcheck_sound check ->nl_footprint_local nl ->policy_sound(recursive_read_predicates check table nl)cert ->
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->preserves_log Q ->
 (forall p,subperm p(wperm w) ->nl_world_preserved nl w(World(wmem w)p(fun _=>None))) ->
 consume_recursive_body check table nl cert keep loc s id args plan log Q=(true,final) ->log_valid(recursive_read_predicates check table nl)nl final ->
 exists pc out ll lf,subperm pc(wperm w) /\recursive_read_predicates check table nl id args(wmem w)pc /\
 symbolic_models(recursive_read_predicates check table nl)rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Sound Local Policy Model Wf Keep NL Run Valid.
 destruct(@consume_mixed_sound(recursive_read_predicates check table nl)nl rho cert check keep loc s w
 (recursive_body_formula check table id args)plan log Q final Sound Policy Model Wf Keep Run Valid)
 as(pc & out & ll & lf & Sub & Body & Rest).
 exists pc,out,ll,lf; split; [exact Sub|]. split; [|exact Rest].
 eapply recursive_body_from_world; [exact Local|apply NL,Sub|exact Body].
Qed.
