From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
 QuantifiedAssertions MixedAssertions MixedMatching MixedConsumeCPS MemoryFrame PredicateFormulaLocality
 RecursiveReadPredicates RecursiveReadPredicateCPS NLFootprintSupport.
Import ListNotations.
Set Implicit Arguments.
(* The frozen goal checks address support for models of this formula, rather
   than asserting either recursive folding or source soundness. *)
Definition mixed_support_goal pred nl demand f rho w :=forall p,subperm p(wperm w) ->
 mixed_meaning pred nl rho[]w f p ->mixed_supported pred nl demand rho[]w f p.
Definition consume_supported_mixed pred nl demand cert check keep loc s f plan log Q :=
 let '(seed,ll):=addcheck s loc(mixed_support_goal pred nl demand f)log in
 consume_mixed pred nl cert check keep loc seed f plan ll Q.
Lemma consume_supported_mixed_keeps pred nl demand cert check keep loc s f plan log Q :preserves_log Q ->forall v,
 In v log ->In v(snd(consume_supported_mixed pred nl demand cert check keep loc s f plan log Q)).
Proof. intros Keep v Member; apply consume_mixed_keeps_log; [exact Keep|right; exact Member]. Qed.
Theorem consume_supported_mixed_sound pred nl demand rho cert check keep loc s w f plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->preserves_log Q ->
 consume_supported_mixed pred nl demand cert check keep loc s f plan log Q=(true,final) ->log_valid pred nl final ->
 exists pc out ll lf,subperm pc(wperm w) /\mixed_supported pred nl demand rho[]w f pc /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Keep Run Valid.
 assert(log_valid pred nl(snd(addcheck s loc(mixed_support_goal pred nl demand f)log)))as Checked.
 { eapply valid_sublog; [|exact Valid]. intros v Member.
   pose proof(@consume_mixed_keeps_log pred nl cert check keep loc
    (fst(addcheck s loc(mixed_support_goal pred nl demand f)log))f plan
    (snd(addcheck s loc(mixed_support_goal pred nl demand f)log))Q Keep v Member)as Retained.
   unfold consume_supported_mixed in Run; cbn in Run,Retained; rewrite Run in Retained; exact Retained. }
 pose proof(@addcheck_log_requires_frozen_goal pred nl s loc(mixed_support_goal pred nl demand f)log Checked rho w Model)as Support.
 destruct(@consume_mixed_sound pred nl rho cert check keep loc
 (fst(addcheck s loc(mixed_support_goal pred nl demand f)log))w f plan
 (snd(addcheck s loc(mixed_support_goal pred nl demand f)log))Q final Sound Policy Model Wf Keep Run Valid)
 as(pc & out & ll & lf & Sub & Body & Rest).
 exists pc,out,ll,lf; split; [exact Sub|]. split; [apply Support; assumption|exact Rest].
Qed.
Definition consume_supported_recursive check table nl demand cert keep loc s id args plan log Q :=
 consume_supported_mixed(recursive_read_predicates check table nl)nl demand cert check keep loc s
 (recursive_body_formula check table id args)plan log Q.
Theorem consume_supported_recursive_sound check table nl demand rho cert keep loc s w id args plan log Q final :
 symcheck_sound check ->nl_footprint_local nl ->nl_demand_sound nl demand ->policy_sound(recursive_read_predicates check table nl)cert ->
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->preserves_log Q ->
 consume_supported_recursive check table nl demand cert keep loc s id args plan log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists pc out ll lf,subperm pc(wperm w) /\recursive_read_predicates check table nl id args(wmem w)pc /\
 symbolic_models(recursive_read_predicates check table nl)rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Sound Local Demand Policy Model Wf Keep Run Valid.
 destruct(@consume_supported_mixed_sound(recursive_read_predicates check table nl)nl demand rho cert check keep loc s w
 (recursive_body_formula check table id args)plan log Q final Sound Policy Model Wf Keep Run Valid)
 as(pc & out & ll & lf & Sub & Supported & Rest).
 exists pc,out,ll,lf; split; [exact Sub|]. split; [|exact Rest].
 apply recursive_read_predicate_unfold; unfold recursive_predicate_step,owned_formula.
 apply(@recursive_body_valuation check table id args _ nl rho predicate_zero_valuation(World(wmem w)pc(fun _=>None))pc).
 eapply mixed_supported_restrict; [apply recursive_read_predicates_local,Local|exact Demand|exact Sub|exact Supported].
Qed.
