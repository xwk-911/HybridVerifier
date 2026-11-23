From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
 QuantifiedAssertions MixedAssertions MixedMatching MixedConsumeCPS MixedProduction
 ReadPredicateDeclarations SourceAssertionWellFormed RecursiveReadPredicates RecursiveReadPredicateCPS
 NLFootprintSupport SupportedRecursiveConsume PredicateFormulaLocality.
Import ListNotations.
Set Implicit Arguments.
Definition declaration_support_goal check table nl demand id rho w :=forall args,
 length args=read_predicate_arity(table id) ->
 mixed_support_goal(recursive_read_predicates check table nl)nl demand(recursive_body_formula check table id args)rho w.
Definition declaration_formals (table:read_predicate_table) id :=map Sym(seq 0(read_predicate_arity(table id))).
Definition verify_supported_declaration_raw check table nl demand id log :=
 if Nat.eqb(read_predicate_id(table id))id then
 let '(seed,ll):=addcheck owned_predicate_context 0(declaration_support_goal check table nl demand id)log in
 well_formed_seeded_source check seed(declaration_formals table id)(read_predicate_body(table id))
 (read_predicate_arity(table id))ll(fun _ _ logs=>(true,logs))
 else(false,log).
Definition verify_supported_declaration check table nl demand id checker :=
 let '(ok,log):=verify_supported_declaration_raw check table nl demand id[]in ok && forallb checker log.
Lemma verify_supported_declaration_keeps check table nl demand id log vc :In vc log ->
 In vc(snd(verify_supported_declaration_raw check table nl demand id log)).
Proof.
 unfold verify_supported_declaration_raw; destruct(Nat.eqb _ _); [|auto].
 intro Member; apply well_formed_seeded_source_keeps; [intros n s logs v H; exact H|right; exact Member].
Qed.
Definition declaration_supported check table nl demand id :=forall rho w,
 declaration_support_goal check table nl demand id rho w.
Theorem verify_supported_declaration_raw_certificate check table nl demand id log final :
 verify_supported_declaration_raw check table nl demand id log=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 read_predicate_id(table id)=id /\declaration_supported check table nl demand id.
Proof.
 intros Run Valid; unfold verify_supported_declaration_raw in Run.
 destruct(Nat.eqb(read_predicate_id(table id))id)eqn:Id; [apply Nat.eqb_eq in Id|discriminate].
 split; [exact Id|].
 assert(In(HVC 0(freeze owned_predicate_context)(declaration_support_goal check table nl demand id))final)as Member.
 { pose proof(@well_formed_seeded_source_keeps check
    (fst(addcheck owned_predicate_context 0(declaration_support_goal check table nl demand id)log))
    (declaration_formals table id)(read_predicate_body(table id))(read_predicate_arity(table id))
    (snd(addcheck owned_predicate_context 0(declaration_support_goal check table nl demand id)log))
    (fun _ _ logs=>(true,logs))ltac:(intros n s logs v H; exact H)
    (HVC 0(freeze owned_predicate_context)(declaration_support_goal check table nl demand id))ltac:(left; reflexivity))as Kept.
   cbn in Run,Kept; rewrite Run in Kept; exact Kept. }
 unfold log_valid in Valid; rewrite Forall_forall in Valid; specialize(Valid _ Member).
 intros rho w; apply Valid,owned_predicate_context_model.
Qed.
Theorem verify_supported_declaration_certificate check table nl demand id checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->
 verify_supported_declaration check table nl demand id checker=true ->
 read_predicate_id(table id)=id /\declaration_supported check table nl demand id.
Proof.
 intros Checker Accepted; unfold verify_supported_declaration in Accepted.
 destruct(verify_supported_declaration_raw check table nl demand id[])as[ok log]eqn:Run.
 apply andb_true_iff in Accepted as[-> Accepted].
 eapply verify_supported_declaration_raw_certificate; [exact Run|eapply accepted_log_valid; eassumption].
Qed.
Theorem verify_supported_declaration_checks_body check table nl demand id log final :
 verify_supported_declaration_raw check table nl demand id log=(true,final) ->
 well_formed_seeded_source check
 (fst(addcheck owned_predicate_context 0(declaration_support_goal check table nl demand id)log))
 (declaration_formals table id)(read_predicate_body(table id))(read_predicate_arity(table id))
 (snd(addcheck owned_predicate_context 0(declaration_support_goal check table nl demand id)log))
 (fun _ _ logs=>(true,logs))=(true,final).
Proof. unfold verify_supported_declaration_raw; destruct(Nat.eqb _ _); [auto|discriminate]. Qed.
Theorem certified_recursive_body_folds check table nl demand id args rho w p :
 nl_footprint_local nl ->nl_demand_sound nl demand ->declaration_supported check table nl demand id ->
 length args=read_predicate_arity(table id) ->subperm p(wperm w) ->
 mixed_meaning(recursive_read_predicates check table nl)nl rho[]w(recursive_body_formula check table id args)p ->
 recursive_read_predicates check table nl id args(wmem w)p.
Proof.
 intros Local Demand Certified Arity Sub Body; apply recursive_read_predicate_unfold.
 unfold recursive_predicate_step,owned_formula.
 apply(@recursive_body_valuation check table id args _ nl rho predicate_zero_valuation(World(wmem w)p(fun _=>None))p).
 eapply mixed_supported_restrict; [apply recursive_read_predicates_local,Local|exact Demand|exact Sub|].
 apply(Certified rho w args Arity p Sub Body).
Qed.
Theorem certified_recursive_consumption check table nl demand rho cert keep loc s w id args plan log Q final :
 symcheck_sound check ->nl_footprint_local nl ->nl_demand_sound nl demand ->declaration_supported check table nl demand id ->
 length args=read_predicate_arity(table id) ->policy_sound(recursive_read_predicates check table nl)cert ->
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->preserves_log Q ->
 consume_recursive_body check table nl cert keep loc s id args plan log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists pc out ll lf,subperm pc(wperm w) /\recursive_read_predicates check table nl id args(wmem w)pc /\
 symbolic_models(recursive_read_predicates check table nl)rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Sound Local Demand Certified Arity Policy Model Wf Keep Run Valid.
 destruct(@consume_mixed_sound(recursive_read_predicates check table nl)nl rho cert check keep loc s w
 (recursive_body_formula check table id args)plan log Q final Sound Policy Model Wf Keep Run Valid)
 as(pc & out & ll & lf & Sub & Body & Rest).
 exists pc,out,ll,lf; split; [exact Sub|]. split; [|exact Rest].
 eapply certified_recursive_body_folds; eassumption.
Qed.
From HybridQCP Require Import ReadSeedParameters.
Lemma declaration_formals_arity table id :length(declaration_formals table id)=read_predicate_arity(table id).
Proof. unfold declaration_formals; rewrite length_map,length_seq; reflexivity. Qed.
Lemma declaration_formals_bounded table id :below(read_predicate_arity(table id))(terms_vars(declaration_formals table id)).
Proof. apply(@fresh_read_parameters_bounded 0(read_predicate_arity(table id))). Qed.
