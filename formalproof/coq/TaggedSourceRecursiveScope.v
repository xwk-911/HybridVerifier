From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations SourceExposureCoverage IndexedSymbolicUnfold
 AutomaticPredicateExposure SymbolicProductionPartition TaggedHeapPartition ResourceCaseAlgebra.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import TaggedPredicateUnfold TaggedSourceTree TaggedSourceTreeAnalysis TaggedSourceTreeFootprints.
From HybridQCP Require Import TaggedSourceScopedUnfold TaggedSourceArgumentScope TaggedSourceProtectionAgreement TaggedSourceRefinedScope.
From HybridQCP Require Import TaggedSourceResidualProtection.
From HybridQCP Require Import TaggedSourcePredicateScope TaggedPredicatePreparation ReadDeclarationSyntax CertifiedPredicateEnvironment.
Theorem unfold_tagged_predicate_private_scope check actual_check table nl demand specs scope_env body selected rho s w xs index side id args start target other total log K final :
 symcheck_sound check ->symcheck_sound actual_check ->nl_footprint_local nl ->nl_demand_sound nl demand ->
 declaration_supported check table nl demand id ->below 0(read_formula_vars(read_predicate_body(table id))) ->read_predicate_scoped(table id) ->
 map snd xs=h(freeze s) ->nth_error xs index=Some(side,Predicate id args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context
 (map Lit(terms_denote rho args))(read_predicate_body(table id))0 ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))start ->
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 heap_meaning(recursive_read_predicates check table nl)rho(partition_side side xs)(wmem w)target ->
 heap_meaning(recursive_read_predicates check table nl)rho(partition_side(negb side)xs)(wmem w)other ->
 below start(tagged_tree_vars specs body) ->
 tagged_tree_scoped_heap selected(recursive_read_predicates check table nl)nl specs rho scope_env body(partition_side false xs)(wmem w)(if side then other else target) ->
 disjoint target other ->joins target other total ->subperm total(wperm w) ->
 (forall next tags out ll v,In v ll ->In v(snd(K next tags out ll))) ->
 unfold_tagged_predicate_at actual_check table s xs index start log K=(true,final) ->log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho' next out tags ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models(recursive_read_predicates check table nl)nl rho' out w /\
 heap_wf(freeze out) /\map snd tags=h(freeze out) /\
 heap_meaning(recursive_read_predicates check table nl)rho'(partition_side side tags)(wmem w)target /\
 heap_meaning(recursive_read_predicates check table nl)rho'(partition_side(negb side)tags)(wmem w)other /\
 heap_meaning(recursive_read_predicates check table nl)rho'(h(freeze out))(wmem w)total /\
 K next tags out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf /\
 tagged_tree_scoped_heap selected(recursive_read_predicates check table nl)nl specs rho' scope_env body(partition_side false tags)(wmem w)(if side then other else target).
Proof.
 intros Sound ActualSound Local Demand Certified Closed Scoped Shape At Canonical Actual Model Wf Bound Target Other Vars Private Apart Join Sub Keep Run Valid.
 destruct side.
 - eapply unfold_tagged_logical_private_scope; eassumption.
 - eapply unfold_tagged_predicate_scoped; eassumption.
Qed.

Definition tagged_scoped_preparation_result pred nl specs selected scope_env body rho w start logical private total K :=exists rho' next out tags ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out) /\
 map snd tags=h(freeze out) /\heap_meaning pred rho'(partition_side true tags)(wmem w)logical /\
 heap_meaning pred rho'(partition_side false tags)(wmem w)private /\heap_meaning pred rho'(h(freeze out))(wmem w)total /\
 K next tags out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf /\
 tagged_tree_scoped_heap selected pred nl specs rho' scope_env body(partition_side false tags)(wmem w)private.
Lemma terminal_tagged_scoped_preparation pred nl specs selected scope_env body rho s w xs start logical private total log K final :
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->map snd xs=h(freeze s) ->
 heap_meaning pred rho(partition_side true xs)(wmem w)logical ->heap_meaning pred rho(partition_side false xs)(wmem w)private ->
 tagged_tree_scoped_heap selected pred nl specs rho scope_env body(partition_side false xs)(wmem w)private ->
 disjoint logical private ->joins logical private total ->
 (forall next tags out ll v,In v ll ->In v(snd(K next tags out ll))) ->K start xs s log=(true,final) ->log_valid pred nl final ->
 tagged_scoped_preparation_result pred nl specs selected scope_env body rho w start logical private total K.
Proof.
 intros Model Wf Bound Shape L P PrivateScope D J Keep Run Valid.
 exists rho,start,s,xs,log,final; split; [intros x H; reflexivity|]. split; [lia|]. split; [exact Bound|].
 split; [exact Model|]. split; [exact Wf|]. split; [exact Shape|]. split; [exact L|]. split; [exact P|]. split.
 - rewrite <-Shape; eapply partition_heap_join; eassumption.
 - split; [exact Run|]. split; [|split; [exact Valid|exact PrivateScope]]. eapply valid_sublog; [|exact Valid]. intros v Member.
   pose proof(Keep start xs s log v Member)as Kept; rewrite Run in Kept; exact Kept.
Qed.
Theorem unfold_tagged_predicates_scoped fuel check actual_check table nl demand checker specs selected scope_env body :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho s w xs start logical private total log K final,
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->map snd xs=h(freeze s) ->
 heap_meaning(recursive_read_predicates check table nl)rho(partition_side true xs)(wmem w)logical ->
 heap_meaning(recursive_read_predicates check table nl)rho(partition_side false xs)(wmem w)private ->
 below start(tagged_tree_vars specs body) ->
 tagged_tree_scoped_heap selected(recursive_read_predicates check table nl)nl specs rho scope_env body(partition_side false xs)(wmem w)private ->
 disjoint logical private ->joins logical private total ->subperm total(wperm w) ->
 (forall next tags out ll v,In v ll ->In v(snd(K next tags out ll))) ->
 unfold_tagged_predicates fuel actual_check table s xs start log K=(true,final) ->log_valid(recursive_read_predicates check table nl)nl final ->
 tagged_scoped_preparation_result(recursive_read_predicates check table nl)nl specs selected scope_env body rho w start logical private total K.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage.
 induction fuel as[|fuel IH]; intros rho s w xs start logical private total log K final Model Wf Bound Shape L P BodyVars PrivateScope D J Sub Keep Run Valid.
 - exact(@terminal_tagged_scoped_preparation(recursive_read_predicates check table nl)nl specs selected scope_env body rho s w xs start logical private total log K final Model Wf Bound Shape L P PrivateScope D J Keep Run Valid).
 - cbn in Run; destruct(first_predicate_index(h(freeze s)))as[index|]eqn:Find.
   2:{ exact(@terminal_tagged_scoped_preparation(recursive_read_predicates check table nl)nl specs selected scope_env body rho s w xs start logical private total log K final Model Wf Bound Shape L P PrivateScope D J Keep Run Valid). }
   destruct(@first_predicate_selected(h(freeze s))index Find)as[id[args At]].
   pose proof(@selected_predicate_bounded start s index id args Bound At)as Args.
   rewrite <-Shape,nth_error_map in At; destruct(nth_error xs index)as[[side r]|]eqn:Selected; [|discriminate].
   cbn in At; injection At as Eq; subst r.
   set(target:=if side then logical else private); set(other:=if side then private else logical).
   assert(heap_meaning(recursive_read_predicates check table nl)rho(partition_side side xs)(wmem w)target)as Target by(unfold target; destruct side; assumption).
   assert(heap_meaning(recursive_read_predicates check table nl)rho(partition_side(negb side)xs)(wmem w)other)as Other by(unfold other; destruct side; assumption).
   assert(disjoint target other)as Apart by(unfold target,other; destruct side; [exact D|intros x A B; exact(D x B A)]).
   assert(joins target other total)as Join by(unfold target,other; destruct side; [exact J|intro x; rewrite(J x); tauto]).
   destruct(@selected_partition_frame(recursive_read_predicates check table nl)rho(wmem w)xs index side id args target Selected Target)
    as[pc[rest[Block Rest]]].
   pose proof(@recursive_block_arity check table nl id(terms_denote rho args)(wmem w)pc Block)as Arity.
   unfold terms_denote in Arity; rewrite length_map in Arity.
   assert(source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context
    (map Lit(terms_denote rho args))(read_predicate_body(table id))0)as Canonical.
   { apply Coverage; [unfold terms_denote; rewrite !length_map; exact Arity|].
     intros x Member; unfold terms_vars in Member; apply in_flat_map in Member as[t[Member Vars]].
     apply in_map_iff in Member as[v[<- In]]; contradiction. }
   destruct(@verify_scoped_declaration_sound check table nl demand id checker Checker(Accepted id))as[Scope[Closed[Id Certified]]].
   destruct(@unfold_tagged_predicate_private_scope check actual_check table nl demand specs scope_env body selected rho s w xs index side id args start target other total log
    (fun next tags out ll=>unfold_tagged_predicates fuel actual_check table out tags next ll K)final Sound ActualSound Local Demand
    Certified Closed Scope Shape Selected Canonical(Coverage id args start Arity Args)Model Wf Bound Target Other BodyVars ltac:(unfold target,other; destruct side; exact PrivateScope) Apart Join Sub
    ltac:(intros next tags out ll; apply unfold_tagged_predicates_keeps,Keep)Run Valid)
    as(rho1 & next & out & tags & ll & lf & Agree & Le & Bout & Mout & Wout & Output & T1 & O1 & Hout & Step & Vl & Vf & Scope1).
   assert(heap_meaning(recursive_read_predicates check table nl)rho1(partition_side true tags)(wmem w)logical)as L1 by
    (unfold target,other in *; destruct side; assumption).
   assert(heap_meaning(recursive_read_predicates check table nl)rho1(partition_side false tags)(wmem w)private)as P1 by
    (unfold target,other in *; destruct side; assumption).
   destruct(IH rho1 out w tags next logical private total ll K lf Mout Wout Bout Output L1 P1 (@below_mono start next _ Le BodyVars) ltac:(unfold target,other in Scope1; destruct side; exact Scope1) D J Sub Keep Step Vf)
    as(rho2 & last & finished & final_tags & logs & done & A2 & Le2 & B2 & M2 & W2 & Shape2 & L2 & P2 & H2 & Tail).
   exists rho2,last,finished,final_tags,logs,done; split.
   + intros x Lt; rewrite(A2 x ltac:(lia)); exact(Agree x Lt).
   + split; [lia|]. split; [exact B2|]. split; [exact M2|]. split; [exact W2|]. split; [exact Shape2|].
     split; [exact L2|]. split; [exact P2|]. split; [exact H2|exact Tail].
Qed.
