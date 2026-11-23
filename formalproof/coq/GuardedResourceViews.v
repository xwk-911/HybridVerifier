From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions MixedClosure ReadArguments ArgumentCoverage RefiningArguments RefiningContextNL
 RefiningExplicitResources QuantifiedResourceExposure.
Import ListNotations.
Set Implicit Arguments.

Lemma heap_footprint_equivalent pred rho hs m p q :
 (forall a,p a<->q a) ->heap_meaning pred rho hs m p ->heap_meaning pred rho hs m q.
Proof.
 intros Equal Heap; destruct hs as[|r hs].
 - intros a H; apply(Heap a),Equal,H.
 - destruct Heap as[pr[pt[D[J[Head Tail]]]]]; exists pr,pt; split; [exact D|].
   split; [intro a; rewrite <-(Equal a); apply J|auto].
Qed.
Lemma compiled_refining_footprint_equivalent pred nl rho check context w rs env es start id p q :
 bounded_state start(add_resources context rs) ->below start(terms_vars env) ->below start(arguments_vars es) ->
 (forall a,p a<->q a) ->mixed_meaning pred nl rho[]w(compile_refining_resources check context rs env es start id)p ->
 mixed_meaning pred nl rho[]w(compile_refining_resources check context rs env es start id)q.
Proof.
 intros State Env Vars Equal Formula; apply close_refining_contexts_member in Formula as[path[Member Formula]].
 destruct(@refining_arguments_bounded es check(add_resources context rs)env start path State Env Vars Member)
 as[Le[St[Vt Tt]]].
 pose proof(@open_refining_context_bounded _ id path St Vt Tt)as Bound.
 apply(@closed_refining_context_meaning pred nl rho w start id path p Le Bound)in Formula.
 destruct Formula as[rho'[Agree[NL[Heap Tests]]]].
 apply close_refining_contexts_member; exists path; split; [exact Member|].
 apply(@closed_refining_context_meaning pred nl rho w start id path q Le Bound).
 exists rho'; split; [exact Agree|]. split; [exact NL|].
 split; [eapply heap_footprint_equivalent; eassumption|exact Tests].
Qed.
Definition guard_formula (R:list nat->Prop) args :=HPhi(QAtom(QRelation R(map QFree args))).
Lemma mixed_guard_meaning pred nl rho w R args f p :
 (forall p q,(forall a,p a<->q a) ->mixed_meaning pred nl rho[]w f p ->mixed_meaning pred nl rho[]w f q) ->
 (mixed_meaning pred nl rho[]w(HSep(guard_formula R args)f)p <->
 R(terms_denote rho args) /\mixed_meaning pred nl rho[]w f p).
Proof.
 intro Stable; cbn[mixed_meaning guard_formula formula_meaning atom_meaning]; rewrite eval_free_terms; unfold sep,pure.
 split.
 - intros[pe[pf[D[J[[Guard Empty]Formula]]]]]; split; [exact Guard|].
   eapply Stable; [|exact Formula]. intro a; rewrite(J a); split; [auto|].
   intros[F|H]; [exfalso; exact(Empty a F)|exact H].
 - intros[Guard Formula]; exists(fun _=>False),p; split; [intros a F H; contradiction|].
   split; [intro a; tauto|]. split; [split; [exact Guard|intros a F; contradiction]|exact Formula].
Qed.
Record guarded_resource_view := GuardedView {
 guarded_resources:quantified_resource_view;
 view_guard:list nat->Prop;
 guard_arguments:list term}.
Definition guarded_view_bounded start v :=view_bounded start(guarded_resources v) /\
 below(start+view_count(guarded_resources v))(terms_vars(guard_arguments v)).
Definition guarded_view_meaning pred rho start v m p :=exists rho',agrees_below start rho rho' /\
 view_guard v(terms_denote rho'(guard_arguments v)) /\heap_meaning pred rho'(view_resources(guarded_resources v))m p.
Definition guarded_exposure_sound pred original start views :=forall rho v,In v views ->forall m p,
 guarded_view_meaning pred rho start v m p ->heap_meaning pred rho original m p.
Definition guarded_exposure_complete pred original start views :=forall rho m p,
 heap_meaning pred rho original m p ->exists v,In v views /\guarded_view_meaning pred rho start v m p.
Definition compile_guarded_view check context env es start id v :=
 close_mixed start(view_count(guarded_resources v))
 (HSep(guard_formula(view_guard v)(guard_arguments v))
 (compile_refining_resources check context(view_resources(guarded_resources v))env es(start+view_count(guarded_resources v))id)).
Fixpoint compile_guarded_exposure check context views env es start id :=match views with
 |[]=>HPhi(QAtom(QRelation(fun _=>False)[]))
 |v::vs=>HOr(compile_guarded_view check context env es start id v)(compile_guarded_exposure check context vs env es start id)end.
Lemma guarded_view_compile_meaning pred nl rho w check context env es start id v owned :
 bounded_state start context ->guarded_view_bounded start v ->below start(terms_vars env) ->below start(arguments_vars es) ->
 (mixed_meaning pred nl rho[]w(compile_guarded_view check context env es start id v)owned <->
 exists rho',agrees_below start rho rho' /\view_guard v(terms_denote rho'(guard_arguments v)) /\
 mixed_meaning pred nl rho'[]w
 (compile_refining_resources check context(view_resources(guarded_resources v))env es(start+view_count(guarded_resources v))id)owned).
Proof.
 intros State[Resources Guard]Env Vars; unfold compile_guarded_view.
 rewrite close_mixed_meaning.
 - unfold expanded_mixed_meaning; split; intros[rho'[Agree Formula]]; exists rho'; split; [exact Agree| |exact Agree|].
   + apply mixed_guard_meaning in Formula; [exact Formula|].
     intros p q Equal F; eapply compiled_refining_footprint_equivalent; [| | |exact Equal|exact F].
     * apply SharedResourceCompilation.add_resources_bounded; [exact(@below_mono start(start+view_count(guarded_resources v))_ ltac:(lia)State)|exact Resources].
     * exact(@below_mono start(start+view_count(guarded_resources v))_ ltac:(lia)Env).
     * exact(@below_mono start(start+view_count(guarded_resources v))_ ltac:(lia)Vars).
   + apply mixed_guard_meaning; [|exact Formula].
     intros p q Equal F; eapply compiled_refining_footprint_equivalent; [| | |exact Equal|exact F].
     * apply SharedResourceCompilation.add_resources_bounded; [exact(@below_mono start(start+view_count(guarded_resources v))_ ltac:(lia)State)|exact Resources].
     * exact(@below_mono start(start+view_count(guarded_resources v))_ ltac:(lia)Env).
     * exact(@below_mono start(start+view_count(guarded_resources v))_ ltac:(lia)Vars).
 - cbn[hformula_vars guard_formula qformula_vars qatom_vars]; apply below_app; split.
   + rewrite free_term_vars; exact Guard.
   + apply compile_refining_context_bounded.
Qed.
Lemma guarded_exposure_member pred nl rho w check context views env es start id owned :
 mixed_meaning pred nl rho[]w(compile_guarded_exposure check context views env es start id)owned <->
 exists v,In v views /\mixed_meaning pred nl rho[]w(compile_guarded_view check context env es start id v)owned.
Proof.
 induction views as[|v vs IH]; cbn[compile_guarded_exposure mixed_meaning].
 - cbn; unfold pure; firstorder.
 - rewrite IH; split.
   + intros[H|[r[M H]]]; [exists v|exists r]; cbn; auto.
   + intros[r[[<-|M]H]]; [left; exact H|right; exists r; auto].
Qed.

Definition require_view_test guard (positive:bool) v :=GuardedView(guarded_resources v)
 (fun values=>match values with
 |[]=>False
 |value::rest=>(if positive then value<>0 else value=0) /\view_guard v rest end)
 (guard::guard_arguments v).
Definition conditional_resource_views guard yes no :=
 map(require_view_test guard true)yes++map(require_view_test guard false)no.
Lemma require_view_test_bounded start guard positive v :
 below start(term_vars guard) ->guarded_view_bounded start v ->guarded_view_bounded start(require_view_test guard positive v).
Proof.
 intros Guard[Resources Bound]; split; [exact Resources|]. cbn[require_view_test guard_arguments terms_vars flat_map].
 apply below_app; split; [exact(@below_mono start(start+view_count(guarded_resources v))_ ltac:(lia)Guard)|exact Bound].
Qed.
Lemma require_view_test_meaning pred rho start guard positive v m p :
 below start(term_vars guard) ->
 (guarded_view_meaning pred rho start(require_view_test guard positive v)m p <->
 (if positive then denote rho guard<>0 else denote rho guard=0) /\guarded_view_meaning pred rho start v m p).
Proof.
 intro Bound; split.
 - intros[rho'[Agree[[Test Guard]Heap]]].
   assert(denote rho guard=denote rho' guard)as Equal by(apply term_agree; exact(bounded_agreement Bound Agree)).
   split; [now rewrite Equal|exists rho'; auto].
 - intros[Test[rho'[Agree[Guard Heap]]]].
   assert(denote rho guard=denote rho' guard)as Equal by(apply term_agree; exact(bounded_agreement Bound Agree)).
   exists rho'; split; [exact Agree|]. split; [split; [now rewrite <-Equal|exact Guard]|exact Heap].
Qed.
Theorem conditional_resource_views_meaning pred rho start guard yes no m p :
 below start(term_vars guard) ->
 ((exists v,In v(conditional_resource_views guard yes no) /\guarded_view_meaning pred rho start v m p) <->
 if Nat.eqb(denote rho guard)0 then exists v,In v no /\guarded_view_meaning pred rho start v m p
 else exists v,In v yes /\guarded_view_meaning pred rho start v m p).
Proof.
 intro Bound; unfold conditional_resource_views; split.
 - intros[v[Member Meaning]]; apply in_app_iff in Member as[Member|Member].
   + apply in_map_iff in Member as[old[<- Member]].
     apply require_view_test_meaning in Meaning as[Test Meaning]; [|exact Bound].
     cbn in Test; destruct(Nat.eqb(denote rho guard)0)eqn:Zero.
     * apply Nat.eqb_eq in Zero; contradiction.
     * exists old; auto.
   + apply in_map_iff in Member as[old[<- Member]].
     apply require_view_test_meaning in Meaning as[Test Meaning]; [|exact Bound].
     cbn in Test; destruct(Nat.eqb(denote rho guard)0)eqn:Zero.
     * exists old; auto.
     * apply Nat.eqb_neq in Zero; contradiction.
 - destruct(Nat.eqb(denote rho guard)0)eqn:Zero; intros[v[Member Meaning]].
   + exists(require_view_test guard false v); split; [apply in_app_iff; right; apply in_map,Member|].
     apply require_view_test_meaning; [exact Bound|split; [apply Nat.eqb_eq,Zero|exact Meaning]].
   + exists(require_view_test guard true v); split; [apply in_app_iff; left; apply in_map,Member|].
     apply require_view_test_meaning; [exact Bound|split; [apply Nat.eqb_neq,Zero|exact Meaning]].
Qed.
