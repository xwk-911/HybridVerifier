From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders ElaborationClosure
 MixedAssertions MixedMatching MixedConsumeCPS ReadArguments ArgumentCoverage
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL SourceArgumentCompilation
 RefiningWitnesses RefiningExplicitResources RefiningExplicitConsume RefiningPredicateConsume QuantifiedResourceExposure.
Import ListNotations.
Set Implicit Arguments.

Lemma witness_nth_bounded witnesses n i : below n(terms_vars witnesses) ->below n(term_vars(nth i witnesses(Lit 0))).
Proof.
 revert i; induction witnesses as[|t ts IH]; intros i Bound; destruct i; cbn; try(intros x F; contradiction).
 - apply below_app in Bound; exact(proj1 Bound).
 - apply IH; apply below_app in Bound; exact(proj2 Bound).
Qed.
Lemma witness_term_bounded t : forall start witnesses n,
 start<=n ->below n(terms_vars witnesses) ->below n(term_vars(witness_term start witnesses t)).
Proof.
 induction t as[v|x|op a IH|op a IHa b IHb]; intros start witnesses n Le Bound; cbn.
 - intros x F; contradiction.
 - change(below n(term_vars(if Nat.ltb x start then Sym x else nth(x-start)witnesses(Lit 0)))).
   destruct(Nat.ltb x start)eqn:Old; cbn.
   + apply Nat.ltb_lt in Old; intros y[<-|[]]; lia.
   + apply witness_nth_bounded,Bound.
 - apply IH; assumption.
 - apply below_app; split; [apply IHa|apply IHb]; assumption.
Qed.
Lemma witnessed_terms_bounded ts start witnesses n : start<=n ->below n(terms_vars witnesses) ->
 below n(terms_vars(map(witness_term start witnesses)ts)).
Proof.
 intros Le Bound; induction ts; cbn; [intros x F; contradiction|].
 apply below_app; split; [apply witness_term_bounded; assumption|exact IHts].
Qed.
Lemma witnessed_resources_bounded rs start witnesses n : start<=n ->below n(terms_vars witnesses) ->
 below n(flat_map resource_vars(map(witness_resource start witnesses)rs)).
Proof.
 intros Le Bound; induction rs as[|r rs IH]; cbn; [intros x F; contradiction|].
 apply below_app; split; [|exact IH]. destruct r as[[a T[v|]]|id args]; cbn.
 - apply below_app; split; apply witness_term_bounded; assumption.
 - rewrite app_nil_r; apply witness_term_bounded; assumption.
 - apply witnessed_terms_bounded; assumption.
Qed.
Definition witness_fresh start witnesses :=fold_right Nat.max start(map S(terms_vars witnesses)).
Lemma symbol_bound_fold xs start : start<=fold_right Nat.max start(map S xs) /\below(fold_right Nat.max start(map S xs))xs.
Proof.
 induction xs as[|x xs IH]; cbn; [split; [lia|intros y F; contradiction]|].
 change(start<=Nat.max(S x)(fold_right Nat.max start(map S xs)) /\below(Nat.max(S x)(fold_right Nat.max start(map S xs)))(x::xs)).
 destruct IH as[Le Bound]; pose proof(Nat.le_max_l(S x)(fold_right Nat.max start(map S xs)))as L.
 pose proof(Nat.le_max_r(S x)(fold_right Nat.max start(map S xs)))as R.
 split; [lia|]. intros y[<-|Member]; [lia|specialize(Bound y Member); lia].
Qed.
Lemma witness_fresh_properties start witnesses : start<=witness_fresh start witnesses /\below(witness_fresh start witnesses)(terms_vars witnesses).
Proof. apply symbol_bound_fold. Qed.
Definition instantiate_resource_view start witnesses v :=map(witness_resource start witnesses)(view_resources v).
Lemma instantiated_view_meaning pred rho start witnesses v m p :
 heap_meaning pred rho(instantiate_resource_view start witnesses v)m p ->quantified_view_meaning pred rho start v m p.
Proof.
 intro Heap; exists(env_valuation start rho(terms_denote rho witnesses)); split; [apply env_valuation_agrees|].
 apply witness_heap_meaning; exact Heap.
Qed.
Definition consume_quantified_exposure pred nl cert check loc context views env es start id view witnesses choice read_witnesses s plan log Q :=
 match nth_error views view with
 |None=>(false,log)
 |Some v=>if Nat.eqb(length witnesses)(view_count v)then
 consume_refining_resources pred nl cert check loc context(instantiate_resource_view start witnesses v)env es
 (witness_fresh start witnesses)id choice read_witnesses s plan log Q
 else(false,log)end.
Theorem consume_quantified_exposure_sound pred nl rho cert check loc context original views env es start id view witnesses choice read_witnesses s w plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 models pred nl rho context w ->bounded_state start context ->Forall(view_bounded start)views ->
 below start(terms_vars env) ->below start(arguments_vars es) ->arguments_scoped(length env)es ->
 quantified_exposure_sound pred original start views ->preserves_log Q ->
 consume_quantified_exposure pred nl cert check loc context views env es start id view witnesses choice read_witnesses s plan log Q=(true,final) ->
 log_valid pred nl final ->exists pc explicit_owned out ll lf,
 production_frame pred rho context w original /\source_argument_nl nl rho env w es id /\subperm pc(wperm w) /\
 heap_meaning pred rho original(wmem w)explicit_owned /\subperm explicit_owned pc /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Context State Bounds Env Vars Scope Fold Keep Run Valid.
 unfold consume_quantified_exposure in Run; destruct(nth_error views view)as[v|]eqn:Choice; [|discriminate].
 destruct(Nat.eqb(length witnesses)(view_count v))eqn:Arity; [|discriminate].
 assert(In v views)as Member by(eapply nth_error_In; exact Choice).
 destruct(witness_fresh_properties start witnesses)as[Le WitnessBound].
 destruct(@consume_refining_arbitrary_resources_sound pred nl rho cert check loc context
 (instantiate_resource_view start witnesses v)env es(witness_fresh start witnesses)id choice read_witnesses s w plan log Q final
 Sound Policy Model Wf Context(@below_mono start _ _ Le State)
 (@witnessed_resources_bounded(view_resources v)start witnesses _ Le WitnessBound)
 (@below_mono start _ _ Le Env)(@below_mono start _ _ Le Vars)Scope Keep Run Valid)
 as[owned[pc[pe[out[ll[lf[Formula[Frame[Source[Sub[Extra[Sube[After[Wout Rest]]]]]]]]]]]]]].
 exists pc,pe,out,ll,lf; split.
 - destruct Frame as[po[pr[Old[Heap[D[Spo Spr]]]]]]; exists po,pr; split; [exact Old|].
   split; [apply(Fold rho v Member); apply instantiated_view_meaning in Heap; exact Heap|auto].
 - split; [exact Source|]. split; [exact Sub|].
   split; [apply(Fold rho v Member); apply instantiated_view_meaning in Extra; exact Extra|].
   split; [exact Sube|]. split; [exact After|]. split; [exact Wout|exact Rest].
Qed.
