From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions RefiningLoad
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases AutomaticSeededSource SourceAssertionWellFormed.
Import ListNotations.
Set Implicit Arguments.
Record read_predicate_declaration :=ReadPredicateDeclaration {
 read_predicate_id:nat; read_predicate_arity:nat; read_predicate_body:read_formula
}.
Definition read_predicate_scoped d :=read_formula_scoped(read_predicate_arity d)(read_predicate_body d).
(* This is a semantic obligation of a declaration, not a consequence of
   symbolic well-formedness. Both directions preserve the SAME footprint. *)
Definition read_predicate_agreement pred nl d :=forall rho args w p,
 length args=read_predicate_arity d ->subperm p(wperm w) ->
 (pred(read_predicate_id d)args(wmem w)p <->read_source_meaning pred nl rho args w(read_predicate_body d)p).
Definition compile_read_predicate check context d args start :=compile_seeded_source check context args(read_predicate_body d)start.
Theorem declared_read_predicate_compiles pred nl rho check context w d args start pc po :
 read_predicate_agreement pred nl d ->length args=read_predicate_arity d ->read_predicate_scoped d ->
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->below start(terms_vars args) ->below start(read_formula_vars(read_predicate_body d)) ->
 Forall storage_resource(h(freeze context)) ->seeded_source_coverage context args(read_predicate_body d)start ->
 pred(read_predicate_id d)(terms_denote rho args)(wmem w)pc ->subperm pc(wperm w) ->
 heap_meaning pred rho(h(freeze context))(wmem w)po ->subperm po(wperm w) ->disjoint pc po ->
 exists owned,mixed_meaning pred nl rho[]w(compile_read_predicate check context d args start)owned /\subperm owned(wperm w).
Proof.
 intros Agreement Arity Scope Sound Model Bound Args Vars Shape Coverage Block Subc Heap Subo Apart.
 eapply(@source_seeded_compilation pred nl rho check context w args(read_predicate_body d)start pc po); try eassumption.
 - rewrite Arity; exact Scope.
 - apply(Agreement rho(terms_denote rho args)w pc); [unfold terms_denote; rewrite length_map; exact Arity|exact Subc|exact Block].
Qed.
Theorem compiled_read_predicate_folds pred nl rho check context w d args start owned :
 read_predicate_agreement pred nl d ->length args=read_predicate_arity d ->
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->below start(terms_vars args) ->below start(read_formula_vars(read_predicate_body d)) ->
 mixed_meaning pred nl rho[]w(compile_read_predicate check context d args start)owned ->subperm owned(wperm w) ->
 exists pc transferred retained,pred(read_predicate_id d)(terms_denote rho args)(wmem w)pc /\subperm pc transferred /\
 heap_meaning pred rho(h(freeze context))(wmem w)retained /\disjoint transferred retained /\joins transferred retained owned /\
 subperm pc(wperm w) /\subperm retained(wperm(transfer w transferred)).
Proof.
 intros Agreement Arity Sound Model Bound Args Vars Formula Sub.
 destruct(@compiled_seeded_source_reflection pred nl rho check context w args(read_predicate_body d)start owned Sound Model Bound Args Vars Formula Sub)
 as(pc & transferred & retained & Source & Included & Private & Apart & Join & Subc & Keep).
 exists pc,transferred,retained; split; [|tauto].
 apply(Agreement rho(terms_denote rho args)w pc); [unfold terms_denote; rewrite length_map; exact Arity|exact Subc|exact Source].
Qed.
Definition verify_read_predicate_raw check context d args start log :=
 if Nat.eqb(length args)(read_predicate_arity d)
 then well_formed_seeded_source check context args(read_predicate_body d)start log(fun _ _ ll=>(true,ll)) else(false,log).
Definition verify_read_predicate check context d args start checker :=
 let '(ok,log):=verify_read_predicate_raw check(State(freeze context)[])d args start[]in ok && forallb checker log.
Lemma verify_read_predicate_keeps check context d args start log vc :In vc log ->In vc(snd(verify_read_predicate_raw check context d args start log)).
Proof.
 unfold verify_read_predicate_raw; destruct(Nat.eqb(length args)(read_predicate_arity d)); [|auto].
 apply well_formed_seeded_source_keeps; intros next out ll v Member; exact Member.
Qed.
Theorem verify_read_predicate_raw_sound pred nl rho check context w d args start pc po log final :
 read_predicate_agreement pred nl d ->read_predicate_scoped d ->
 symcheck_sound check ->models pred nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars args) ->below start(read_formula_vars(read_predicate_body d)) ->
 Forall storage_resource(h(freeze context)) ->seeded_source_coverage context args(read_predicate_body d)start ->
 pred(read_predicate_id d)(terms_denote rho args)(wmem w)pc ->subperm pc(wperm w) ->
 heap_meaning pred rho(h(freeze context))(wmem w)po ->subperm po(wperm w) ->disjoint pc po ->
 verify_read_predicate_raw check context d args start log=(true,final) ->log_valid pred nl final ->
 exists rho' next out,agrees_below start rho rho' /\start<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out).
Proof.
 intros Agreement Scope Sound Model Wf Bound Args Vars Shape Coverage Block Subc Heap Subo Apart Run Valid.
 unfold verify_read_predicate_raw in Run; destruct(Nat.eqb(length args)(read_predicate_arity d))eqn:Arity; [apply Nat.eqb_eq in Arity|discriminate].
 assert(read_source_meaning pred nl rho(terms_denote rho args)w(read_predicate_body d)pc)as Source.
 { apply(Agreement rho(terms_denote rho args)w pc); [unfold terms_denote; rewrite length_map; exact Arity|exact Subc|exact Block]. }
 destruct(@well_formed_seeded_source_sound pred nl rho check context w args(read_predicate_body d)start pc po log(fun _ _ ll=>(true,ll))final
 Sound Model Wf Bound Args Vars ltac:(rewrite Arity; exact Scope)Shape Coverage Source Heap Subo Subc Apart
 ltac:(intros next out ll vc Member; exact Member)Run Valid)
 as(rho' & next & out & pout & owned & ll & lf & Agree & Le & OutBound & Out & Wout & Rest).
 exists rho',next,out; tauto.
Qed.
Theorem verify_read_predicate_sound pred nl rho check context w d args start pc po checker :
 read_predicate_agreement pred nl d ->read_predicate_scoped d ->checker_sound pred nl checker ->
 symcheck_sound check ->models pred nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars args) ->below start(read_formula_vars(read_predicate_body d)) ->
 Forall storage_resource(h(freeze context)) ->seeded_source_coverage context args(read_predicate_body d)start ->
 pred(read_predicate_id d)(terms_denote rho args)(wmem w)pc ->subperm pc(wperm w) ->
 heap_meaning pred rho(h(freeze context))(wmem w)po ->subperm po(wperm w) ->disjoint pc po ->
 verify_read_predicate check context d args start checker=true ->
 exists rho' next out,agrees_below start rho rho' /\start<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out).
Proof.
 intros Agreement Scope Checker Sound Model Wf Bound Args Vars Shape Coverage Block Subc Heap Subo Apart Accepted.
 unfold verify_read_predicate in Accepted; destruct(verify_read_predicate_raw check(State(freeze context)[])d args start[])as[ok log]eqn:Run.
 apply andb_true_iff in Accepted as[-> Accepted].
 eapply(@verify_read_predicate_raw_sound pred nl rho check(State(freeze context)[])w d args start pc po[]log); try eassumption.
 eapply accepted_log_valid; eassumption.
Qed.
