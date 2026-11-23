From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume ResourceProduction
 QuantifiedAssertions QuantifiedSupport ProductionBinders ElaborationClosure MixedAssertions MixedClosure
 ReadArguments ArgumentCoverage RefiningLoad RefiningArguments RefiningContextNL
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadResourceSeeds
 ReadSeedParameters SeededReadCaseExpansion SeededReadCompilation.
Import ListNotations.
Set Implicit Arguments.
Fixpoint compile_seeded_cases check context cases next :=match cases with
 |[]=>HPhi(QAtom(QRelation(fun _=>False)[]))
 |c::rest=>HOr(compile_seeded_case check context c next)(compile_seeded_cases check context rest next)end.
Definition compile_seeded_source check context env f start :=match automatic_read_source_cases env f start with
 |None=>HPhi(QAtom(QRelation(fun _=>False)[]))
 |Some(cases,next)=>close_mixed start(next-start)(compile_seeded_cases check context cases next)end.
Definition seeded_source_coverage context env f start :=match automatic_read_source_cases env f start with
 |None=>False
 |Some(cases,_)=>Forall(fun c=>read_spine_storage(read_case_spine c) /\
   argument_locals_covered(gamma(freeze context))[](read_case_arguments c))cases end.
Lemma compile_seeded_cases_member pred nl rho w check context cases next owned :
 mixed_meaning pred nl rho[]w(compile_seeded_cases check context cases next)owned <->
 exists c,In c cases /\mixed_meaning pred nl rho[]w(compile_seeded_case check context c next)owned.
Proof.
 induction cases as[|c cs IH]; cbn[compile_seeded_cases mixed_meaning].
 - cbn; unfold pure; firstorder.
 - rewrite IH; split.
   + intros[H|[c'[M H]]]; [exists c|exists c']; cbn; auto.
   + intros[c'[[<-|M]H]]; [left; exact H|right; exists c'; auto].
Qed.
Lemma compile_seeded_cases_bounded check context cases next :below next(hformula_vars(compile_seeded_cases check context cases next)).
Proof.
 induction cases as[|c cs IH]; cbn[compile_seeded_cases hformula_vars].
 - intros x F; contradiction.
 - apply below_app; split; [apply compile_seeded_case_bounded|exact IH].
Qed.
Lemma compile_seeded_source_bounded check context env f start :below start(hformula_vars(compile_seeded_source check context env f start)).
Proof.
 unfold compile_seeded_source; destruct(automatic_read_source_cases env f start)as[[cases next]|].
 - apply close_mixed_bounded.
 - intros x F; contradiction.
Qed.
Lemma compiled_seeded_source_cases pred nl rho w check context env f start cases next owned :
 below start(terms_vars env) ->below start(read_formula_vars f) ->automatic_read_source_cases env f start=Some(cases,next) ->
 (mixed_meaning pred nl rho[]w(compile_seeded_source check context env f start)owned <->
 exists rho',agrees_below start rho rho' /\exists c,In c cases /\mixed_meaning pred nl rho'[]w(compile_seeded_case check context c next)owned).
Proof.
 intros Env Vars Generated; pose proof(@automatic_read_cases_bounded env f start cases next Env Vars Generated)as[Le Rest].
 unfold compile_seeded_source; rewrite Generated,close_mixed_meaning.
 - unfold expanded_mixed_meaning; setoid_rewrite compile_seeded_cases_member; reflexivity.
 - replace(start+(next-start))with next by lia; apply compile_seeded_cases_bounded.
Qed.
Theorem source_seeded_compilation pred nl rho check context w env f start logical_owned private_owned :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->read_formula_scoped(length env)f ->
 Forall storage_resource(h(freeze context)) ->seeded_source_coverage context env f start ->
 read_source_meaning pred nl rho(map(denote rho)env)w f logical_owned ->
 heap_meaning pred rho(h(freeze context))(wmem w)private_owned ->subperm private_owned(wperm w) ->
 subperm logical_owned(wperm w) ->disjoint logical_owned private_owned ->
 exists owned,mixed_meaning pred nl rho[]w(compile_seeded_source check context env f start)owned /\subperm owned(wperm w).
Proof.
 intros Sound Context State Env Vars Scope PrivateShape Coverage Source Private SubPrivate SubSource Apart.
 destruct(@scoped_source_has_read_cases env f start Scope)as[cases[next Generated]].
 destruct(@automatic_read_cases_bounded env f start cases next Env Vars Generated)as[Le[Bounds Scopes]].
 destruct(proj1(@automatic_read_cases_meaning pred nl rho env f start cases next w logical_owned Env Vars Generated)Source)
 as[rho1[Agree[c[Member Case]]]].
 assert(models pred nl rho1 context w)as Context1 by(apply(@snapshot_agree pred nl rho rho1(freeze context)w(bounded_agreement State Agree)); exact Context).
 assert(heap_meaning pred rho1(h(freeze context))(wmem w)private_owned)as Private1 by
 (apply(@heap_agree pred rho rho1(h(freeze context))(bounded_agreement(bound_h State)Agree)); exact Private).
 unfold seeded_source_coverage in Coverage; rewrite Generated in Coverage.
 apply Forall_forall with(x:=c)in Coverage; [|exact Member]. destruct Coverage as[Shape Locals].
 apply Forall_forall with(x:=c)in Bounds; [|exact Member]. apply Forall_forall with(x:=c)in Scopes; [|exact Member].
 destruct(@source_seeded_case_compiles pred nl rho1 check context w c next logical_owned private_owned
 Sound Context1(@below_mono start next _ Le State)Bounds Scopes PrivateShape Shape Locals Case Private1 SubPrivate SubSource Apart)
 as[owned[Formula Sub]].
 exists owned; split; [|exact Sub].
 apply(@compiled_seeded_source_cases pred nl rho w check context env f start cases next owned Env Vars Generated).
 exists rho1; split; [exact Agree|exists c; auto].
Qed.
Theorem compiled_seeded_source_reflection pred nl rho check context w env f start owned :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 mixed_meaning pred nl rho[]w(compile_seeded_source check context env f start)owned ->subperm owned(wperm w) ->
 exists logical_owned transferred retained,
 read_source_meaning pred nl rho(map(denote rho)env)w f logical_owned /\subperm logical_owned transferred /\
 heap_meaning pred rho(h(freeze context))(wmem w)retained /\disjoint transferred retained /\joins transferred retained owned /\
 subperm logical_owned(wperm w) /\subperm retained(wperm(transfer w transferred)).
Proof.
 intros Sound Context State Env Vars Formula Sub.
 destruct(automatic_read_source_cases env f start)as[[cases next]|]eqn:Generated.
 - apply(@compiled_seeded_source_cases pred nl rho w check context env f start cases next owned Env Vars Generated)in Formula.
   destruct Formula as[rho1[Agree[c[Member Formula]]]].
   destruct(@automatic_read_cases_bounded env f start cases next Env Vars Generated)as[Le[Bounds Scopes]].
   apply Forall_forall with(x:=c)in Bounds; [|exact Member]. apply Forall_forall with(x:=c)in Scopes; [|exact Member].
   assert(models pred nl rho1 context w)as Context1 by(apply(@snapshot_agree pred nl rho rho1(freeze context)w(bounded_agreement State Agree)); exact Context).
   destruct(@compiled_seeded_case_source pred nl rho1 check context w c next owned
   Sound Context1(@below_mono start next _ Le State)Bounds Scopes Formula Sub)
   as[logical_owned[transferred[retained[Source[Included[Private[Apart[Join[SubSource Keep]]]]]]]]].
   exists logical_owned,transferred,retained; split.
   + apply(@automatic_read_cases_meaning pred nl rho env f start cases next w logical_owned Env Vars Generated).
     exists rho1; split; [exact Agree|exists c; auto].
   + split; [exact Included|]. split.
     * apply(@heap_agree pred rho rho1(h(freeze context))(bounded_agreement(bound_h State)Agree)); exact Private.
     * tauto.
 - unfold compile_seeded_source in Formula; rewrite Generated in Formula; destruct Formula as[F Empty]; contradiction.
Qed.
