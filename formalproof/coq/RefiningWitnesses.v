From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders ElaborationClosure MixedAssertions MixedClosure
 MixedReadExpansion BoundReadExpressions ReadArguments InitializedLoadCoverage RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningDelta.
Import ListNotations.
Set Implicit Arguments.
Lemma witness_map_identity {A:Type}(f:A->A)xs : (forall x,In x xs ->f x=x) ->map f xs=xs.
Proof. induction xs as[|x xs IH]; intro Fixed; cbn; [reflexivity|]. rewrite Fixed by(left; reflexivity). f_equal; apply IH; intros y Member; apply Fixed; right; exact Member. Qed.

(* Simultaneous, non-recursive substitution of only the closed fresh range.
   Arity is checked at the consumer; boundedness excludes the default case. *)
Fixpoint witness_term start (witnesses:list term) t := match t with
 |Lit v=>Lit v
 |Sym x=>if Nat.ltb x start then Sym x else nth(x-start)witnesses(Lit 0)
 |Unary op a=>Unary op(witness_term start witnesses a)
 |Binary op a b=>Binary op(witness_term start witnesses a)(witness_term start witnesses b)end.
Definition witness_resource start witnesses r := match r with
 |Storage(Cell a T v)=>Storage(Cell(witness_term start witnesses a)T(option_map(witness_term start witnesses)v))
 |Predicate id args=>Predicate id(map(witness_term start witnesses)args)end.
Definition witness_path start witnesses p := RefiningArgumentPath
 (map(witness_term start witnesses)(refined_arguments p))(refined_next p)
 (with_heaps(refined_context p)(map(witness_resource start witnesses)(h(freeze(refined_context p))))(hopt(freeze(refined_context p))))
 (map(witness_term start witnesses)(refined_tests p)).
Lemma witness_term_meaning t : forall start witnesses rho,
 denote rho(witness_term start witnesses t)=denote(env_valuation start rho(terms_denote rho witnesses))t.
Proof.
 induction t as[v|x|op a IH|op a IHa b IHb]; intros start witnesses rho; cbn; try rewrite IH; try rewrite IHa,IHb; try reflexivity.
 change(denote rho(if Nat.ltb x start then Sym x else nth(x-start)witnesses(Lit 0))=env_valuation start rho(terms_denote rho witnesses)x).
 unfold env_valuation; destruct(Nat.ltb x start); [reflexivity|].
 change(denote rho(nth(x-start)witnesses(Lit 0))=nth(x-start)(map(denote rho)witnesses)(denote rho(Lit 0))).
 rewrite map_nth; reflexivity.
Qed.
Lemma witness_terms_meaning ts start witnesses rho :
 terms_denote rho(map(witness_term start witnesses)ts)=terms_denote(env_valuation start rho(terms_denote rho witnesses))ts.
Proof.
 unfold terms_denote; rewrite map_map; apply map_ext; intro t; apply witness_term_meaning.
Qed.
Lemma witness_resource_meaning pred rho start witnesses r m owned :
 resource_meaning pred rho(witness_resource start witnesses r)m owned <->
 resource_meaning pred(env_valuation start rho(terms_denote rho witnesses))r m owned.
Proof.
 destruct r as[[a T[v|]]|id args]; cbn[resource_meaning witness_resource contents address ctype option_map];
 rewrite ?witness_term_meaning,?witness_terms_meaning; reflexivity.
Qed.
Lemma witness_heap_meaning hs : forall pred rho start witnesses m owned,
 heap_meaning pred rho(map(witness_resource start witnesses)hs)m owned <->
 heap_meaning pred(env_valuation start rho(terms_denote rho witnesses))hs m owned.
Proof.
 induction hs as[|r hs IH]; intros pred rho start witnesses m owned; cbn; [reflexivity|].
 unfold sep; setoid_rewrite witness_resource_meaning; setoid_rewrite IH; reflexivity.
Qed.
Lemma witness_tests_meaning rho start witnesses tests :
 Forall(fun t=>denote rho t<>0)(map(witness_term start witnesses)tests) <->
 Forall(fun t=>denote(env_valuation start rho(terms_denote rho witnesses))t<>0)tests.
Proof. rewrite Forall_map,!Forall_forall; setoid_rewrite witness_term_meaning; reflexivity. Qed.
Lemma witness_context_meaning pred nl rho env w start witnesses id p owned :
 mixed_meaning pred nl rho env w(open_refining_context id(witness_path start witnesses p))owned <->
 mixed_meaning pred nl(env_valuation start rho(terms_denote rho witnesses))env w(open_refining_context id p)owned.
Proof.
 rewrite !open_refining_context_meaning; cbn[refined_arguments witness_path refined_context refined_tests freeze with_heaps h].
 rewrite witness_terms_meaning,witness_heap_meaning; unfold refined_arguments_hold; cbn[refined_tests witness_path].
 rewrite witness_tests_meaning; reflexivity.
Qed.
Lemma witness_term_old t : forall start witnesses,below start(term_vars t) ->witness_term start witnesses t=t.
Proof.
 induction t as[v|x|op a IH|op a IHa b IHb]; intros start witnesses Bound; cbn in *; [reflexivity| |rewrite IH; auto|].
 - change((if Nat.ltb x start then Sym x else nth(x-start)witnesses(Lit 0))=Sym x).
   assert(x<start)by(apply Bound; left; reflexivity); apply Nat.ltb_lt in H; rewrite H; reflexivity.
 - apply below_app in Bound as[A B]; rewrite IHa,IHb; auto.
Qed.
Lemma witness_resource_old r start witnesses : below start(resource_vars r) ->witness_resource start witnesses r=r.
Proof.
 destruct r as[[a T[v|]]|id args]; cbn; intro Bound.
 - apply below_app in Bound as[A V]; rewrite witness_term_old by exact A; rewrite witness_term_old by exact V; reflexivity.
 - rewrite app_nil_r in Bound; rewrite witness_term_old by exact Bound; reflexivity.
 - f_equal; apply witness_map_identity; intros t Member; apply witness_term_old.
   exact(@below_flat_member term term_vars start args t Bound Member).
Qed.
Lemma witness_heap_old hs start witnesses : below start(flat_map resource_vars hs) ->map(witness_resource start witnesses)hs=hs.
Proof.
 intro Bound; apply witness_map_identity; intros r Member; apply witness_resource_old.
 exact(@below_flat_member resource resource_vars start hs r Bound Member).
Qed.
Lemma witness_initialized hs start witnesses : initialized_heap hs ->initialized_heap(map(witness_resource start witnesses)hs).
Proof.
 intro Init; apply Forall_map; eapply Forall_impl; [|exact Init].
 intros r I; destruct r as[[a T[v|]]|id args]; cbn in *; tauto.
Qed.
Lemma witness_refinement old new start witnesses : Forall2 resource_refines old new ->
 Forall2 resource_refines(map(witness_resource start witnesses)old)(map(witness_resource start witnesses)new).
Proof.
 intro R; induction R; cbn; constructor; [inversion H; subst; constructor|exact IHR].
Qed.
Lemma witness_read_origin old out start witnesses : below start(flat_map resource_vars old) ->read_heap_origin old out ->
 read_heap_origin old(map(witness_resource start witnesses)out).
Proof.
 intros Bound[delta[base[-> [Init Refines]]]]; rewrite map_app.
 exists(map(witness_resource start witnesses)delta),(map(witness_resource start witnesses)base); split; [reflexivity|].
 split; [apply witness_initialized,Init|].
 rewrite <-(@witness_heap_old old start witnesses Bound)at 1; apply witness_refinement,Refines.
Qed.
Theorem witnessed_arguments_origin check context env es start p witnesses :
 bounded_state start context ->In p(expand_refining_arguments check context env es start) ->
 read_heap_origin(h(freeze context))(h(freeze(refined_context(witness_path start witnesses p)))).
Proof.
 intros Bound Member; apply witness_read_origin; [apply bound_h,Bound|eapply refining_arguments_read_origin; exact Member].
Qed.
Theorem witnessed_context_implies_closed pred nl rho w start witnesses id p owned :
 start<=refined_next p ->below(refined_next p)(hformula_vars(open_refining_context id p)) ->
 length witnesses=refined_next p-start ->
 mixed_meaning pred nl rho[]w(open_refining_context id(witness_path start witnesses p))owned ->
 mixed_meaning pred nl rho[]w(close_refining_context start id p)owned.
Proof.
 intros Le Bound Arity Formula; apply witness_context_meaning in Formula.
 apply(@closed_refining_context_meaning pred nl rho w start id p owned Le Bound).
 exists(env_valuation start rho(terms_denote rho witnesses)); split; [apply env_valuation_agrees|].
 apply open_refining_context_meaning in Formula; exact Formula.
Qed.
Theorem witnessed_arguments_evaluate pred nl rho check context w env es start p witnesses owned id :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->
 below start(terms_vars env) ->below start(arguments_vars es) ->arguments_scoped(length env)es ->
 In p(expand_refining_arguments check context env es start) ->
 mixed_meaning pred nl rho[]w(open_refining_context id(witness_path start witnesses p))owned ->subperm owned(wperm w) ->
 arguments_evaluate rho(map(denote rho)env)w es(terms_denote rho(refined_arguments(witness_path start witnesses p))).
Proof.
 intros Sound Model State Env Vars Scope Member Formula Sub.
 apply witness_context_meaning in Formula; apply open_refining_context_meaning in Formula as[NL[Heap Tests]].
 set(rho':=env_valuation start rho(terms_denote rho witnesses)).
 assert(agrees_below start rho rho')as Agree by apply env_valuation_agrees.
 assert(models pred nl rho' context w)as Old.
 { apply(@snapshot_agree pred nl rho rho'(freeze context)w(bounded_agreement State Agree)); exact Model. }
 assert(models pred nl rho'(refined_context p)w)as Expanded.
 { eapply heap_update_only_model; [eapply refining_arguments_shell; exact Member|exact Old|exact Heap|exact Sub]. }
 cbn[refined_arguments witness_path]; rewrite witness_terms_meaning.
 apply(@arguments_evaluate_below_agree es env start rho rho' w _ Scope Env Vars Agree).
 exact(@refining_arguments_correct es pred nl rho' check context w env start p Sound Member Tests Expanded).
Qed.

Lemma checked_witness_range start next (witnesses:list term) x :
 length witnesses=next-start ->start<=x ->x<next ->
 exists t,nth_error witnesses(x-start)=Some t.
Proof.
 intros Arity Low High; destruct(nth_error witnesses(x-start))as[t|]eqn:Lookup; [exists t; reflexivity|].
 apply nth_error_None in Lookup; lia.
Qed.
