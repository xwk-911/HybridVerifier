From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume ResourceProduction QuantifiedSupport ProductionBinders MixedAssertions MixedProduction ReadArguments ArgumentCoverage
 SourceArgumentCompilation SharedResourceCompilation InitializedLoadCoverage RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningDelta.
Import ListNotations.
Set Implicit Arguments.

Lemma heap_slice_lengths old added base : length old=length base ->
 refinement_delta old(added++base)=added /\refinement_base old(added++base)=base.
Proof.
 intro Length; unfold refinement_delta,refinement_base; rewrite length_app.
 replace(length added+length base-length old)with(length added)by lia.
 rewrite firstn_app,skipn_app,firstn_all,skipn_all,Nat.sub_diag; cbn; rewrite app_nil_r; auto.
Qed.
Theorem explicit_refinement_partition private explicit out : extends_refined_heap(explicit++private)out ->
 exists added formal retained,out=added++formal++retained /\
 Forall2 resource_refines explicit formal /\Forall2 resource_refines private retained /\
 refinement_delta(explicit++private)out=added /\
 refinement_delta private out=added++formal /\refinement_base private out=retained.
Proof.
 intros[d[base[-> R]]]; destruct(@resources_refine_split explicit private base R)as[formal[retained[E[Re Rp]]]].
 pose proof(resources_refine_length R)as L; pose proof(resources_refine_length Rp)as Lp.
 destruct(@heap_slice_lengths(explicit++private)d base L)as[Da Ba].
 rewrite E in Da|-*; exists d,formal,retained; split; [reflexivity|].
 split; [exact Re|]. split; [exact Rp|]. split; [exact Da|]. rewrite app_assoc.
 apply heap_slice_lengths,Lp.
Qed.
Theorem explicit_refinement_transfers_original pred rho private explicit out m pc :
 extends_refined_heap(explicit++private)out ->heap_meaning pred rho(refinement_delta private out)m pc ->
 exists added owned,heap_meaning pred rho explicit m owned /\subperm owned pc /\disjoint added owned /\joins added owned pc.
Proof.
 intros Origin Target; destruct(@explicit_refinement_partition private explicit out Origin)as[d[f[r[E[Rf[Rr[D[Transfer Base]]]]]]]].
 rewrite Transfer in Target; destruct(@heap_append_split pred rho d f m pc Target)as[pd[pf[Hd[Hf[Apart Join]]]]].
 exists pd,pf; split; [eapply resources_refine_forget; eassumption|].
 split; [intros a Own; apply Join; right; exact Own|auto].
Qed.
Lemma storage_refinement old new : Forall2 resource_refines old new ->Forall storage_resource old ->Forall storage_resource new.
Proof.
 intro R; induction R; intro Shape; [constructor|]. inversion Shape; subst; constructor; [inversion H; subst; auto|apply IHR; assumption].
Qed.
Lemma explicit_storage_transfer_shape private explicit out :
 Forall storage_resource explicit ->read_heap_origin(explicit++private)out ->Forall storage_resource(refinement_delta private out).
Proof.
 intros Shape Origin; destruct Origin as[d[base[E[Init R]]]].
 assert(extends_refined_heap(explicit++private)out)as Ext by(exists d,base; auto).
 destruct(@explicit_refinement_partition private explicit out Ext)as[added[f[r[E'[Rf[Rr[D[Transfer Base]]]]]]]].
 assert(initialized_heap added)as Ia.
 { rewrite <-D; apply read_origin_delta_initialized; exists d,base; auto. }
 rewrite Transfer; apply Forall_app; split.
 - eapply Forall_impl; [|exact Ia]. intros x I; destruct x as[[a T[v|]]|id args]; cbn in *; tauto.
 - eapply storage_refinement; eassumption.
Qed.
Lemma explicit_private_origin private explicit out : extends_refined_heap(explicit++private)out ->extends_refined_heap private out.
Proof. intro R; eapply refined_heap_trans; [apply refined_heap_add|exact R]. Qed.

Definition compile_refining_resources check context rs env es n id :=
 compile_refining_context check(add_resources context rs)env es n id.
Theorem source_refining_resources_compile pred nl rho check context w rs env es n id :
 symcheck_sound check ->models pred nl rho context w ->bounded_state n context ->
 below n(flat_map resource_vars rs) ->below n(terms_vars env) ->below n(arguments_vars es) ->arguments_scoped(length env)es ->
 Forall storage_resource(h(freeze context)) ->Forall storage_resource rs ->argument_locals_covered(gamma(freeze context))env es ->
 production_frame pred rho context w rs ->source_argument_nl nl rho env w es id ->
 exists owned,mixed_meaning pred nl rho[]w(compile_refining_resources check context rs env es n id)owned /\subperm owned(wperm w).
Proof.
 intros Sound Context State Resources Env Vars Scope Private Explicit Locals Frame Source.
 eapply source_refining_context_compile; [exact Sound|eapply produce_resources_sound; eassumption|
 apply add_resources_bounded; assumption|exact Env|exact Vars|exact Scope| |exact Locals|exact Source].
 apply Forall_app; auto.
Qed.
Theorem compiled_refining_resources_source pred nl rho check context w rs env es n id owned :
 symcheck_sound check ->models pred nl rho context w ->bounded_state n context ->
 below n(flat_map resource_vars rs) ->below n(terms_vars env) ->below n(arguments_vars es) ->arguments_scoped(length env)es ->
 mixed_meaning pred nl rho[]w(compile_refining_resources check context rs env es n id)owned ->subperm owned(wperm w) ->
 production_frame pred rho context w rs /\source_argument_nl nl rho env w es id.
Proof.
 intros Sound Context State Resources Env Vars Scope Formula Sub.
 assert(bounded_state n(add_resources context rs))as Bound by(apply add_resources_bounded; assumption).
 destruct(@compiled_refining_context_partition pred nl rho check(add_resources context rs)w env es n id owned
 Bound Env Vars Formula)as[rho'[p[pd[pb[Agree[Member[NL[Delta[Base[Old[Apart Join]]]]]]]]]]].
 assert(heap_meaning pred rho(rs++h(freeze context))(wmem w)pb)as Original.
 { apply(@heap_agree pred rho rho'(rs++h(freeze context))(bounded_agreement(bound_h Bound)Agree)); exact Old. }
 destruct(@heap_append_split pred rho rs(h(freeze context))(wmem w)pb Original)as[pe[po[Extra[Private[Separate Split]]]]].
 assert(production_frame pred rho context w rs)as Frame.
 { exists po,pe; split; [exact Private|]. split; [exact Extra|]. split; [exact Separate|]. split.
   - intros a H; apply Sub,Join; right; apply Split; right; exact H.
   - intros a H; apply Sub,Join; right; apply Split; left; exact H. }
 split; [exact Frame|]. eapply compiled_refining_context_evaluates; [exact Sound|eapply produce_resources_sound; eassumption|
 exact Bound|exact Env|exact Vars|exact Scope|exact Formula|exact Sub].
Qed.
Definition produce_refining_resources check context rs env es n id log Q :=
 produce_refining_context check(add_resources context rs)env es n id log Q.
Theorem produce_refining_resources_sound pred nl rho check context w rs env es n id log Q final :
 symcheck_sound check ->models pred nl rho context w ->heap_wf(freeze context) ->bounded_state n context ->
 below n(flat_map resource_vars rs) ->below n(terms_vars env) ->below n(arguments_vars es) ->arguments_scoped(length env)es ->
 Forall storage_resource(h(freeze context)) ->Forall storage_resource rs ->argument_locals_covered(gamma(freeze context))env es ->
 production_frame pred rho context w rs ->source_argument_nl nl rho env w es id ->(forall next,preserves_log(Q next)) ->
 produce_refining_resources check context rs env es n id log Q=(true,final) ->log_valid pred nl final ->
 exists rho' next out pout owned ll lf,
 agrees_below n rho rho' /\n<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning pred rho'(h(freeze out))(wmem w)pout /\joins(fun _=>False)owned pout /\
 Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Context Wf State Resources Env Vars Scope Private Explicit Locals Frame Source Keep Run Valid.
 eapply produce_refining_context_sound; [exact Sound|eapply produce_resources_sound; eassumption|exact Wf|
 apply add_resources_bounded; assumption|exact Env|exact Vars|exact Scope| |exact Locals|exact Source|exact Keep|exact Run|exact Valid].
 apply Forall_app; auto.
Qed.
