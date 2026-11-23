From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS EvalModes MixedAllocationCall ObjectAllocation AllocationFacts FiniteMixedCalls.
Import ListNotations.
Set Implicit Arguments.
Definition allocation_region_vars regions :=flat_map(fun r=>term_vars(region_base r))regions.
Definition regional_allocation_facts (allocation:option(list nat)) s regions result :=match allocation with
 |None=>[]|Some types=>allocation_facts result(length types)(storage_regions(h(freeze s)++hopt(freeze s))++regions)end.
Lemma allocation_regions_agree rho rho' w regions :agree_on(allocation_region_vars regions)rho rho' ->
 Forall(region_certified rho w)regions ->Forall(region_certified rho' w)regions.
Proof.
 intros Agree Cert; apply Forall_forall; intros r Member.
 apply Forall_forall with(x:=r)in Cert; [|exact Member]. unfold region_certified in *.
 assert(denote rho(region_base r)=denote rho'(region_base r))as Base.
 { apply term_agree; intros x Var; apply Agree; apply in_flat_map; exists r; auto. }
 rewrite <-Base; exact Cert.
Qed.
Theorem regional_allocation_facts_true pred rho allocation s before after result regions :
 symbolic_models pred rho(freeze s)before ->Forall(region_certified rho before)regions ->
 allocator_effect allocation before(denote rho result)after ->
 Forall(fun P=>prop_meaning P rho)(regional_allocation_facts allocation s regions result).
Proof.
 intros Model Regions Effect; destruct allocation as[types|]; [|constructor].
 inversion Effect as[w ts base Nonempty Fresh]; subst.
 eapply allocation_facts_true; [exact Fresh|destruct types; cbn in *; [contradiction|lia]|].
 apply Forall_app; split; [eapply heap_regions_certified; exact Model|exact Regions].
Qed.
Lemma regional_allocation_facts_bounded allocation s regions result n :bounded_state n s ->
 below n(term_vars result) ->below n(allocation_region_vars regions) ->
 below n(flat_map prop_vars(regional_allocation_facts allocation s regions result)).
Proof.
 intros Bound Result Regions; destruct allocation as[types|]; [|intros x H; contradiction].
 apply allocation_facts_bounded; [exact Result|]. rewrite flat_map_app; apply below_app; split; [|exact Regions].
 apply storage_regions_bounded; rewrite flat_map_app; apply below_app; split; [apply bound_h,Bound|apply bound_hopt,Bound].
Qed.
Definition live_regions_goal regions :valuation->world->Prop :=fun rho w=>Forall(region_certified rho w)regions.
Definition check_live_regions regions context loc log(Q:continuation) :=
 let '(checked,logs):=addcheck context loc(live_regions_goal regions)log in Q checked logs.
Lemma check_live_regions_keeps regions context loc log Q :preserves_log Q ->forall v,In v log ->
 In v(snd(check_live_regions regions context loc log Q)).
Proof. intros Keep v Member; apply Keep; right; exact Member. Qed.
Theorem check_live_regions_certifies pred nl regions context loc log Q final rho w :
 models pred nl rho context w ->preserves_log Q ->
 check_live_regions regions context loc log Q=(true,final) ->log_valid pred nl final ->Forall(region_certified rho w)regions.
Proof.
 intros Model Keep Run Valid; unfold check_live_regions in Run; cbn[addcheck]in Run.
 assert(In(HVC loc(freeze context)(live_regions_goal regions))final)as Member.
 { pose proof(f_equal snd Run)as LogEq; cbn in LogEq; rewrite <-LogEq; apply Keep; left; reflexivity. }
 apply Forall_forall with(x:=HVC loc(freeze context)(live_regions_goal regions))in Valid; [exact(Valid rho w Model)|exact Member].
Qed.
Theorem storage_live_regions_goal pred rho s w :symbolic_models pred rho(freeze s)w ->
 live_regions_goal(storage_regions(h(freeze s)++hopt(freeze s)))rho w.
Proof. apply heap_regions_certified. Qed.
