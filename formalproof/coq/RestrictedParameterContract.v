From HybridQCP Require Import QuantifiedAssertions.
From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState Expressions MemoryFrame
 DeclarationCPS ParameterInitialization ParameterSourcePrecondition.
Import ListNotations.
Set Implicit Arguments.

From HybridQCP Require Import ParameterLocalRead SeparatedSourceExit ParameterContractAbstraction.
Theorem restricted_parameter_local_read frame rho before bs entry addresses :
 parameters_run rho before bs entry addresses ->subperm frame(wperm before) ->forall x i T,
 formal_parameter_index x bs=Some(i,T) ->exists v,
 nth_error(map(fun b=>denote rho(parameter_value b))bs)i=Some v /\
 evaluates rho(world_without_permission entry frame)(ELocal x T)v.
Proof.
 intro Run; induction Run as[w|w b bs a after addresses Fresh Run IH]; intros SubFrame x i T Found; cbn in Found; [discriminate|].
 destruct(formal_parameter_index x bs)as[[j U]|]eqn:E.
 - inversion Found; subst; destruct(IH ltac:(intros z Own; left; apply SubFrame,Own) x j T E)as[v[Nth Eval]]. exists v; split; assumption.
 - destruct(Nat.eq_dec x(parameter_name b))as[Eq|Ne]; [|discriminate].
   inversion Found; subst x i T. exists(denote rho(parameter_value b)); split; [reflexivity|].
   eapply Eval_local with(a:=a).
   + change(wenv after(parameter_name b)=Some a); rewrite(parameters_preserve_unbound_local Run (parameter_name b)).
     * cbn; unfold bind_env; destruct(Nat.eq_dec(parameter_name b)(parameter_name b)); congruence.
     * apply formal_parameter_absent; exact E.
   + split; [apply(parameters_permissions Run a); left; right; reflexivity|]. intro Own; apply(proj2(proj2 Fresh)),SubFrame,Own.
   + exact(proj1 Fresh).
   + cbn [world_without_permission wmem]; rewrite <-(parameters_memory Run a); [|right; reflexivity].
     cbn; unfold write; destruct(Nat.eq_dec a a); congruence.
Qed.
Corollary restricted_parameter_local_value frame rho before bs entry addresses x i T v :
 parameters_run rho before bs entry addresses ->subperm frame(wperm before) ->formal_parameter_index x bs=Some(i,T) ->
 (evaluates rho(world_without_permission entry frame)(ELocal x T)v <->nth_error(map(fun b=>denote rho(parameter_value b))bs)i=Some v).
Proof.
 intros Run Sub Found; destruct(restricted_parameter_local_read Run Sub x Found)as[u[Nth Eval]].
 split; intro H.
 - assert(u=v)by(eapply evaluates_deterministic; eassumption); congruence.
 - assert(u=v)by congruence; subst; exact Eval.
Qed.

From HybridQCP Require Import BoundReadExpressions ReadArguments ReadSourceAssertions.
Theorem restricted_abstract_parameter_read_meaning frame rho before bs entry addresses :
 parameters_run rho before bs entry addresses ->subperm frame(wperm before) ->forall e locals v,
 bound_evaluates rho(locals++map(fun b=>denote rho(parameter_value b))bs)(world_without_permission entry frame)
   (abstract_parameter_read bs(length locals)e)v <->
 bound_evaluates rho(locals++map(fun b=>denote rho(parameter_value b))bs)(world_without_permission entry frame) e v.
Proof.
 intros Run SubFrame; induction e as[t|x T|a IH T|op a IH|op a IHa b IHb|g IHg a IHa b IHb]; intros locals v; cbn.
 - reflexivity.
 - destruct(formal_parameter_index x bs)as[[i U]|]eqn:Found; [|reflexivity].
   destruct(Nat.eq_dec T U)as[Eq|Ne]; [subst U|reflexivity].
   pose proof(@restricted_parameter_local_value frame rho before bs entry addresses x i T v Run SubFrame Found)as Value.
   split; intro H; inversion H; subst.
   + apply BE_local,Value. match goal with E:eval_qterm _ _ _ = _ |- _ =>
       cbn in E; rewrite nth_error_app2 in E by lia;
       replace(length locals+i-length locals)with i in E by lia; exact E end.
   + apply BE_value; cbn. rewrite nth_error_app2 by lia.
     replace(length locals+i-length locals)with i by lia. apply Value; assumption.
 - split; intro H; inversion H; subst; eapply BE_read; try eassumption; apply IH; eassumption.
 - split; intro H; inversion H; subst; constructor; apply IH; assumption.
 - split; intro H; inversion H; subst; constructor; [apply IHa|apply IHb|apply IHa|apply IHb]; assumption.
 - split; intro H; inversion H; subst.
   + eapply BE_true; [apply IHg; eassumption|eassumption|apply IHa; assumption].
   + eapply BE_false; [apply IHg|apply IHb]; assumption.
   + eapply BE_true; [apply IHg; eassumption|eassumption|apply IHa; assumption].
   + eapply BE_false; [apply IHg|apply IHb]; assumption.
Qed.
Theorem restricted_abstract_parameter_arguments_meaning frame rho before bs entry addresses :
 parameters_run rho before bs entry addresses ->subperm frame(wperm before) ->forall es locals vs,
 arguments_evaluate rho(locals++map(fun b=>denote rho(parameter_value b))bs)(world_without_permission entry frame)
   (map(abstract_parameter_read bs(length locals))es)vs <->
 arguments_evaluate rho(locals++map(fun b=>denote rho(parameter_value b))bs)(world_without_permission entry frame) es vs.
Proof.
 intros Run SubFrame; induction es as[|e es IH]; intros locals vs; cbn.
 - reflexivity.
 - pose proof(fun v=>restricted_abstract_parameter_read_meaning Run SubFrame e locals v)as Head.
   split; intro H; inversion H; subst; constructor; [apply Head|apply IH|apply Head|apply IH]; assumption.
Qed.
Theorem restricted_abstract_parameter_contract_meaning frame rho before bs entry addresses :
 parameters_run rho before bs entry addresses ->subperm frame(wperm before) ->forall f pred nl locals p,
 read_source_meaning pred nl rho(locals++map(fun b=>denote rho(parameter_value b))bs)(world_without_permission entry frame)
   (abstract_parameter_contract bs(length locals)f)p <->
 read_source_meaning pred nl rho(locals++map(fun b=>denote rho(parameter_value b))bs)(world_without_permission entry frame) f p.
Proof.
 intros Run SubFrame; induction f as[k es|id es body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb];
 intros pred nl locals p; cbn.
 - setoid_rewrite(restricted_abstract_parameter_arguments_meaning Run SubFrame es locals); reflexivity.
 - setoid_rewrite(restricted_abstract_parameter_arguments_meaning Run SubFrame es locals).
   setoid_rewrite(IH pred nl locals p); reflexivity.
 - setoid_rewrite(IHa pred nl locals); setoid_rewrite(IHb pred nl locals); reflexivity.
 - rewrite(IHa pred nl locals p),(IHb pred nl locals p); reflexivity.
 - split; intros[v H]; exists v; apply(IH pred nl(v::locals)p); exact H.
 - setoid_rewrite(restricted_abstract_parameter_read_meaning Run SubFrame g locals).
   split; intros[v[Eval Branch]]; exists v; split; [exact Eval| |exact Eval|];
   destruct(Nat.eqb v 0); [apply IHb|apply IHa|apply IHb|apply IHa]; exact Branch.
Qed.

From HybridQCP Require Import NLFootprintSupport SourceEntryWorldTransfer.
Theorem restricted_parameters_extend_source_locals frame rho before bs entry addresses names :
 parameters_run rho before bs entry addresses ->
 (forall x,In x names ->~In x(map parameter_name bs)) ->
 source_world_extension_on names(world_without_permission before frame)(world_without_permission entry frame).
Proof.
 intros Run Locals; split.
 - intros a[Own Away]; split; [apply(parameters_permissions Run a); left; exact Own|exact Away].
 - split.
   + intros a[Own Away]; exact(parameters_memory Run a Own).
   + intros x Member a Binding; change(wenv entry x=Some a).
     rewrite(parameters_preserve_unbound_local Run x(Locals x Member)); exact Binding.
Qed.
Theorem abstract_parameter_precondition_restricted_entry frame pred nl demand rho before bs entry addresses f logical :
 predicates_local pred ->nl_demand_sound nl demand ->parameters_run rho before bs entry addresses ->
 subperm frame(wperm before) ->
 (forall x,In x(source_local_names(abstract_parameter_contract bs 0 f)) ->~In x(map parameter_name bs)) ->
 subperm logical(wperm(world_without_permission before frame)) ->
 read_source_meaning pred(supported_nl nl demand(wperm(world_without_permission before frame)))rho
 (map(fun b=>denote rho(parameter_value b))bs)(world_without_permission before frame)(abstract_parameter_contract bs 0 f)logical ->
 read_source_meaning pred nl rho(map(fun b=>denote rho(parameter_value b))bs)(world_without_permission entry frame)f logical.
Proof.
 intros Local Demand Run SubFrame Locals Sub Pre.
 apply(restricted_abstract_parameter_contract_meaning Run SubFrame f pred nl [] logical).
 eapply supported_source_world_transfer; [exact Local|exact Demand| |exact Sub|exact Pre].
 eapply restricted_parameters_extend_source_locals; eassumption.
Qed.
