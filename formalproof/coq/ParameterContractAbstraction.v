From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState Expressions QuantifiedAssertions
 BoundReadExpressions ReadArguments ReadSourceAssertions ParameterInitialization.
From HybridQCP Require Import ParameterLocalRead.
Import ListNotations.
Set Implicit Arguments.

Fixpoint abstract_parameter_read bs depth e :=match e with
 |BValue t=>BValue t
 |BLocal x T=>match formal_parameter_index x bs with
   |Some(i,U)=>if Nat.eq_dec T U then BValue(QBound(depth+i)) else BLocal x T
   |None=>BLocal x T end
 |BRead a T=>BRead(abstract_parameter_read bs depth a)T
 |BUnary op a=>BUnary op(abstract_parameter_read bs depth a)
 |BBinary op a b=>BBinary op(abstract_parameter_read bs depth a)(abstract_parameter_read bs depth b)
 |BIf g a b=>BIf(abstract_parameter_read bs depth g)(abstract_parameter_read bs depth a)(abstract_parameter_read bs depth b)end.
Fixpoint abstract_parameter_contract bs depth f :=match f with
 |ReadAtom k es=>ReadAtom k(map(abstract_parameter_read bs depth)es)
 |ReadNL id es body=>ReadNL id(map(abstract_parameter_read bs depth)es)(abstract_parameter_contract bs depth body)
 |ReadSep a b=>ReadSep(abstract_parameter_contract bs depth a)(abstract_parameter_contract bs depth b)
 |ReadOr a b=>ReadOr(abstract_parameter_contract bs depth a)(abstract_parameter_contract bs depth b)
 |ReadExists body=>ReadExists(abstract_parameter_contract bs(S depth)body)
 |ReadIf g a b=>ReadIf(abstract_parameter_read bs depth g)(abstract_parameter_contract bs depth a)(abstract_parameter_contract bs depth b)end.

Theorem abstract_parameter_read_meaning rho before bs entry addresses :
 parameters_run rho before bs entry addresses ->forall e locals v,
 bound_evaluates rho(locals++map(fun b=>denote rho(parameter_value b))bs)entry
   (abstract_parameter_read bs(length locals)e)v <->
 bound_evaluates rho(locals++map(fun b=>denote rho(parameter_value b))bs)entry e v.
Proof.
 intro Run; induction e as[t|x T|a IH T|op a IH|op a IHa b IHb|g IHg a IHa b IHb]; intros locals v; cbn.
 - reflexivity.
 - destruct(formal_parameter_index x bs)as[[i U]|]eqn:Found; [|reflexivity].
   destruct(Nat.eq_dec T U)as[Eq|Ne]; [subst U|reflexivity].
   pose proof(@initialized_parameter_local_value rho before bs entry addresses x i T v Run Found)as Value.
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
Theorem abstract_parameter_arguments_meaning rho before bs entry addresses :
 parameters_run rho before bs entry addresses ->forall es locals vs,
 arguments_evaluate rho(locals++map(fun b=>denote rho(parameter_value b))bs)entry
   (map(abstract_parameter_read bs(length locals))es)vs <->
 arguments_evaluate rho(locals++map(fun b=>denote rho(parameter_value b))bs)entry es vs.
Proof.
 intro Run; induction es as[|e es IH]; intros locals vs; cbn.
 - reflexivity.
 - pose proof(fun v=>abstract_parameter_read_meaning Run e locals v)as Head.
   split; intro H; inversion H; subst; constructor; [apply Head|apply IH|apply Head|apply IH]; assumption.
Qed.
Theorem abstract_parameter_contract_meaning rho before bs entry addresses :
 parameters_run rho before bs entry addresses ->forall f pred nl locals p,
 read_source_meaning pred nl rho(locals++map(fun b=>denote rho(parameter_value b))bs)entry
   (abstract_parameter_contract bs(length locals)f)p <->
 read_source_meaning pred nl rho(locals++map(fun b=>denote rho(parameter_value b))bs)entry f p.
Proof.
 intro Run; induction f as[k es|id es body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb];
 intros pred nl locals p; cbn.
 - setoid_rewrite(abstract_parameter_arguments_meaning Run es locals); reflexivity.
 - setoid_rewrite(abstract_parameter_arguments_meaning Run es locals).
   setoid_rewrite(IH pred nl locals p); reflexivity.
 - setoid_rewrite(IHa pred nl locals); setoid_rewrite(IHb pred nl locals); reflexivity.
 - rewrite(IHa pred nl locals p),(IHb pred nl locals p); reflexivity.
 - split; intros[v H]; exists v; apply(IH pred nl(v::locals)p); exact H.
 - setoid_rewrite(abstract_parameter_read_meaning Run g locals).
   split; intros[v[Eval Branch]]; exists v; split; [exact Eval| |exact Eval|];
   destruct(Nat.eqb v 0); [apply IHb|apply IHa|apply IHb|apply IHa]; exact Branch.
Qed.

From HybridQCP Require Import MemoryFrame NLFootprintSupport SourceEntryWorldTransfer ParameterSourcePrecondition.
Theorem abstract_parameter_precondition_after_entry pred nl demand rho before bs entry addresses f logical :
 predicates_local pred ->nl_demand_sound nl demand ->parameters_run rho before bs entry addresses ->
 (forall x,In x(source_local_names(abstract_parameter_contract bs 0 f)) ->~In x(map parameter_name bs)) ->
 subperm logical(wperm before) ->
 read_source_meaning pred(supported_nl nl demand(wperm before))rho
   (map(fun b=>denote rho(parameter_value b))bs)before(abstract_parameter_contract bs 0 f)logical ->
 read_source_meaning pred nl rho(map(fun b=>denote rho(parameter_value b))bs)entry f logical.
Proof.
 intros Local Demand Run Locals Sub Pre.
 destruct(@source_precondition_after_parameters pred nl demand rho
   (map(fun b=>denote rho(parameter_value b))bs)before bs entry addresses
   (abstract_parameter_contract bs 0 f)logical Local Demand Run Locals Sub Pre)as[Entry _].
 apply(abstract_parameter_contract_meaning Run f pred nl [] logical); exact Entry.
Qed.
