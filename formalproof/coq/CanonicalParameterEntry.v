From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedSupport ProductionBinders ParameterInitialization
 CallParameterBinding ParameterCleanupEntry ElaborationClosure ReadSeedParameters ParameterLocalRead ParameterContractAbstraction BoundReadExpressions ReadSourceAssertions CheckedParameterFunction.
Import ListNotations.
Set Implicit Arguments.
Fixpoint canonical_call_parameters(formals:list(nat*nat))origin :=match formals with
 |[]=>[]|(x,T)::rest=>ParameterBinding x T(Sym origin)::canonical_call_parameters rest(S origin)end.
Lemma canonical_parameters_signature formals origin :
 map(fun b=>(parameter_name b,parameter_type b))(canonical_call_parameters formals origin)=formals.
Proof. revert origin; induction formals as[|[x T]rest IH]; intro origin; cbn; [reflexivity|f_equal; apply IH]. Qed.
Lemma canonical_parameters_values formals origin :
 map parameter_value(canonical_call_parameters formals origin)=fresh_read_parameters origin(length formals).
Proof. revert origin; induction formals as[|[x T]rest IH]; intro origin; cbn; [reflexivity|f_equal; apply IH]. Qed.
Lemma canonical_parameters_bounded formals origin :
 below(origin+length formals)(parameter_vars(canonical_call_parameters formals origin)).
Proof.
 rewrite <-parameter_argument_variables,canonical_parameters_values; apply fresh_read_parameters_bounded.
Qed.
Definition parameter_bindings_agree rho rho' bs bs' :=Forall2(fun b b'=>
 parameter_name b=parameter_name b' /\parameter_type b=parameter_type b' /\denote rho(parameter_value b)=denote rho'(parameter_value b'))bs bs'.
Lemma parameters_run_bindings_agree rho rho' bs bs' :parameter_bindings_agree rho rho' bs bs' ->
 forall before after addresses,parameters_run rho before bs after addresses ->parameters_run rho' before bs' after addresses.
Proof.
 intro Bindings; induction Bindings as[|b b' bs bs' [Name[TypeEqual Value]]Rest IH]; intros before after addresses Run; inversion Run; subst.
 - constructor.
 - constructor; [assumption|]. rewrite <-Name,<-TypeEqual,<-Value; apply IH; assumption.
Qed.
Lemma bindings_agree_from_signature rho rho' bs bs' :
 map(fun b=>(parameter_name b,parameter_type b))bs=map(fun b=>(parameter_name b,parameter_type b))bs' ->
 terms_denote rho(map parameter_value bs)=terms_denote rho'(map parameter_value bs') ->parameter_bindings_agree rho rho' bs bs'.
Proof.
 revert bs'; induction bs as[|b bs IH]; intros[|b' bs']Signature Values; cbn in Signature,Values; try discriminate; [constructor|].
 injection Signature as Name TypeEqual Tail; injection Values as Value Rest; constructor; [auto|eapply IH; eassumption].
Qed.
Lemma parameter_slots_signature bs bs' addresses :
 map(fun b=>(parameter_name b,parameter_type b))bs=map(fun b=>(parameter_name b,parameter_type b))bs' ->
 initialized_parameter_slots bs addresses=initialized_parameter_slots bs' addresses.
Proof.
 intro Signature; apply(f_equal(map snd))in Signature; rewrite !map_map in Signature; change(map parameter_type bs=map parameter_type bs')in Signature.
 unfold initialized_parameter_slots; rewrite Signature; reflexivity.
Qed.
Theorem canonical_actual_parameter_entry rho formals values actual origin before entry addresses :
 bind_call_parameters formals values=Some actual ->parameters_run rho before actual entry addresses ->
 exists rho',agrees_below origin rho rho' /\
 terms_denote rho'(map parameter_value(canonical_call_parameters formals origin))=values /\
 parameters_run rho' before(canonical_call_parameters formals origin)entry addresses /\
 initialized_parameter_slots(canonical_call_parameters formals origin)addresses=initialized_parameter_slots actual addresses.
Proof.
 intros Bound Actual.
 assert(length formals=length values)as Length by(apply bind_call_parameters_exists; exists actual; exact Bound).
 set(rho':=env_valuation origin rho values).
 assert(terms_denote rho'(map parameter_value(canonical_call_parameters formals origin))=values)as Values.
 { rewrite canonical_parameters_values,Length; apply fresh_read_parameters_realize. }
 exists rho'; split; [apply env_valuation_agrees|]. split; [exact Values|]. split.
 - eapply parameters_run_bindings_agree; [|exact Actual]. apply bindings_agree_from_signature.
   + rewrite canonical_parameters_signature; apply bind_call_parameters_signature in Bound; exact Bound.
   + rewrite Values; exact(@bind_call_parameters_denote formals values actual rho Bound).
 - apply parameter_slots_signature; rewrite canonical_parameters_signature; symmetry; eapply bind_call_parameters_signature; exact Bound.
Qed.
Lemma parameter_index_signature bs bs' :
 map(fun b=>(parameter_name b,parameter_type b))bs=map(fun b=>(parameter_name b,parameter_type b))bs' ->
 forall x,formal_parameter_index x bs=formal_parameter_index x bs'.
Proof.
 revert bs'; induction bs as[|b bs IH]; intros[|b' bs']Signature x; cbn in Signature|-*; try discriminate; [reflexivity|].
 injection Signature as Name TypeEqual Tail; rewrite(IH bs' Tail x),Name,TypeEqual; reflexivity.
Qed.
Lemma abstract_read_signature bs bs' e :
 map(fun b=>(parameter_name b,parameter_type b))bs=map(fun b=>(parameter_name b,parameter_type b))bs' ->
 forall depth,abstract_parameter_read bs depth e=abstract_parameter_read bs' depth e.
Proof.
 intro Signature; induction e as[t|x T|a IH T|op a IH|op a IHa b IHb|g IHg a IHa b IHb]; intro depth; cbn;
 try(rewrite ?IH,?IHa,?IHb,?IHg; reflexivity).
 rewrite(@parameter_index_signature bs bs' Signature x); reflexivity.
Qed.
Lemma abstract_contract_signature bs bs' f :
 map(fun b=>(parameter_name b,parameter_type b))bs=map(fun b=>(parameter_name b,parameter_type b))bs' ->
 forall depth,abstract_parameter_contract bs depth f=abstract_parameter_contract bs' depth f.
Proof.
 intro Signature.
 assert(forall es depth,map(abstract_parameter_read bs depth)es=map(abstract_parameter_read bs' depth)es)as Args.
 { intros es depth; apply map_ext; intro e; apply abstract_read_signature,Signature. }
 induction f as[k es|id es body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intro depth; cbn;
 rewrite ?Args,?IH,?IHa,?IHb; try reflexivity.
 rewrite(@abstract_read_signature bs bs' g Signature depth); reflexivity.
Qed.
