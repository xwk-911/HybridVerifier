From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState QuantifiedAssertions
 BoundReadExpressions ReadSourceAssertions ParameterInitialization SourceEntryWorldTransfer.
From HybridQCP Require Import ParameterLocalRead ParameterContractAbstraction.
Import ListNotations.
Set Implicit Arguments.

(* This checks only consistency of formal-local reads. It neither forbids
   nonformal locals nor imposes a uniqueness condition on parameter names. *)
Fixpoint parameter_read_types bs e :bool :=match e with
 |BValue _=>true
 |BLocal x T=>match formal_parameter_index x bs with Some(_,U)=>Nat.eqb T U|None=>true end
 |BRead a _|BUnary _ a=>parameter_read_types bs a
 |BBinary _ a b=>parameter_read_types bs a && parameter_read_types bs b
 |BIf g a b=>parameter_read_types bs g && parameter_read_types bs a && parameter_read_types bs b end.
Fixpoint parameter_contract_types bs f :bool :=match f with
 |ReadAtom _ es=>forallb(parameter_read_types bs)es
 |ReadNL _ es body=>forallb(parameter_read_types bs)es && parameter_contract_types bs body
 |ReadSep a b|ReadOr a b=>parameter_contract_types bs a && parameter_contract_types bs b
 |ReadExists body=>parameter_contract_types bs body
 |ReadIf g a b=>parameter_read_types bs g && parameter_contract_types bs a && parameter_contract_types bs b end.
Lemma typed_parameter_read_locals bs e :parameter_read_types bs e=true ->
 forall depth x,In x(bound_local_names(abstract_parameter_read bs depth e)) ->~In x(map parameter_name bs).
Proof.
 induction e as[t|y T|a IH T|op a IH|op a IHa b IHb|g IHg a IHa b IHb]; cbn; intro Types; intros depth x Member.
 - contradiction.
 - destruct(formal_parameter_index y bs)as[[i U]|]eqn:Found.
   + apply Nat.eqb_eq in Types; subst U. destruct(Nat.eq_dec T T); [contradiction|congruence].
   + destruct Member as[Eq|False]; [subst x; apply formal_parameter_absent; exact Found|contradiction].
 - eapply IH; eassumption.
 - eapply IH; eassumption.
 - apply andb_true_iff in Types as[A B]; apply in_app_or in Member as[Member|Member];
   [eapply IHa|eapply IHb]; eassumption.
 - apply andb_true_iff in Types as[GA B]; apply andb_true_iff in GA as[G A].
   apply in_app_or in Member as[Member|Member]; [eapply IHg; eassumption|].
   apply in_app_or in Member as[Member|Member]; [eapply IHa|eapply IHb]; eassumption.
Qed.
Lemma typed_parameter_argument_locals bs es :forallb(parameter_read_types bs)es=true ->
 forall depth x,In x(argument_local_names(map(abstract_parameter_read bs depth)es)) ->~In x(map parameter_name bs).
Proof.
 intros Types depth x Member; unfold argument_local_names in Member.
 apply in_flat_map in Member as[e[Member Local]]. apply in_map_iff in Member as[original[Eq Member]]; subst e.
 eapply typed_parameter_read_locals; [|exact Local]. apply forallb_forall with(x:=original)in Types; assumption.
Qed.
Theorem typed_parameter_contract_locals bs f :parameter_contract_types bs f=true ->
 forall depth x,In x(source_local_names(abstract_parameter_contract bs depth f)) ->~In x(map parameter_name bs).
Proof.
 induction f as[k es|id es body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; cbn; intro Types; intros depth x Member.
 - eapply typed_parameter_argument_locals; eassumption.
 - apply andb_true_iff in Types as[A B]; apply in_app_or in Member as[Member|Member].
   + eapply typed_parameter_argument_locals; eassumption.
   + eapply IH; eassumption.
 - apply andb_true_iff in Types as[A B]; apply in_app_or in Member as[Member|Member]; [eapply IHa|eapply IHb]; eassumption.
 - apply andb_true_iff in Types as[A B]; apply in_app_or in Member as[Member|Member]; [eapply IHa|eapply IHb]; eassumption.
 - eapply IH; eassumption.
 - apply andb_true_iff in Types as[GA B]; apply andb_true_iff in GA as[G A].
   apply in_app_or in Member as[Member|Member]; [eapply typed_parameter_read_locals; eassumption|].
   apply in_app_or in Member as[Member|Member]; [eapply IHa|eapply IHb]; eassumption.
Qed.
