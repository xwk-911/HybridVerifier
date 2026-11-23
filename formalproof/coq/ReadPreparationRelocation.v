From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes
 QuantifiedAssertions QuantifiedSupport BoundReadExpressions ReadArguments
 ReadBindingPreparation ReadSourceAssertions ReadSourcePreparation FreshSymbolRelocation.
Import ListNotations.
Set Implicit Arguments.

Fixpoint relocate_bound start offset e := match e with
| BValue t => BValue (relocate_qterm start offset t)
| BLocal x T => BLocal x T
| BRead a T => BRead (relocate_bound start offset a) T
| BUnary op a => BUnary op (relocate_bound start offset a)
| BBinary op a b => BBinary op (relocate_bound start offset a) (relocate_bound start offset b)
| BIf g a b => BIf (relocate_bound start offset g) (relocate_bound start offset a) (relocate_bound start offset b)
end.
Fixpoint relocate_source start offset f := match f with
| ReadAtom k args => ReadAtom k (map (relocate_bound start offset) args)
| ReadNL id args body => ReadNL id (map (relocate_bound start offset) args) (relocate_source start offset body)
| ReadSep a b => ReadSep (relocate_source start offset a) (relocate_source start offset b)
| ReadOr a b => ReadOr (relocate_source start offset a) (relocate_source start offset b)
| ReadExists body => ReadExists (relocate_source start offset body)
| ReadIf g a b => ReadIf (relocate_bound start offset g) (relocate_source start offset a) (relocate_source start offset b)
end.
Lemma resolve_relocated_term t : forall env start offset,
 resolve_term (map (relocate_value start offset) env) (relocate_qterm start offset t)=
 option_map (relocate_value start offset) (resolve_term env t).
Proof.
 induction t as[t|i|op a IH|op a IHa b IHb]; intros; cbn.
 - reflexivity.
 - apply nth_error_map.
 - rewrite IH; destruct (resolve_term env a); reflexivity.
 - rewrite IHa, IHb; destruct (resolve_term env a), (resolve_term env b); reflexivity.
Qed.
Lemma prepare_relocated_bound e : forall env start offset,
 prepare_bound_read (map (relocate_value start offset) env) (relocate_bound start offset e)=
 option_map (relocate_bound start offset) (prepare_bound_read env e).
Proof.
 induction e as[t|x T|a IH T|op a IH|op a IHa b IHb|g IHg a IHa b IHb]; intros; cbn.
 - rewrite resolve_relocated_term; destruct (resolve_term env t); reflexivity.
 - reflexivity.
 - rewrite IH; destruct (prepare_bound_read env a); reflexivity.
 - rewrite IH; destruct (prepare_bound_read env a); reflexivity.
 - rewrite IHa, IHb; destruct (prepare_bound_read env a), (prepare_bound_read env b); reflexivity.
 - rewrite IHg, IHa, IHb; destruct (prepare_bound_read env g), (prepare_bound_read env a), (prepare_bound_read env b); reflexivity.
Qed.
Lemma prepare_relocated_arguments es : forall env start offset,
 prepare_read_arguments (map (relocate_value start offset) env) (map (relocate_bound start offset) es)=
 option_map (map (relocate_bound start offset)) (prepare_read_arguments env es).
Proof.
 induction es as[|e es IH]; intros; cbn; [reflexivity|].
 rewrite prepare_relocated_bound, IH; destruct (prepare_bound_read env e), (prepare_read_arguments env es); reflexivity.
Qed.
Theorem prepare_relocated_source f : forall env start offset n out next,
 start<=n -> prepare_read_source env f n=Some(out,next) ->
 prepare_read_source (map (relocate_value start offset) env) (relocate_source start offset f) (offset+n)=
 Some(relocate_source start offset out,offset+next).
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb];
 intros env start offset n out next Le Run; cbn in Run|-*.
 - rewrite prepare_relocated_arguments; destruct (prepare_read_arguments env args); inversion Run; reflexivity.
 - rewrite prepare_relocated_arguments; destruct (prepare_read_arguments env args) as[aa|]eqn:A; [|discriminate].
   destruct (prepare_read_source env body n) as[[b nb]|]eqn:B; inversion Run; subst out next.
   rewrite (IH env start offset n b nb Le B); reflexivity.
 - destruct (prepare_read_source env a n) as[[fa na]|]eqn:A; [|discriminate].
   destruct (prepare_read_source env b na) as[[fb nb]|]eqn:B; inversion Run; subst out next.
   rewrite (IHa env start offset n fa na Le A).
   rewrite (IHb env start offset na fb nb); [reflexivity|pose proof (prepare_read_source_monotone a env n A); lia|exact B].
 - destruct (prepare_read_source env a n) as[[fa na]|]eqn:A; [|discriminate].
   destruct (prepare_read_source env b na) as[[fb nb]|]eqn:B; inversion Run; subst out next.
   rewrite (IHa env start offset n fa na Le A).
   rewrite (IHb env start offset na fb nb); [reflexivity|pose proof (prepare_read_source_monotone a env n A); lia|exact B].
 - specialize (IH (Sym n::env) start offset (S n) out next ltac:(lia) Run).
   change (prepare_read_source
     (Sym (if n <? start then n else offset+n)::map (relocate_value start offset) env)
     (relocate_source start offset body) (offset+S n)=
     Some(relocate_source start offset out,offset+next)) in IH.
   assert (n <? start=false) as E by (apply Nat.ltb_ge; lia).
   rewrite E in IH. replace (offset+S n) with (S(offset+n)) in IH by lia. exact IH.
 - rewrite prepare_relocated_bound; destruct (prepare_bound_read env g) as[gg|]eqn:G; [|discriminate].
   destruct (prepare_read_source env a n) as[[fa na]|]eqn:A; [|discriminate].
   destruct (prepare_read_source env b na) as[[fb nb]|]eqn:B; inversion Run; subst out next.
   rewrite (IHa env start offset n fa na Le A).
   rewrite (IHb env start offset na fb nb); [reflexivity|pose proof (prepare_read_source_monotone a env n A); lia|exact B].
Qed.
Lemma relocate_old_value t : forall start offset,
 below start (term_vars t) -> relocate_value start offset t=t.
Proof.
 induction t as[v|x|op a IH|op a IHa b IHb]; intros start offset Bound; cbn in Bound|-*.
 - reflexivity.
 - change (Sym (if x <? start then x else offset+x)=Sym x).
   assert (x <? start=true) as E by (apply Nat.ltb_lt; apply Bound; left; reflexivity).
   rewrite E; reflexivity.
 - rewrite IH by exact Bound; reflexivity.
 - apply below_app in Bound as[A B]; rewrite IHa, IHb by assumption; reflexivity.
Qed.
Lemma relocate_old_qterm t : forall start offset,
 below start (qterm_vars t) -> relocate_qterm start offset t=t.
Proof.
 induction t as[t|i|op a IH|op a IHa b IHb]; intros start offset Bound; cbn in Bound|-*.
 - rewrite relocate_old_value by exact Bound; reflexivity.
 - reflexivity.
 - rewrite IH by exact Bound; reflexivity.
 - apply below_app in Bound as[A B]; rewrite IHa, IHb by assumption; reflexivity.
Qed.
Lemma relocate_old_bound e : forall start offset,
 below start (bound_expr_vars e) -> relocate_bound start offset e=e.
Proof.
 induction e as[t|x T|a IH T|op a IH|op a IHa b IHb|g IHg a IHa b IHb]; intros start offset Bound; cbn in Bound|-*.
 - rewrite relocate_old_qterm by exact Bound; reflexivity.
 - reflexivity.
 - rewrite IH by exact Bound; reflexivity.
 - rewrite IH by exact Bound; reflexivity.
 - apply below_app in Bound as[A B]; rewrite IHa, IHb by assumption; reflexivity.
 - apply below_app in Bound as[G Rest]; apply below_app in Rest as[A B].
   rewrite IHg, IHa, IHb by assumption; reflexivity.
Qed.
Lemma relocate_old_arguments es start offset :
 below start (arguments_vars es) -> map (relocate_bound start offset) es=es.
Proof.
 induction es as[|e es IH]; cbn; intro Bound; [reflexivity|].
 apply below_app in Bound as[A B]; rewrite relocate_old_bound, IH by assumption; reflexivity.
Qed.
Lemma relocate_old_environment env start offset :
 below start (terms_vars env) -> map (relocate_value start offset) env=env.
Proof.
 induction env as[|t env IH]; cbn; intro Bound; [reflexivity|].
 apply below_app in Bound as[A B]; rewrite relocate_old_value, IH by assumption; reflexivity.
Qed.
Lemma relocate_old_source f : forall start offset,
 below start (read_formula_vars f) -> relocate_source start offset f=f.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb];
 intros start offset Bound; cbn in Bound|-*.
 - rewrite relocate_old_arguments by exact Bound; reflexivity.
 - apply below_app in Bound as[A B]; rewrite relocate_old_arguments, IH by assumption; reflexivity.
 - apply below_app in Bound as[A B]; rewrite IHa, IHb by assumption; reflexivity.
 - apply below_app in Bound as[A B]; rewrite IHa, IHb by assumption; reflexivity.
 - rewrite IH by exact Bound; reflexivity.
 - apply below_app in Bound as[G Rest]; apply below_app in Rest as[A B].
   rewrite relocate_old_bound, IHa, IHb by assumption; reflexivity.
Qed.
Theorem prepare_source_shift_origin env f start offset out next :
 below start (terms_vars env) -> below start (read_formula_vars f) ->
 prepare_read_source env f start=Some(out,next) ->
 prepare_read_source env f (offset+start)=Some(relocate_source start offset out,offset+next).
Proof.
 intros Env Vars Run.
 pose proof (@prepare_relocated_source f env start offset start out next (Nat.le_refl start) Run) as Shift.
 rewrite relocate_old_environment, relocate_old_source in Shift by assumption. exact Shift.
Qed.
Theorem prepare_source_shift_count env f start offset out next :
 below start (terms_vars env) -> below start (read_formula_vars f) ->
 prepare_read_source env f start=Some(out,next) ->
 exists shifted, prepare_read_source env f (offset+start)=Some(shifted,offset+next) /\
   shifted=relocate_source start offset out /\
   (offset+next)-(offset+start)=next-start.
Proof.
 intros Env Vars Run; exists (relocate_source start offset out); split.
 - apply prepare_source_shift_origin; assumption.
 - split; [reflexivity|lia].
Qed.
