From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions QuantifiedSupport
  ProductionBinders ElaborationClosure MixedAssertions.
Import ListNotations.
Set Implicit Arguments.

(* Close one shared fresh-symbol range around the WHOLE mixed formula.
   depth counts its existing inner binders; count fresh binders are inserted
   between those inner binders and the original outer environment. *)
Fixpoint abstract_value start depth t := match t with
  | Lit v=>QFree(Lit v)
  | Sym x=>if Nat.ltb x start then QFree(Sym x) else QBound(depth+(x-start))
  | Unary op a=>QUnary op(abstract_value start depth a)
  | Binary op a b=>QBinary op(abstract_value start depth a)(abstract_value start depth b) end.
Fixpoint abstract_qterm start count depth t := match t with
  | QFree t=>abstract_value start depth t
  | QBound i=>QBound(if Nat.ltb i depth then i else i+count)
  | QUnary op a=>QUnary op(abstract_qterm start count depth a)
  | QBinary op a b=>QBinary op(abstract_qterm start count depth a)(abstract_qterm start count depth b) end.
Definition abstract_atom start count depth a := match a with
  | QRelation R ts=>QRelation R(map(abstract_qterm start count depth)ts)
  | QData a T v=>QData(abstract_qterm start count depth a)T(option_map(abstract_qterm start count depth)v)
  | QPredicate id ts=>QPredicate id(map(abstract_qterm start count depth)ts) end.
Fixpoint abstract_formula start count depth f := match f with
  | QEmp=>QEmp | QAtom a=>QAtom(abstract_atom start count depth a)
  | QSep a b=>QSep(abstract_formula start count depth a)(abstract_formula start count depth b)
  | QOr a b=>QOr(abstract_formula start count depth a)(abstract_formula start count depth b)
  | QExists body=>QExists(abstract_formula start count(S depth)body)
  | QIf t a b=>QIf(abstract_qterm start count depth t)
      (abstract_formula start count depth a)(abstract_formula start count depth b) end.
Fixpoint abstract_mixed start count depth f := match f with
  | HPhi f=>HPhi(abstract_formula start count depth f)
  | HNL id ts f=>HNL id(map(abstract_qterm start count depth)ts)(abstract_formula start count depth f)
  | HSep a b=>HSep(abstract_mixed start count depth a)(abstract_mixed start count depth b)
  | HOr a b=>HOr(abstract_mixed start count depth a)(abstract_mixed start count depth b)
  | HExists body=>HExists(abstract_mixed start count(S depth)body)
  | HIf t a b=>HIf(abstract_qterm start count depth t)
      (abstract_mixed start count depth a)(abstract_mixed start count depth b) end.

Lemma inserted_bound_index (inner fresh outer:list nat) i :
  nth_error(inner++fresh++outer)(if Nat.ltb i(length inner)then i else i+length fresh)=nth_error(inner++outer)i.
Proof.
  destruct(Nat.ltb i(length inner))eqn:Lt.
  - apply Nat.ltb_lt in Lt; rewrite !nth_error_app1 by exact Lt; reflexivity.
  - apply Nat.ltb_ge in Lt; rewrite !nth_error_app2 by lia.
    replace(i+length fresh-length inner-length fresh)with(i-length inner)by lia; reflexivity.
Qed.
Lemma abstract_value_correct t : forall start rho inner fresh outer,
  below(start+length fresh)(term_vars t) ->
  eval_qterm rho(inner++fresh++outer)(abstract_value start(length inner)t)=
    Some(denote(env_valuation start rho fresh)t).
Proof.
  induction t as[v|x|op a IH|op a IHa b IHb]; intros start rho inner fresh outer Bound; cbn in Bound|-*.
  - reflexivity.
  - change(eval_qterm rho(inner++fresh++outer)(if Nat.ltb x start then QFree(Sym x) else QBound(length inner+(x-start)))=Some(env_valuation start rho fresh x)).
    unfold env_valuation; destruct(Nat.ltb x start)eqn:Lt; [reflexivity|].
    cbn; rewrite nth_error_app2 by lia.
    replace(length inner+(x-start)-length inner)with(x-start)by lia.
    apply Nat.ltb_ge in Lt; assert(x-start<length fresh)as Index by(specialize(Bound x(or_introl eq_refl)); lia).
    rewrite nth_error_app1 by exact Index; apply nth_error_nth'; exact Index.
  - rewrite(IH start rho inner fresh outer Bound); reflexivity.
  - apply below_app in Bound as[Ba Bb]; rewrite(IHa start rho inner fresh outer Ba),(IHb start rho inner fresh outer Bb); reflexivity.
Qed.
Lemma abstract_qterm_correct t : forall start rho inner fresh outer,
  below(start+length fresh)(qterm_vars t) ->
  eval_qterm rho(inner++fresh++outer)(abstract_qterm start(length fresh)(length inner)t)=
    eval_qterm(env_valuation start rho fresh)(inner++outer)t.
Proof.
  induction t as[t|i|op a IH|op a IHa b IHb]; intros start rho inner fresh outer Bound; cbn in Bound|-*.
  - apply abstract_value_correct,Bound.
  - apply inserted_bound_index.
  - rewrite(IH start rho inner fresh outer Bound); reflexivity.
  - apply below_app in Bound as[Ba Bb]; rewrite(IHa start rho inner fresh outer Ba),(IHb start rho inner fresh outer Bb); reflexivity.
Qed.
Lemma abstract_qterms_correct ts : forall start rho inner fresh outer,
  below(start+length fresh)(flat_map qterm_vars ts) ->
  eval_qterms rho(inner++fresh++outer)(map(abstract_qterm start(length fresh)(length inner))ts)=
    eval_qterms(env_valuation start rho fresh)(inner++outer)ts.
Proof.
  induction ts as[|t ts IH]; intros start rho inner fresh outer Bound; cbn; [reflexivity|].
  apply below_app in Bound as[Bt Bs]; rewrite(abstract_qterm_correct t start rho inner fresh outer Bt),(IH start rho inner fresh outer Bs); reflexivity.
Qed.
Lemma abstract_atom_correct a : forall start pred rho inner fresh outer m p,
  below(start+length fresh)(qatom_vars a) ->
  atom_meaning pred rho(inner++fresh++outer)(abstract_atom start(length fresh)(length inner)a)m p <->
    atom_meaning pred(env_valuation start rho fresh)(inner++outer)a m p.
Proof.
  destruct a as[R ts|a T[v|]|id ts]; intros start pred rho inner fresh outer m p Bound; cbn in Bound|-*.
  - rewrite(abstract_qterms_correct ts start rho inner fresh outer Bound); reflexivity.
  - apply below_app in Bound as[Ba Bv].
    rewrite(abstract_qterm_correct a start rho inner fresh outer Ba),(abstract_qterm_correct v start rho inner fresh outer Bv); reflexivity.
  - rewrite(abstract_qterm_correct a start rho inner fresh outer Bound); reflexivity.
  - rewrite(abstract_qterms_correct ts start rho inner fresh outer Bound); reflexivity.
Qed.
Theorem abstract_formula_correct f : forall start pred rho inner fresh outer m p,
  below(start+length fresh)(qformula_vars f) ->
  formula_meaning pred rho(inner++fresh++outer)(abstract_formula start(length fresh)(length inner)f)m p <->
    formula_meaning pred(env_valuation start rho fresh)(inner++outer)f m p.
Proof.
  induction f as[|a|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb]; intros start pred rho inner fresh outer m p Bound; cbn in Bound|-*.
  - reflexivity.
  - apply abstract_atom_correct,Bound.
  - apply below_app in Bound as[Ba Bb]; unfold sep.
    setoid_rewrite(IHa start pred rho inner fresh outer m); [|exact Ba].
    setoid_rewrite(IHb start pred rho inner fresh outer m); [reflexivity|exact Bb].
  - apply below_app in Bound as[Ba Bb]; unfold sl_or.
    rewrite(IHa start pred rho inner fresh outer m p Ba),(IHb start pred rho inner fresh outer m p Bb); reflexivity.
  - unfold sl_exists; split; intros[v H]; exists v;
      [apply(IH start pred rho(v::inner)fresh outer m p Bound)|apply(IH start pred rho(v::inner)fresh outer m p Bound)]; exact H.
  - apply below_app in Bound as[Bt Bound]; apply below_app in Bound as[Ba Bb].
    rewrite(abstract_qterm_correct t start rho inner fresh outer Bt).
    destruct(eval_qterm(env_valuation start rho fresh)(inner++outer)t)as[v|]; [destruct(Nat.eqb v 0)|];
      [apply IHb|apply IHa|reflexivity]; assumption.
Qed.
Theorem abstract_mixed_correct f : forall start pred nl rho inner fresh outer w p,
  below(start+length fresh)(hformula_vars f) ->
  mixed_meaning pred nl rho(inner++fresh++outer)w(abstract_mixed start(length fresh)(length inner)f)p <->
    mixed_meaning pred nl(env_valuation start rho fresh)(inner++outer)w f p.
Proof.
  induction f as[f|id ts f|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb];
    intros start pred nl rho inner fresh outer w p Bound; cbn in Bound|-*.
  - apply abstract_formula_correct,Bound.
  - apply below_app in Bound as[Bts Bf]; rewrite(abstract_qterms_correct ts start rho inner fresh outer Bts).
    destruct(eval_qterms(env_valuation start rho fresh)(inner++outer)ts); [rewrite(abstract_formula_correct f start pred rho inner fresh outer(wmem w)p Bf)|]; reflexivity.
  - apply below_app in Bound as[Ba Bb]; unfold sep.
    setoid_rewrite(IHa start pred nl rho inner fresh outer w); [|exact Ba].
    setoid_rewrite(IHb start pred nl rho inner fresh outer w); [reflexivity|exact Bb].
  - apply below_app in Bound as[Ba Bb]; rewrite(IHa start pred nl rho inner fresh outer w p Ba),(IHb start pred nl rho inner fresh outer w p Bb); reflexivity.
  - split; intros[v H]; exists v;
      [apply(IH start pred nl rho(v::inner)fresh outer w p Bound)|apply(IH start pred nl rho(v::inner)fresh outer w p Bound)]; exact H.
  - apply below_app in Bound as[Bt Bound]; apply below_app in Bound as[Ba Bb].
    rewrite(abstract_qterm_correct t start rho inner fresh outer Bt).
    destruct(eval_qterm(env_valuation start rho fresh)(inner++outer)t)as[v|]; [destruct(Nat.eqb v 0)|];
      [apply IHb|apply IHa|reflexivity]; assumption.
Qed.

Fixpoint bind_mixed_exists count f := match count with 0=>f | S count=>HExists(bind_mixed_exists count f)end.
Lemma bind_mixed_exists_elim count : forall pred nl rho outer f w p,
  mixed_meaning pred nl rho outer w(bind_mixed_exists count f)p ->
  exists fresh,length fresh=count /\ mixed_meaning pred nl rho(fresh++outer)w f p.
Proof.
  induction count as[|count IH]; intros pred nl rho outer f w p Meaning.
  - exists[]; auto.
  - destruct Meaning as[v Meaning]; destruct(IH pred nl rho(v::outer)f w p Meaning)as[fresh[Len M]].
    exists(fresh++[v]); split; [rewrite length_app; cbn; lia|rewrite <-app_assoc; exact M].
Qed.
Lemma bind_mixed_exists_intro fresh : forall pred nl rho outer f w p,
  mixed_meaning pred nl rho(fresh++outer)w f p ->
  mixed_meaning pred nl rho outer w(bind_mixed_exists(length fresh)f)p.
Proof.
  induction fresh using rev_ind; intros pred nl rho outer f w p Meaning.
  - exact Meaning.
  - rewrite length_app; cbn; rewrite Nat.add_1_r; exists x; apply IHfresh.
    rewrite <-app_assoc in Meaning; exact Meaning.
Qed.
Definition close_mixed start count f := bind_mixed_exists count(abstract_mixed start count 0 f).
Definition expanded_mixed_meaning pred nl rho start outer w f p :=
  exists rho',agrees_below start rho rho' /\mixed_meaning pred nl rho' outer w f p.
Theorem close_mixed_meaning pred nl rho start count outer w f p :
  below(start+count)(hformula_vars f) ->
  mixed_meaning pred nl rho outer w(close_mixed start count f)p <->
    expanded_mixed_meaning pred nl rho start outer w f p.
Proof.
  intro Bound; split.
  - intro M; destruct(@bind_mixed_exists_elim count pred nl rho outer(abstract_mixed start count 0 f)w p M)as[fresh[Len M']].
    exists(env_valuation start rho fresh); split; [apply env_valuation_agrees|].
    subst count; apply(@abstract_mixed_correct f start pred nl rho[]fresh outer w p Bound); exact M'.
  - intros[rho'[Agree M]]. set(fresh:=map rho'(seq start count)).
    assert(length fresh=count)as Len by(unfold fresh; rewrite length_map,length_seq; reflexivity).
    assert(mixed_meaning pred nl(env_valuation start rho fresh)outer w f p)as M'.
    { apply(@mixed_meaning_agree f pred nl(env_valuation start rho fresh)rho' outer w p); [|exact M].
      intros x Member; apply env_from_valuation; [exact Agree|apply Bound,Member]. }
    unfold close_mixed; rewrite <-Len at 1.
    apply bind_mixed_exists_intro; rewrite <-Len.
    apply(@abstract_mixed_correct f start pred nl rho[]fresh outer w p); [rewrite Len; exact Bound|exact M'].
Qed.

Lemma abstract_value_bounded t : forall start depth,
  below start(qterm_vars(abstract_value start depth t)).
Proof.
  induction t as[v|x|op a IH|op a IHa b IHb]; intros start depth; cbn.
  - intros z Member; contradiction.
  - change(below start(qterm_vars(if Nat.ltb x start then QFree(Sym x)else QBound(depth+(x-start))))).
    destruct(Nat.ltb x start)eqn:Lt; cbn; intros z Member; [|contradiction].
    destruct Member as[<-|[]]; apply Nat.ltb_lt,Lt.
  - apply IH.
  - apply below_app; split; [apply IHa|apply IHb].
Qed.
Lemma abstract_qterm_bounded t : forall start count depth,
  below start(qterm_vars(abstract_qterm start count depth t)).
Proof.
  induction t as[t|i|op a IH|op a IHa b IHb]; intros start count depth; cbn.
  - apply abstract_value_bounded.
  - intros z Member; contradiction.
  - apply IH.
  - apply below_app; split; [apply IHa|apply IHb].
Qed.
Lemma abstract_qterms_bounded ts start count depth :
  below start(flat_map qterm_vars(map(abstract_qterm start count depth)ts)).
Proof.
  induction ts; cbn; [intros z Member; contradiction|].
  apply below_app; split; [apply abstract_qterm_bounded|exact IHts].
Qed.
Lemma abstract_atom_bounded a start count depth : below start(qatom_vars(abstract_atom start count depth a)).
Proof.
  destruct a as[R ts|a T[v|]|id ts]; cbn;
    try apply abstract_qterms_bounded; try apply abstract_qterm_bounded.
  apply below_app; split; apply abstract_qterm_bounded.
Qed.
Lemma abstract_formula_bounded f : forall start count depth,
  below start(qformula_vars(abstract_formula start count depth f)).
Proof.
  induction f as[|a|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb]; intros start count depth; cbn.
  - intros z Member; contradiction.
  - apply abstract_atom_bounded.
  - apply below_app; split; [apply IHa|apply IHb].
  - apply below_app; split; [apply IHa|apply IHb].
  - apply IH.
  - apply below_app; split; [apply abstract_qterm_bounded|]. apply below_app; split; [apply IHa|apply IHb].
Qed.
Lemma abstract_mixed_bounded f : forall start count depth,
  below start(hformula_vars(abstract_mixed start count depth f)).
Proof.
  induction f as[f|id ts f|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb]; intros start count depth; cbn.
  - apply abstract_formula_bounded.
  - apply below_app; split; [apply abstract_qterms_bounded|apply abstract_formula_bounded].
  - apply below_app; split; [apply IHa|apply IHb].
  - apply below_app; split; [apply IHa|apply IHb].
  - apply IH.
  - apply below_app; split; [apply abstract_qterm_bounded|]. apply below_app; split; [apply IHa|apply IHb].
Qed.
Lemma bind_mixed_exists_vars count f : hformula_vars(bind_mixed_exists count f)=hformula_vars f.
Proof. induction count; cbn; assumption||reflexivity. Qed.
Theorem close_mixed_bounded start count f : below start(hformula_vars(close_mixed start count f)).
Proof. unfold close_mixed; rewrite bind_mixed_exists_vars; apply abstract_mixed_bounded. Qed.
