From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions QuantifiedSupport ProductionBinders
 BoundReadExpressions ReadArguments MixedAssertions ReadSourceAssertions.
Import ListNotations.
Set Implicit Arguments.
Lemma value_arguments_meaning ts :forall rho env w values,
 arguments_evaluate rho env w(map BValue ts)values <->eval_qterms rho env ts=Some values.
Proof.
 induction ts as[|t ts IH]; intros rho env w values; destruct values as[|v vs]; cbn.
 - split; intro H; constructor.
 - split; intro H; inversion H.
 - split; [intro H; inversion H|]. destruct(eval_qterm rho env t); [destruct(eval_qterms rho env ts)|]; discriminate.
 - split.
   + intro H; inversion H as[|a b aa bb Head Tail]; subst; inversion Head; subst.
     match goal with E:eval_qterm _ _ _=Some _|-_=>rewrite E end.
     rewrite(proj1(IH rho env w vs)Tail); reflexivity.
   + destruct(eval_qterm rho env t)as[x|]eqn:T; [|discriminate]; destruct(eval_qterms rho env ts)as[xs|]eqn:Ts; [|discriminate].
     intro H; inversion H; subst; constructor; [constructor; exact T|apply IH,Ts].
Qed.
Lemma value_atom_meaning pred nl rho env w kind ts p :read_source_meaning pred nl rho env w(ReadAtom kind(map BValue ts))p <->
 match eval_qterms rho env ts with Some values=>read_atom_meaning pred kind values w p|None=>False end.
Proof.
 cbn[read_source_meaning]; setoid_rewrite value_arguments_meaning.
 destruct(eval_qterms rho env ts)as[values|]; split; [intros[v[E H]]; inversion E; subst; exact H|intro H; exists values; auto|intros[v[E H]]; discriminate|contradiction].
Qed.
Lemma value_nl_meaning pred nl rho env w id ts body p :read_source_meaning pred nl rho env w(ReadNL id(map BValue ts)body)p <->
 match eval_qterms rho env ts with Some values=>nl id values w /\read_source_meaning pred nl rho env w body p|None=>False end.
Proof.
 cbn[read_source_meaning]; setoid_rewrite value_arguments_meaning.
 destruct(eval_qterms rho env ts)as[values|]; split; [intros[v[E H]]; inversion E; subst; exact H|intro H; exists values; auto|intros[v[E H]]; discriminate|contradiction].
Qed.
Lemma value_if_meaning pred nl rho env w t a b p :read_source_meaning pred nl rho env w(ReadIf(BValue t)a b)p <->
 match eval_qterm rho env t with Some value=>if Nat.eqb value 0 then read_source_meaning pred nl rho env w b p else read_source_meaning pred nl rho env w a p|None=>False end.
Proof.
 cbn[read_source_meaning]; destruct(eval_qterm rho env t)as[value|]eqn:T; split.
 - intros[v[Eval Body]]; inversion Eval; subst; match goal with E:eval_qterm _ _ _=Some _|-_=>rewrite T in E; inversion E; subst end; exact Body.
 - intro Body; exists value; split; [constructor; exact T|exact Body].
 - intros[v[Eval Body]]; inversion Eval; subst; congruence.
 - contradiction.
Qed.
Definition embed_read_atom a :=match a with
 |QRelation R args=>ReadAtom(ReadPure R)(map BValue args)
 |QData a T(Some v)=>ReadAtom(ReadData T)[BValue a;BValue v]
 |QData a T None=>ReadAtom(ReadUndef T)[BValue a]
 |QPredicate id args=>ReadAtom(ReadPredicate id)(map BValue args)end.
Lemma embed_read_atom_meaning a pred nl rho env w p :
 read_source_meaning pred nl rho env w(embed_read_atom a)p <->atom_meaning pred rho env a(wmem w)p.
Proof.
 destruct a as[R args|a T[v|]|id args]; cbn[embed_read_atom].
 - rewrite value_atom_meaning; cbn[atom_meaning]; destruct(eval_qterms rho env args); reflexivity.
 - change(read_source_meaning pred nl rho env w(ReadAtom(ReadData T)(map BValue[a;v]))p<->atom_meaning pred rho env(QData a T(Some v))(wmem w)p).
   rewrite value_atom_meaning; cbn[eval_qterms atom_meaning].
   destruct(eval_qterm rho env a); destruct(eval_qterm rho env v); reflexivity.
 - change(read_source_meaning pred nl rho env w(ReadAtom(ReadUndef T)(map BValue[a]))p<->atom_meaning pred rho env(QData a T None)(wmem w)p).
   rewrite value_atom_meaning; cbn[eval_qterms atom_meaning]; destruct(eval_qterm rho env a); reflexivity.
 - rewrite value_atom_meaning; cbn[atom_meaning]; destruct(eval_qterms rho env args); reflexivity.
Qed.
Fixpoint embed_read_formal f :=match f with
 |QEmp=>ReadAtom ReadEmp[] |QAtom a=>embed_read_atom a
 |QSep a b=>ReadSep(embed_read_formal a)(embed_read_formal b)
 |QOr a b=>ReadOr(embed_read_formal a)(embed_read_formal b)
 |QExists body=>ReadExists(embed_read_formal body)
 |QIf t a b=>ReadIf(BValue t)(embed_read_formal a)(embed_read_formal b)end.
Theorem embed_read_formal_meaning f :forall pred nl rho env w p,
 read_source_meaning pred nl rho env w(embed_read_formal f)p <->formula_meaning pred rho env f(wmem w)p.
Proof.
 induction f as[|a|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb]; intros pred nl rho env w p; cbn[embed_read_formal].
 - change(read_source_meaning pred nl rho env w(ReadAtom ReadEmp(map BValue[]))p<->empty p).
   rewrite value_atom_meaning; cbn; tauto.
 - apply embed_read_atom_meaning.
 - cbn[read_source_meaning formula_meaning]; unfold sep; setoid_rewrite IHa; setoid_rewrite IHb; reflexivity.
 - cbn[read_source_meaning formula_meaning]; rewrite IHa,IHb; reflexivity.
 - cbn[read_source_meaning formula_meaning]; setoid_rewrite IH; reflexivity.
 - rewrite value_if_meaning; cbn[formula_meaning]; destruct(eval_qterm rho env t)as[v|]; [destruct(Nat.eqb v 0); [apply IHb|apply IHa]|reflexivity].
Qed.
Fixpoint embed_read_mixed f :=match f with
 |HPhi f=>embed_read_formal f |HNL id args f=>ReadNL id(map BValue args)(embed_read_formal f)
 |HSep a b=>ReadSep(embed_read_mixed a)(embed_read_mixed b)
 |HOr a b=>ReadOr(embed_read_mixed a)(embed_read_mixed b)
 |HExists body=>ReadExists(embed_read_mixed body)
 |HIf t a b=>ReadIf(BValue t)(embed_read_mixed a)(embed_read_mixed b)end.
Theorem embed_read_mixed_meaning f :forall pred nl rho env w p,
 read_source_meaning pred nl rho env w(embed_read_mixed f)p <->mixed_meaning pred nl rho env w f p.
Proof.
 induction f as[f|id args f|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb]; intros pred nl rho env w p; cbn[embed_read_mixed].
 - apply embed_read_formal_meaning.
 - rewrite value_nl_meaning; cbn[mixed_meaning]; destruct(eval_qterms rho env args); [rewrite embed_read_formal_meaning|]; reflexivity.
 - cbn[read_source_meaning mixed_meaning]; unfold sep; setoid_rewrite IHa; setoid_rewrite IHb; reflexivity.
 - cbn[read_source_meaning mixed_meaning]; rewrite IHa,IHb; reflexivity.
 - cbn[read_source_meaning mixed_meaning]; setoid_rewrite IH; reflexivity.
 - rewrite value_if_meaning; cbn[mixed_meaning]; destruct(eval_qterm rho env t)as[v|]; [destruct(Nat.eqb v 0); [apply IHb|apply IHa]|reflexivity].
Qed.
