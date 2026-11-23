From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes
  QuantifiedAssertions QuantifiedSupport MixedAssertions MixedClosure.
Import ListNotations.
Set Implicit Arguments.

(* Relocate the entire fresh suffix; older symbols and bound indices stay put.
   This is a syntax theorem, independent of the predicate/NL interpretation. *)
Fixpoint relocate_value start offset t := match t with
| Lit v => Lit v
| Sym x => Sym (if x <? start then x else offset+x)
| Unary op a => Unary op (relocate_value start offset a)
| Binary op a b => Binary op (relocate_value start offset a) (relocate_value start offset b)
end.
Fixpoint relocate_qterm start offset t := match t with
| QFree t => QFree (relocate_value start offset t)
| QBound i => QBound i
| QUnary op a => QUnary op (relocate_qterm start offset a)
| QBinary op a b => QBinary op (relocate_qterm start offset a) (relocate_qterm start offset b)
end.
Definition relocate_atom start offset a := match a with
| QRelation R ts => QRelation R (map (relocate_qterm start offset) ts)
| QData a T v => QData (relocate_qterm start offset a) T (option_map (relocate_qterm start offset) v)
| QPredicate id ts => QPredicate id (map (relocate_qterm start offset) ts)
end.
Fixpoint relocate_formula start offset f := match f with
| QEmp => QEmp
| QAtom a => QAtom (relocate_atom start offset a)
| QSep a b => QSep (relocate_formula start offset a) (relocate_formula start offset b)
| QOr a b => QOr (relocate_formula start offset a) (relocate_formula start offset b)
| QExists body => QExists (relocate_formula start offset body)
| QIf t a b => QIf (relocate_qterm start offset t) (relocate_formula start offset a) (relocate_formula start offset b)
end.
Fixpoint relocate_mixed start offset f := match f with
| HPhi f => HPhi (relocate_formula start offset f)
| HNL id ts f => HNL id (map (relocate_qterm start offset) ts) (relocate_formula start offset f)
| HSep a b => HSep (relocate_mixed start offset a) (relocate_mixed start offset b)
| HOr a b => HOr (relocate_mixed start offset a) (relocate_mixed start offset b)
| HExists body => HExists (relocate_mixed start offset body)
| HIf t a b => HIf (relocate_qterm start offset t) (relocate_mixed start offset a) (relocate_mixed start offset b)
end.
Lemma abstract_relocated_value t : forall start offset depth,
  abstract_value (offset+start) depth (relocate_value start offset t)=abstract_value start depth t.
Proof.
  induction t as [v|x|op a IH|op a IHa b IHb]; intros start offset depth; cbn.
  - reflexivity.
  - change ((if (if x <? start then x else offset+x) <? offset+start
      then QFree (Sym (if x <? start then x else offset+x))
      else QBound (depth+((if x <? start then x else offset+x)-(offset+start)))) =
      (if x <? start then QFree (Sym x) else QBound (depth+(x-start)))).
    destruct (x <? start) eqn:E.
    + apply Nat.ltb_lt in E. assert (x <? offset+start = true) as F by (apply Nat.ltb_lt; lia).
      rewrite F; reflexivity.
    + apply Nat.ltb_ge in E. assert (offset+x <? offset+start = false) as F by (apply Nat.ltb_ge; lia).
      rewrite F. replace (offset+x-(offset+start)) with (x-start) by lia. reflexivity.
  - rewrite IH; reflexivity.
  - rewrite IHa, IHb; reflexivity.
Qed.
Lemma abstract_relocated_qterm t : forall start offset count depth,
  abstract_qterm (offset+start) count depth (relocate_qterm start offset t)=abstract_qterm start count depth t.
Proof.
  induction t; intros; cbn; try reflexivity;
    rewrite ?abstract_relocated_value, ?IHt, ?IHt1, ?IHt2; reflexivity.
Qed.
Lemma abstract_relocated_qterms ts start offset count depth :
  map (abstract_qterm (offset+start) count depth) (map (relocate_qterm start offset) ts)=
  map (abstract_qterm start count depth) ts.
Proof. induction ts; cbn; [reflexivity|rewrite abstract_relocated_qterm, IHts; reflexivity]. Qed.
Lemma abstract_relocated_atom a start offset count depth :
  abstract_atom (offset+start) count depth (relocate_atom start offset a)=abstract_atom start count depth a.
Proof.
  destruct a as [R ts|a T [v|]|id ts]; cbn;
    rewrite ?abstract_relocated_qterms, ?abstract_relocated_qterm; reflexivity.
Qed.
Lemma abstract_relocated_formula f : forall start offset count depth,
  abstract_formula (offset+start) count depth (relocate_formula start offset f)=abstract_formula start count depth f.
Proof.
  induction f; intros; cbn;
    rewrite ?abstract_relocated_atom, ?abstract_relocated_qterm, ?IHf, ?IHf1, ?IHf2; reflexivity.
Qed.
Theorem abstract_relocated_mixed f : forall start offset count depth,
  abstract_mixed (offset+start) count depth (relocate_mixed start offset f)=abstract_mixed start count depth f.
Proof.
  induction f; intros; cbn;
    rewrite ?abstract_relocated_formula, ?abstract_relocated_qterms,
      ?abstract_relocated_qterm, ?IHf, ?IHf1, ?IHf2; reflexivity.
Qed.
Theorem close_relocated_mixed start offset count f :
  close_mixed (offset+start) count (relocate_mixed start offset f)=close_mixed start count f.
Proof. unfold close_mixed; rewrite abstract_relocated_mixed; reflexivity. Qed.
Theorem relocated_closed_footprint pred nl rho env w p start offset count f :
  mixed_meaning pred nl rho env w (close_mixed (offset+start) count (relocate_mixed start offset f)) p <->
  mixed_meaning pred nl rho env w (close_mixed start count f) p.
Proof. rewrite close_relocated_mixed; reflexivity. Qed.
Theorem relocated_expanded_footprint pred nl rho env w p start offset count f :
  below (start+count) (hformula_vars f) ->
  below ((offset+start)+count) (hformula_vars (relocate_mixed start offset f)) ->
  expanded_mixed_meaning pred nl rho (offset+start) env w (relocate_mixed start offset f) p <->
  expanded_mixed_meaning pred nl rho start env w f p.
Proof.
  intros Original Shifted.
  rewrite <- (close_mixed_meaning pred nl rho (offset+start) count env w _ p Shifted).
  rewrite <- (close_mixed_meaning pred nl rho start count env w f p Original).
  apply relocated_closed_footprint.
Qed.

(* The old parameter Sym 0 and inner QBound 0 are not fresh symbols. *)
Definition relocation_binder_example := HExists
  (HSep (HPhi (QAtom (QData (QFree (Sym 1)) 0 (Some (QBound 0)))))
    (HNL 0 [QFree (Sym 0); QFree (Sym 2)] QEmp)).
Example relocation_preserves_inner_and_parameter :
  relocate_mixed 1 8 relocation_binder_example = HExists
  (HSep (HPhi (QAtom (QData (QFree (Sym 9)) 0 (Some (QBound 0)))))
    (HNL 0 [QFree (Sym 0); QFree (Sym 10)] QEmp)).
Proof. reflexivity. Qed.
Example relocation_nested_closure :
  close_mixed 9 2 (relocate_mixed 1 8 relocation_binder_example)=
  close_mixed 1 2 relocation_binder_example.
Proof. exact (close_relocated_mixed 1 8 2 relocation_binder_example). Qed.
Example changing_origin_without_relocation_is_wrong :
  close_mixed 9 2 relocation_binder_example <> close_mixed 1 2 relocation_binder_example.
Proof. discriminate. Qed.
