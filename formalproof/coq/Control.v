From Coq Require Import List Bool Arith.
Import ListNotations.
Set Implicit Arguments.

(* A semantic VC reference layer, not a claimed translation of the Typst CPS
   algorithm. Partial operations/guards explicitly distinguish faults from
   divergence. Opaque calls have a separately stated external contract. *)
Section Control.
Context {State : Type}.
Definition assertion := State -> Prop.
Definition entails (P Q : assertion) := forall s, P s -> Q s.
Record vc := VC { premise : assertion; target : assertion }.
Definition valid (v : vc) := entails (premise v) (target v).

Inductive command :=
| Skip
| Primitive (op : State -> option State)
| Seq (first second : command)
| Branch (guard : State -> option bool) (yes no : command)
| Loop (invariant : assertion) (guard : State -> option bool) (body : command)
| Call (op : State -> option State) (pre : assertion) (post : State -> State -> Prop).

Fixpoint wp (c : command) (Q : assertion) : assertion :=
  match c with
  | Skip => Q
  | Primitive op => fun s => match op s with Some t => Q t | None => False end
  | Seq c d => wp c (wp d Q)
  | Branch g c d => fun s => match g s with
      Some true => wp c Q s | Some false => wp d Q s | None => False end
  | Loop inv g body => inv
  | Call op P R => fun s => P s /\ forall t, R s t -> Q t
  end.

Fixpoint obligations (c : command) (Q : assertion) : list vc :=
  match c with
  | Skip | Primitive _ => []
  | Seq c d => obligations c (wp d Q) ++ obligations d Q
  | Branch g c d => obligations c Q ++ obligations d Q
  | Loop inv g body =>
      [VC inv (fun s => exists b, g s = Some b);
       VC (fun s => inv s /\ g s = Some true) (wp body inv);
       VC (fun s => inv s /\ g s = Some false) Q] ++ obligations body inv
  | Call _ _ _ => []
  end.

(* This is the exact trust contract for external calls; it is not an axiom
   about verification or symbolic execution. Recursive/internal calls need a
   separate modular linking proof. *)
Fixpoint contracts_ok (c : command) : Prop :=
  match c with
  | Seq c d | Branch _ c d => contracts_ok c /\ contracts_ok d
  | Loop _ _ c => contracts_ok c
  | Call op P R => forall s, P s -> exists t, op s = Some t /\ R s t
  | _ => True
  end.

(* None = fuel exhausted; Some None = fault; Some (Some s) = termination. *)
Fixpoint run (fuel : nat) (c : command) (s : State) : option (option State) :=
  match fuel with
  | O => None
  | S n => match c with
    | Skip => Some (Some s)
    | Primitive op | Call op _ _ => Some (op s)
    | Seq c d => match run n c s with
        Some (Some t) => run n d t | other => other end
    | Branch g c d => match g s with
        Some true => run n c s | Some false => run n d s | None => Some None end
    | Loop inv g body => match g s with
        None => Some None | Some false => Some (Some s)
        | Some true => match run n body s with
            Some (Some t) => run n (Loop inv g body) t | other => other end
        end
    end
  end.
Definition result_ok (Q : assertion) (r : option (option State)) :=
  match r with None => True | Some None => False | Some (Some t) => Q t end.

Theorem vcgen_sound fuel : forall c Q,
  contracts_ok c -> Forall valid (obligations c Q) ->
  forall s, wp c Q s -> result_ok Q (run fuel c s).
Proof.
  induction fuel as [|n IH]; intros c Q C V s W; [exact I|].
  destruct c as [|op|c d|g c d|Inv g body|op P R]; simpl in *.
  - exact W.
  - destruct (op s); exact W.
  - destruct C as [Cc Cd]. apply Forall_app in V as [Vc Vd].
    pose proof (IH c (wp d Q) Cc Vc s W) as Hc.
    destruct (run n c s) as [[t|]|] eqn:E; simpl in *; auto.
  - destruct C as [Cc Cd]. apply Forall_app in V as [Vc Vd].
    destruct (g s) as [[|]|]; simpl in *; [eapply IH|eapply IH|contradiction]; eauto.
  - inversion V as [|? ? Safe V1]; subst.
    inversion V1 as [|? ? Back V2]; subst.
    inversion V2 as [|? ? Exit Body]; subst.
    destruct (Safe s W) as [b E]. rewrite E. destruct b.
    + pose proof (IH body Inv C Body s (Back s (conj W E))) as B.
      destruct (run n body s) as [[t|]|] eqn:Eb; simpl in *; auto.
    + exact (Exit s (conj W E)).
  - destruct W as [Pre Post]. destruct (C s Pre) as [t [E Ht]].
    rewrite E; simpl; auto.
Qed.

Definition verification_conditions P c Q := VC P (wp c Q) :: obligations c Q.
Definition accepted (checker : vc -> bool) P c Q :=
  forallb checker (verification_conditions P c Q) = true.
Definition checker_sound (checker : vc -> bool) :=
  forall v, checker v = true -> valid v.

Theorem verify_sound checker P c Q :
  checker_sound checker -> contracts_ok c -> accepted checker P c Q ->
  forall s, P s -> forall fuel, result_ok Q (run fuel c s).
Proof.
  intros Sound Contracts Accepted s Pre fuel.
  assert (Forall valid (verification_conditions P c Q)) as V.
  { apply Forall_forall; intros v Hin; apply Sound.
    unfold accepted in Accepted; rewrite forallb_forall in Accepted; auto. }
  inversion V as [|? ? Entry Rest]; subst.
  apply vcgen_sound; auto. exact (Entry s Pre).
Qed.

Corollary verified_no_fault checker P c Q :
  checker_sound checker -> contracts_ok c -> accepted checker P c Q ->
  forall s, P s -> forall fuel, run fuel c s <> Some None.
Proof.
  intros H C A s Ps fuel E.
  pose proof (@verify_sound checker P c Q H C A s Ps fuel) as K.
  rewrite E in K; exact K.
Qed.
Corollary verified_postcondition checker P c Q :
  checker_sound checker -> contracts_ok c -> accepted checker P c Q ->
  forall s, P s -> forall fuel t, run fuel c s = Some (Some t) -> Q t.
Proof.
  intros H C A s Ps fuel t E.
  pose proof (@verify_sound checker P c Q H C A s Ps fuel) as K.
  rewrite E in K; exact K.
Qed.

(* Failed branch recovery is justified by a VC excluding the failed branch,
   rather than by ignoring that branch's execution. *)
Theorem branch_recovery_true g c d P Q s :
  entails P (fun s => g s = Some true) -> entails P (wp c Q) ->
  P s -> wp (Branch g c d) Q s.
Proof. intros G C H; simpl; rewrite (G s H); auto. Qed.

Theorem loop_recovery_zero Inv g body P Q :
  entails P (fun s => g s = Some false) -> entails P Q ->
  forall s, P s -> forall fuel, result_ok Q (run fuel (Loop Inv g body) s).
Proof.
  intros G Exit s H [|n]; simpl; [exact I|]. rewrite (G s H); exact (Exit s H).
Qed.

(* Adding a consumed pure target is sound AFTER proving it from the frozen
   antecedent. No truth of the target is assumed by the checker premise. *)
Theorem consume_pure_sound P G : valid (VC P G) ->
  entails P (fun s => P s /\ G s).
Proof. unfold valid, entails; simpl; auto. Qed.

(* Source and target VCs must share existential bindings. *)
Theorem consume_exists_sound {W : Type} (P : assertion) (F : W -> assertion)
  (witness : State -> W) :
  entails P (fun s => F (witness s) s) -> entails P (fun s => exists w, F w s).
Proof. intros H s Ps; exists (witness s); auto. Qed.

(* NL interpretation is a parameter, but its required preservation is exact. *)
Definition updater_sound {NL : Type} (meaning : NL -> assertion)
  (step : State -> State -> Prop) (update : NL -> State -> State -> NL) :=
  forall eta s t, meaning eta s -> step s t -> meaning (update eta s t) t.
Theorem update_preserves_meaning {NL : Type} meaning step update eta s t :
  @updater_sound NL meaning step update ->
  meaning eta s -> step s t -> meaning (update eta s t) t.
Proof. auto. Qed.
End Control.
