From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume
  ResourceProduction ProductionBinders ProductionBounds Expand Expressions MemoryFrame FreshCall ProgramExec DeclarationCPS FiniteExecution CallBounds.
Import ListNotations.
Set Implicit Arguments.

(* Function parameters are initialized fresh stack cells.  This is an entry
   operation before Require, not an NL-preserving command in a running body. *)
Record parameter_binding := ParameterBinding {
  parameter_name : nat; parameter_type : nat; parameter_value : term }.
Definition parameter_world w x T a v := written_world (allocated_world w x T a) a T v.
Definition parameter_state s b n := with_eta
  (with_gamma (produce_chunk s (Storage (Cell (Sym n) (parameter_type b) (Some (parameter_value b)))))
    (bind_gamma (gamma (freeze s)) (parameter_name b) (Sym n))) [].

Lemma parameter_write w x T a v : stack_fresh w a ->
  concrete_write (allocated_world w x T a) a T v (parameter_world w x T a v).
Proof.
  intros [Nonzero _]; apply Concrete_write with (old:=None).
  - right; reflexivity.
  - exact Nonzero.
  - cbn; unfold allocated_memory; destruct (Nat.eq_dec a a); congruence.
Qed.
Lemma parameter_finite w x T a v : stack_fresh w a -> finite_world w ->
  finite_world (parameter_world w x T a v).
Proof. intros Fresh Fin; eapply write_preserves_finiteness; [apply parameter_write,Fresh|apply declaration_keeps_finiteness,Fin]. Qed.
Lemma parameter_old_memory w x T a v : stack_fresh w a ->
  memory_agrees (wperm w) (wmem w) (wmem (parameter_world w x T a v)).
Proof.
  intros [_ [_ Fresh]] z Owned; cbn; unfold write,allocated_memory.
  destruct (Nat.eq_dec z a); [subst; contradiction|reflexivity].
Qed.
Lemma parameter_old_permission w x T a v : subperm (wperm w) (wperm (parameter_world w x T a v)).
Proof. intros z Owned; left; exact Owned. Qed.
Lemma parameter_local_frame F w x T a v : assertion_local F -> stack_fresh w a ->
  holds_in F w -> holds_in F (parameter_world w x T a v).
Proof.
  intros Local Fresh [p [Sub Meaning]]; exists p; split.
  - intros z Own; apply parameter_old_permission,Sub,Own.
  - eapply Local; [intros z Own; apply parameter_old_memory; [exact Fresh|apply Sub,Own]|exact Meaning].
Qed.
Lemma parameter_heap pred rho s w b n a po : predicates_local pred ->
  stack_fresh w a -> rho n=a -> heap_meaning pred rho (h(freeze s)) (wmem w) po ->
  subperm po(wperm w) ->
  heap_meaning pred rho(h(freeze(parameter_state s b n)))
    (wmem(parameter_world w(parameter_name b)(parameter_type b)a(denote rho(parameter_value b))))
    (union_perm(fun z=>z=a)po).
Proof.
  intros Local Fresh Addr Heap Sub; destruct Fresh as[Nonzero[Absent NotOwned]].
  exists(fun z=>z=a),po; split.
  - intros z -> Own; apply NotOwned,Sub,Own.
  - split; [intro z; reflexivity|]. split.
    + cbn; rewrite Addr; split; [exact Nonzero|]. split; [|intro z; reflexivity].
      cbn; unfold write; destruct(Nat.eq_dec a a); congruence.
    + eapply heap_local; [exact Local| |exact Heap].
      intros z Own; apply parameter_old_memory; [repeat split; assumption|apply Sub,Own].
Qed.
Theorem parameter_models pred nl rho s w b n a : predicates_local pred ->
  models pred nl rho s w -> stack_fresh w a -> rho n=a ->
  models pred nl rho(parameter_state s b n)
    (parameter_world w(parameter_name b)(parameter_type b)a(denote rho(parameter_value b))).
Proof.
  intros Local [[po[Sub Heap]][Opt[Env[Path NL]]]] Fresh Addr.
  apply reattach_updated_nl; [|constructor]. split.
  - exists(union_perm(fun z=>z=a)po); split.
    + intros z[->|Own]; [right; reflexivity|left; apply Sub,Own].
    + eapply parameter_heap; eauto.
  - split.
    + apply Forall_forall; intros r Member; apply Forall_forall with(x:=r)in Opt; [|exact Member].
      eapply parameter_local_frame; [apply resource_local,Local|exact Fresh|exact Opt].
    + split; [|exact Path]. change(env_matches rho(bind_gamma(gamma(freeze s))(parameter_name b)(Sym n))
        (bind_env(wenv w)(parameter_name b)a)).
      rewrite <- Addr; apply bind_gamma_matches,Env.
Qed.
Lemma parameter_wf s b n : heap_wf(freeze s) -> heap_wf(freeze(parameter_state s b n)).
Proof. exact(fun W=>W). Qed.
Lemma parameter_bounded s b n : bounded_state n s -> below n(term_vars(parameter_value b)) ->
  bounded_state(S n)(parameter_state s b n).
Proof.
  intros Bound Value; apply empty_eta_bounded,with_gamma_bounded.
  - apply produce_chunk_bounded; [exact(@below_mono n(S n)_(Nat.le_succ_diag_r n)Bound)|].
    cbn; intros z[<-|Member]; [lia|]. apply Value in Member; lia.
  - cbn; intros z[<-|Member]; [lia|].
    apply in_flat_map in Member as[[y t][Member Z]]. apply filter_In in Member as[Member Other].
    assert(z<n)by(apply(bound_gamma Bound),in_flat_map; exists(y,t); auto); lia.
Qed.

Fixpoint initialize_parameters s bs n : state := match bs with
  | []=>s | b::rest=>initialize_parameters(parameter_state s b n)rest(S n) end.
Definition parameter_vars bs := flat_map(fun b=>term_vars(parameter_value b))bs.
Inductive parameters_run (rho:valuation) : world -> list parameter_binding -> world -> list nat -> Prop :=
  | Parameters_nil w : parameters_run rho w [] w []
  | Parameters_cons w b bs a after addresses : stack_fresh w a ->
      parameters_run rho(parameter_world w(parameter_name b)(parameter_type b)a(denote rho(parameter_value b)))bs after addresses ->
      parameters_run rho w(b::bs)after(a::addresses).
Lemma parameters_run_agree rho rho' w bs after addresses : agree_on(parameter_vars bs)rho rho' ->
  parameters_run rho w bs after addresses -> parameters_run rho' w bs after addresses.
Proof.
  intros Agree Actual; induction Actual; [constructor|].
  assert(denote rho(parameter_value b)=denote rho'(parameter_value b))as Value.
  { apply term_agree; intros z Member; apply Agree,in_or_app; left; exact Member. }
  constructor; [exact H|]; rewrite <- Value; apply IHActual.
  intros z Member; apply Agree,in_or_app; right; exact Member.
Qed.
Lemma parameters_finite rho w bs after addresses : parameters_run rho w bs after addresses ->
  finite_world w -> finite_world after.
Proof. intro Actual; induction Actual; intro Fin; [exact Fin|apply IHActual; apply parameter_finite; assumption]. Qed.
Theorem parameters_progress rho w bs : finite_world w -> exists after addresses,parameters_run rho w bs after addresses.
Proof.
  revert w; induction bs as[|b bs IH]; intros w Fin; [exists w,[]; constructor|].
  destruct(finite_world_has_stack_address Fin)as[a Fresh].
  destruct(IH(parameter_world w(parameter_name b)(parameter_type b)a(denote rho(parameter_value b)))
    (parameter_finite (parameter_name b)(parameter_type b)(denote rho(parameter_value b))Fresh Fin))as[after[addresses Rest]].
  exists after,(a::addresses); constructor; assumption.
Qed.
Lemma parameters_permissions rho w bs after addresses : parameters_run rho w bs after addresses ->
  forall z,wperm after z <-> wperm w z \/ In z addresses.
Proof.
  intro Actual; induction Actual; intro z; [cbn; tauto|].
  rewrite IHActual; cbn; unfold union_perm; intuition congruence.
Qed.
Lemma parameters_fresh rho w bs after addresses : parameters_run rho w bs after addresses ->
  disjoint (fun z=>In z addresses)(wperm w) /\ NoDup addresses.
Proof.
  intro Actual; induction Actual as[w|w b bs a after addresses Fresh Rest [Separate Unique]].
  - split; [intros z Impossible; contradiction|constructor].
  - split.
    + intros z[Eq|Member]Owned; [subst z; exact(proj2(proj2 Fresh)Owned)|apply(Separate z Member); left; exact Owned].
    + constructor; [intro Member; apply(Separate a Member); right; reflexivity|exact Unique].
Qed.
Lemma parameters_memory rho w bs after addresses : parameters_run rho w bs after addresses ->
  memory_agrees(wperm w)(wmem w)(wmem after).
Proof.
  intro Actual; induction Actual; intros z Own; [reflexivity|].
  rewrite <- IHActual; [apply parameter_old_memory; assumption|left; exact Own].
Qed.

(* Each actual allocation choice determines a valuation of the fresh address
   symbols.  Existing symbolic values, including all argument values, survive. *)
Theorem initialize_parameters_sound pred nl rho s w bs n after addresses po :
  predicates_local pred -> models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s ->
  below n(parameter_vars bs) -> parameters_run rho w bs after addresses ->
  heap_meaning pred rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
  exists rho' pout, agrees_below n rho rho' /\
    models pred nl rho'(initialize_parameters s bs n)after /\
    heap_wf(freeze(initialize_parameters s bs n)) /\
    bounded_state(n+length bs)(initialize_parameters s bs n) /\
    heap_meaning pred rho'(h(freeze(initialize_parameters s bs n)))(wmem after)pout /\
    subperm pout(wperm after) /\ joins po(fun z=>In z addresses)pout.
Proof.
  revert rho s w n after addresses po; induction bs as[|b bs IH]; intros rho s w n after addresses po
    Local Model Wf Bound Vars Actual Heap Sub.
  - inversion Actual; subst. exists rho,po; cbn; split; [intros z Lt; reflexivity|].
    split; [exact Model|]. split; [exact Wf|]. split; [rewrite Nat.add_0_r; exact Bound|].
    split; [exact Heap|]. split; [exact Sub|]. intro z; cbn; tauto.
  - inversion Actual as[|w0 b0 bs0 a after0 addresses0 Fresh Rest]; subst.
    apply below_app in Vars as[Vb Vbs].
    set(rho1:=assign_symbol rho n a).
    assert(agrees_below n rho rho1)as A1 by apply fresh_return_agrees.
    assert(models pred nl rho1 s w)as M1.
    { apply fresh_preserves_full_snapshot; [apply below_no_self,Bound|exact Model]. }
    assert(rho1 n=a)as Addr by apply fresh_return_value.
    assert(denote rho(parameter_value b)=denote rho1(parameter_value b))as Value.
    { apply term_agree,bounded_agreement with(n:=n); assumption. }
    assert(heap_meaning pred rho1(h(freeze s))(wmem w)po)as H1.
    { apply(@heap_agree pred rho rho1(h(freeze s))(bounded_agreement(bound_h Bound)A1)); exact Heap. }
    assert(parameters_run rho1(parameter_world w(parameter_name b)(parameter_type b)a(denote rho1(parameter_value b)))
      bs after addresses0)as R1.
    { rewrite <- Value; eapply parameters_run_agree; [exact(bounded_agreement Vbs A1)|exact Rest]. }
    set(w1:=parameter_world w(parameter_name b)(parameter_type b)a(denote rho1(parameter_value b))).
    assert(subperm(union_perm(fun z=>z=a)po)(wperm w1))as Sub1.
    { intros z[->|Own]; [right; reflexivity|left; apply Sub,Own]. }
    destruct(IH rho1(parameter_state s b n)w1(S n)after addresses0(union_perm(fun z=>z=a)po)
      Local (@parameter_models pred nl rho1 s w b n a Local M1 Fresh Addr)(@parameter_wf s b n Wf)(@parameter_bounded s b n Bound Vb)
      (@below_mono n(S n)_(Nat.le_succ_diag_r n)Vbs)R1(@parameter_heap pred rho1 s w b n a po Local Fresh Addr H1 Sub)Sub1)
      as[rho2[pout[A2[M2[W2[B2[H2[S2 J2]]]]]]]].
    exists rho2,pout; split.
    + intros z Lt; transitivity(rho1 z); [apply A2; lia|apply A1,Lt].
    + split; [exact M2|]. split; [exact W2|]. split.
      * cbn; replace(n+S(length bs))with(S n+length bs)by lia; exact B2.
      * split; [exact H2|]. split; [exact S2|]. intro z; rewrite(J2 z); unfold union_perm; cbn; intuition congruence.
Qed.

Lemma parameter_local_read_reuses_store check s b n next :
  expand_expr check(parameter_state s b n)(ELocal(parameter_name b)(parameter_type b))next=
    Some(Expansion(parameter_value b)next[]).
Proof. unfold parameter_state; cbn; rewrite Nat.eqb_refl; unfold expand_load; cbn; rewrite !Nat.eqb_refl; reflexivity. Qed.
