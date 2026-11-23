From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume
  ResourceProduction ProductionBinders ProductionBounds Expand Expressions MemoryFrame FreshCall ProgramExec DeclarationCPS FiniteExecution CallBounds.
Import ListNotations.
Set Implicit Arguments.

From HybridQCP Require Import ParameterInitialization ParameterVerify ParameterCleanupEntry ParameterCleanupCPS.
From HybridQCP Require Import BoundExpression.
Fixpoint symbolic_parameter_slots(bs:list parameter_binding)n :list(term*nat) :=match bs with
 |[]=>[]|b::rest=>(Sym n,parameter_type b)::symbolic_parameter_slots rest(S n)end.
Lemma symbolic_parameter_slots_bounded bs :forall n,below(n+length bs)(cleanup_slot_vars(symbolic_parameter_slots bs n)).
Proof.
 induction bs as[|b rest IH]; intros n z Member; [contradiction|].
 change(n=z \/In z(cleanup_slot_vars(symbolic_parameter_slots rest(S n))))in Member.
 destruct Member as[<-|Member]; [cbn; lia|]. specialize(IH(S n)z Member); cbn; lia.
Qed.
Theorem initialize_parameters_with_slots_sound pred nl rho s w bs n after addresses po :
  predicates_local pred -> models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s ->
  below n(parameter_vars bs) -> parameters_run rho w bs after addresses ->
  heap_meaning pred rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
  exists rho' pout, agrees_below n rho rho' /\
    models pred nl rho'(initialize_parameters s bs n)after /\
    heap_wf(freeze(initialize_parameters s bs n)) /\
    bounded_state(n+length bs)(initialize_parameters s bs n) /\
    heap_meaning pred rho'(h(freeze(initialize_parameters s bs n)))(wmem after)pout /\
    subperm pout(wperm after) /\ joins po(fun z=>In z addresses)pout /\
    cleanup_slot_values rho'(symbolic_parameter_slots bs n)=initialized_parameter_slots bs addresses.
Proof.
  revert rho s w n after addresses po; induction bs as[|b bs IH]; intros rho s w n after addresses po
    Local Model Wf Bound Vars Actual Heap Sub.
  - inversion Actual; subst. exists rho,po; cbn; split; [intros z Lt; reflexivity|].
    split; [exact Model|]. split; [exact Wf|]. split; [rewrite Nat.add_0_r; exact Bound|].
    split; [exact Heap|]. split; [exact Sub|]. split; [intro z; cbn; tauto|reflexivity].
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
      as[rho2[pout[A2[M2[W2[B2[H2[S2[J2 Slots2]]]]]]]]].
    exists rho2,pout; split.
    + intros z Lt; transitivity(rho1 z); [apply A2; lia|apply A1,Lt].
    + split; [exact M2|]. split; [exact W2|]. split.
      * cbn; replace(n+S(length bs))with(S n+length bs)by lia; exact B2.
      * split; [exact H2|]. split; [exact S2|]. split.
        -- intro z; rewrite(J2 z); unfold union_perm; cbn; intuition congruence.
        -- change((rho2 n,parameter_type b)::cleanup_slot_values rho2(symbolic_parameter_slots bs(S n))=
             (a,parameter_type b)::initialized_parameter_slots bs addresses0).
           rewrite(A2 n ltac:(lia)),Addr; f_equal; exact Slots2.
Qed.

Lemma parameter_entry_with_slots_setup pred nl rho before bs n entry addresses pc :
  predicates_local pred -> below n(parameter_vars bs) -> parameters_run rho before bs entry addresses ->
  subperm pc(wperm before) ->
  exists rho' po, agrees_below n rho rho' /\ models pred nl rho'(parameter_entry bs n)entry /\
    heap_wf(freeze(parameter_entry bs n)) /\ bounded_state(n+length bs)(parameter_entry bs n) /\
    heap_meaning pred rho'(h(freeze(parameter_entry bs n)))(wmem entry)po /\
    subperm po(wperm entry) /\ disjoint pc po /\
    cleanup_slot_values rho'(symbolic_parameter_slots bs n)=initialized_parameter_slots bs addresses.
Proof.
  intros Local Vars Actual Subc.
  destruct(@initialize_parameters_with_slots_sound pred nl rho parameter_context before bs n entry addresses(fun _=>False)
    Local(parameter_context_models pred nl rho before)
    ltac:(split; [constructor|intros _; reflexivity])ltac:(intros z Member; contradiction)Vars Actual
    ltac:(intros z Impossible; contradiction)ltac:(intros z Impossible; contradiction))
    as[rho'[po[Agree[Model[Wf[Bound[Heap[Sub[Join Slots]]]]]]]]].
  exists rho',po; split; [exact Agree|]. split; [exact Model|]. split; [exact Wf|].
  split; [exact Bound|]. split; [exact Heap|]. split; [exact Sub|].
  split; [|exact Slots].
  destruct(parameters_fresh Actual)as[Separate _]. intros z InPre InHeap.
  apply(Separate z); [apply(Join z)in InHeap; tauto|apply Subc,InPre].
Qed.

