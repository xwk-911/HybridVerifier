From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS
  PredicateConsume ResourceProduction ProductionBounds MemoryFrame WriteCPS WriteBounds FreshCall ProgramExec.
Import ListNotations.
Set Implicit Arguments.

Definition bind_env (env : cenv) x a : cenv := fun y=>if Nat.eq_dec y x then Some a else env y.
Definition bind_gamma (gs : list(nat*term)) x a := (x,a)::filter(fun xt=>negb(Nat.eqb(fst xt)x))gs.
Definition with_gamma s gs := let f:=freeze s in
  State(Snapshot(isHybrid f)(eta f)(h f)(hopt f)gs(pi f))(vcs s).
Definition allocated_memory (m : memory) a T := fun b=>if Nat.eq_dec b a then Some(T,None) else m b.
Definition allocated_world w x T a := World(allocated_memory(wmem w)a T)
  (union_perm(wperm w)(fun b=>b=a))(bind_env(wenv w)x a).
Definition stack_fresh w a := a<>0 /\ wmem w a=None /\ ~wperm w a.
Inductive concrete_declare : world -> nat -> nat -> nat -> world -> Prop :=
  | Concrete_declare w x T a : stack_fresh w a -> concrete_declare w x T a(allocated_world w x T a).

(* Finiteness is a concrete memory property, not an oracle asserting that
   the symbolic declaration is sound. All actual address choices are covered. *)
Definition finite_world w := exists bound,forall a,bound<=a -> wmem w a=None /\ ~wperm w a.
Theorem finite_world_has_stack_address w : finite_world w ->exists a,stack_fresh w a.
Proof. intros[b Fin]; exists(S b); split; [lia|apply Fin; lia]. Qed.
Theorem declaration_progress w x T : finite_world w ->exists a after,concrete_declare w x T a after.
Proof. intro Fin; destruct(finite_world_has_stack_address Fin)as[a Fresh]; eexists a,_; constructor; exact Fresh. Qed.
Lemma declaration_keeps_finiteness w x T a : finite_world w ->finite_world(allocated_world w x T a).
Proof.
  intros[b Fin]; exists(S(Nat.max b a)); intros z Big.
  assert(z<>a)as Ne by lia.
  destruct(Fin z ltac:(lia))as[Mem Own]. split.
  - cbn; unfold allocated_memory; destruct(Nat.eq_dec z a); [contradiction|exact Mem].
  - intros[O|Eq]; [exact(Own O)|congruence].
Qed.
Lemma bind_gamma_matches rho gs env x t : env_matches rho gs env ->
  env_matches rho(bind_gamma gs x t)(bind_env env x(denote rho t)).
Proof.
  intro Env; constructor.
  - cbn; unfold bind_env; destruct(Nat.eq_dec x x); congruence.
  - apply Forall_forall; intros[y v]Member; apply filter_In in Member as[Member Not].
    apply negb_true_iff in Not; apply Nat.eqb_neq in Not; cbn in Not|-*.
    unfold bind_env; destruct(Nat.eq_dec y x); [contradiction|].
    apply Forall_forall with(x:=(y,v))in Env; [exact Env|exact Member].
Qed.
Lemma allocated_memory_preserves w a T p : ~wperm w a ->subperm p(wperm w) ->
  memory_agrees p(wmem w)(allocated_memory(wmem w)a T).
Proof.
  intros Fresh Sub b Own; unfold allocated_memory; destruct(Nat.eq_dec b a); [subst b; exfalso; apply Fresh,Sub,Own|reflexivity].
Qed.
Lemma holds_after_declaration F w x T a : assertion_local F ->stack_fresh w a ->holds_in F w ->
  holds_in F(allocated_world w x T a).
Proof.
  intros Local[N[Absent Fresh]][p[Sub Meaning]]; exists p; split; [intros b Own; left; apply Sub,Own|].
  eapply Local; [apply allocated_memory_preserves; eauto|exact Meaning].
Qed.
Definition declare_symbolic s x T n :=
  with_gamma(produce_chunk s(Storage(Cell(Sym n)T None)))(bind_gamma(gamma(freeze s))x(Sym n)).

Lemma declaration_symbolic_sound pred nl rho s w x T n a :
  predicates_local pred ->models pred nl rho s w ->stack_fresh w a ->rho n=a ->
  symbolic_models pred rho(freeze(declare_symbolic s x T n))(allocated_world w x T a).
Proof.
  intros Local[[po[Sub Heap]][Opt[Env[Path NL]]]]Fresh Addr.
  destruct Fresh as[Nonzero[Absent NotOwned]].
  assert(heap_meaning pred rho(h(freeze s))(allocated_memory(wmem w)a T)po)as Heap'.
  { eapply heap_local; [exact Local|apply allocated_memory_preserves; eauto|exact Heap]. }
  split.
  - exists(union_perm(fun b=>b=a)po); split.
    + intros b[->|Own]; [right; reflexivity|left; apply Sub,Own].
    + exists(fun b=>b=a),po; split.
      * intros b -> Own; apply NotOwned,Sub,Own.
      * split; [intro b; reflexivity|]. split; [|exact Heap'].
        cbn; rewrite Addr; split; [exact Nonzero|]. split; [exists None; unfold allocated_memory; destruct(Nat.eq_dec a a); congruence|intro b; reflexivity].
  - split.
    + apply Forall_forall; intros r Member; apply Forall_forall with(x:=r)in Opt; [|exact Member].
      eapply holds_after_declaration; [apply resource_local,Local|repeat split; assumption|exact Opt].
    + split; [|exact Path]. change(env_matches rho(bind_gamma(gamma(freeze s))x(Sym n))(bind_env(wenv w)x a)).
      rewrite <- Addr; apply bind_gamma_matches,Env.
Qed.

Record declaration_event := DeclarationEvent { declaration_location : nat; declaration_name : nat;
  declaration_type : nat; declaration_address : term }.
Definition declaration_updater := nat ->state ->declaration_event ->state ->list nl_atom.
Definition update_declaration (upd : declaration_updater) code before event after := with_eta after(upd code before event after).
Definition declaration_updater_sound pred nl (upd : declaration_updater) := forall code before event after rho w w',
  models pred nl rho before w ->
  concrete_declare w(declaration_name event)(declaration_type event)(denote rho(declaration_address event))w' ->
  symbolic_models pred rho(freeze after)w' ->Forall(fun n=>nl_holds nl rho n w')(upd code before event after).
Definition declaration_updater_scoped (upd : declaration_updater) := forall code before event after n,
  bounded_state n before ->bounded_state n after ->below n(term_vars(declaration_address event)) ->
  below n(flat_map(fun atom=>terms_vars(nl_args atom))(upd code before event after)).
Definition declaration_cps upd code loc s x T n log (Q : nat ->continuation) :=
  Q(S n)(update_declaration upd code s(DeclarationEvent loc x T(Sym n))(declare_symbolic s x T n))log.
Lemma declaration_keeps_log upd code loc s x T n log Q :
  (forall next,preserves_log(Q next)) ->forall v,In v log ->In v(snd(declaration_cps upd code loc s x T n log Q)).
Proof. intros Keep; apply Keep. Qed.
Lemma declare_symbolic_wf s x T n : heap_wf(freeze s) ->heap_wf(freeze(declare_symbolic s x T n)).
Proof. exact(fun W=>W). Qed.
Lemma with_gamma_bounded n s gs : bounded_state n s ->below n(flat_map(fun xt=>term_vars(snd xt))gs) ->
  bounded_state n(with_gamma s gs).
Proof.
  destruct s as[[b ns hs os old ps]vs]; unfold bounded_state,snapshot_vars,with_gamma; cbn.
  intros Bound Gamma z Member; repeat rewrite in_app_iff in Member.
  unfold below in Bound; repeat setoid_rewrite in_app_iff in Bound; firstorder.
Qed.
Lemma declare_symbolic_bounded s x T n : bounded_state n s ->bounded_state(S n)(declare_symbolic s x T n).
Proof.
  intro Bound; apply with_gamma_bounded.
  - apply produce_chunk_bounded; [exact(@below_mono n(S n)_(Nat.le_succ_diag_r n)Bound)|intros z[<-|[]]; lia].
  - cbn; intros z[<-|Member]; [lia|].
    apply in_flat_map in Member as[[y t][Member Z]]. apply filter_In in Member as[Member Other].
    assert(z<n)by(apply(bound_gamma Bound),in_flat_map; exists(y,t); auto); lia.
Qed.
Lemma update_declaration_bounded upd code before event after n : declaration_updater_scoped upd ->
  bounded_state n before ->bounded_state n after ->below n(term_vars(declaration_address event)) ->
  bounded_state n(update_declaration upd code before event after).
Proof.
  intros Scoped Before After Address; pose proof(Scoped code before event after n Before After Address)as NL.
  destruct after as[[b ns hs os gs ps]vs]; unfold bounded_state,snapshot_vars,update_declaration,with_eta in *; cbn in *.
  intros z Member; repeat rewrite in_app_iff in Member.
  unfold below in After,NL; repeat setoid_rewrite in_app_iff in After; firstorder.
Qed.
Theorem declaration_cps_sound pred nl rho upd code loc s w x T n log Q final a after :
  predicates_local pred ->declaration_updater_sound pred nl upd ->declaration_updater_scoped upd ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
  (forall next,preserves_log(Q next)) ->
  declaration_cps upd code loc s x T n log Q=(true,final) ->log_valid pred nl final ->
  concrete_declare w x T a after ->program_post pred nl rho n after Q.
Proof.
  intros Local Update Scoped Model Wf Bound Keep Run Valid Actual; inversion Actual; subst after.
  set(rho':=assign_symbol rho n a).
  assert(models pred nl rho' s w)as Before.
  { apply fresh_preserves_full_snapshot; [apply below_no_self,Bound|exact Model]. }
  assert(rho' n=a)as Addr by(apply fresh_return_value).
  assert(symbolic_models pred rho'(freeze(declare_symbolic s x T n))(allocated_world w x T a))as Produced.
  { eapply declaration_symbolic_sound; eauto. }
  set(out:=update_declaration upd code s(DeclarationEvent loc x T(Sym n))(declare_symbolic s x T n)).
  assert(models pred nl rho' out(allocated_world w x T a))as New.
  { apply reattach_updated_nl; [exact Produced|]. eapply Update; [exact Before| |exact Produced].
    cbn; rewrite Addr; exact Actual. }
  exists rho',(S n),out,log,final; split; [apply fresh_return_agrees|]. split; [lia|]. split; [exact New|].
  split; [apply declare_symbolic_wf,Wf|]. split.
  - apply update_declaration_bounded; [exact Scoped|exact(@below_mono n(S n)_(Nat.le_succ_diag_r n)Bound)|apply declare_symbolic_bounded,Bound|intros z[<-|[]]; lia].
  - split; [exact Run|]. split; [|exact Valid].
    eapply valid_sublog; [|exact Valid]. intros v Member; pose proof(declaration_keeps_log upd code loc s x T n log Q Keep v Member)as Kept.
    rewrite Run in Kept; exact Kept.
Qed.
Definition empty_declaration_updater : declaration_updater := fun _ _ _ _=>[].
Lemma empty_declaration_updater_sound pred nl : declaration_updater_sound pred nl empty_declaration_updater.
Proof. intros code before event after rho w w' Model Actual Symbolic; constructor. Qed.
Lemma empty_declaration_updater_scoped : declaration_updater_scoped empty_declaration_updater.
Proof. intros code before event after n Before After Address z Member; contradiction. Qed.
