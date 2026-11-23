From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume StorageConsume ResourceProduction MemoryFrame WriteCPS WriteBounds AssignmentCPS ProgramExec
  DeclarationCPS ScopeExitCPS SourceExamples AssignmentExamples FreshCall.
Import ListNotations.
Definition empty_stack_world := World(fun _=>None)(fun _=>False)(fun _=>None).
Definition stack_entry := State(Snapshot true[][][][][]) [].
Definition stack_rho := assign_symbol(fun _=>0)0 2.
Definition entered := update_declaration empty_declaration_updater 0 stack_entry(DeclarationEvent 1 3 0(Sym 0))
  (declare_symbolic stack_entry 3 0 0).
Definition entered_world := allocated_world empty_stack_world 3 0 2.
Lemma empty_stack_model : models no_pred read_nl(fun _=>0)stack_entry empty_stack_world.
Proof.
  split; [exists(fun _=>False); split; intros a F; contradiction|].
  split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Lemma empty_stack_finite : finite_world empty_stack_world.
Proof. exists 0; intros a Bound; split; [reflexivity|tauto]. Qed.
Lemma fresh_two : stack_fresh empty_stack_world 2.
Proof. split; [discriminate|]. split; [reflexivity|tauto]. Qed.
Lemma entered_model : models no_pred read_nl stack_rho entered entered_world.
Proof.
  apply reattach_updated_nl; [|constructor]. eapply declaration_symbolic_sound.
  - exact no_pred_local.
  - apply fresh_preserves_full_snapshot; [intros F; contradiction|exact empty_stack_model].
  - exact fresh_two.
  - reflexivity.
Qed.
Example declaration_allocates_an_uninitialized_cell :
  wmem entered_world 2=Some(0,None) /\h(freeze entered)=[Storage(Cell(Sym 0)0 None)] /\
  gamma(freeze entered)=[(3,Sym 0)].
Proof. repeat split; reflexivity. Qed.
Theorem fresh_name_alone_is_not_a_fresh_address : ~stack_fresh entered_world 2.
Proof. intros[_[Absent _]]; discriminate. Qed.

Definition read_uninitialized next out log := ceval Executing no_solver out(CAtom(ELocal 3 0))next log finish_eval.
Definition uninitialized_attempt := declaration_cps empty_declaration_updater 0 1 stack_entry 3 0 0[]read_uninitialized.
Definition uninitialized_log := Eval cbv in snd uninitialized_attempt.
Example uninitialized_read_generates_an_obligation : fst uninitialized_attempt=true /\ length uninitialized_log=1.
Proof. split; reflexivity. Qed.
Theorem uninitialized_read_is_rejected : ~log_valid no_pred read_nl uninitialized_log.
Proof.
  intro Valid; pose proof(Forall_inv Valid stack_rho entered_world entered_model)as[_[_[v Memory]]]; discriminate.
Qed.
Definition already_initialized := State(Snapshot true[][Storage(Cell(Sym 0)0(Some(Lit 9)))]
  [Storage(Cell(Sym 0)0(Some(Lit 9)))][(3,Sym 0)][]) [].
Definition initialized_world := written_world entered_world 2 0 9.
Lemma initialized_model : models no_pred read_nl stack_rho already_initialized initialized_world.
Proof.
  assert(resource_meaning no_pred stack_rho(Storage(Cell(Sym 0)0(Some(Lit 9))))(wmem initialized_world)(fun a=>a=2))as Cell.
  { split; [discriminate|]. split; [reflexivity|intro a; reflexivity]. }
  assert(subperm(fun a=>a=2)(wperm initialized_world))as Sub by(intros a Eq; right; exact Eq).
  split.
  - exists(fun a=>a=2); split; [exact Sub|]. exists(fun a=>a=2),(fun _=>False); split; [intros a _ F; contradiction|].
    split; [intro a; cbn; tauto|]. split; [exact Cell|intros a F; contradiction].
  - split.
    + constructor; [exists(fun a=>a=2); auto|constructor].
    + split; [constructor; [reflexivity|constructor]|]. split; constructor.
Qed.
Definition exit_event := LeaveEvent 3(Sym 0)0[].
Definition cleaned := with_eta(with_gamma(with_heaps already_initialized[][])[]) [].
Example cleanup_removes_ordinary_and_optimistic_aliases Q log :
  scope_leave_cps no_pred no_solver empty_leave_updater 0 already_initialized exit_event log Q=Q cleaned log.
Proof. reflexivity. Qed.
Theorem cleanup_sound : exists after out ll,
  concrete_leave initialized_world 2 0(wenv empty_stack_world)after /\models no_pred read_nl stack_rho out after /\
  heap_wf(freeze out) /\bounded_state 1 out /\pass_arm out ll=(true,[]) /\log_valid no_pred read_nl ll.
Proof.
  eapply(@scope_leave_cps_sound no_pred read_nl stack_rho no_solver empty_leave_updater 0 already_initialized initialized_world
    exit_event(wenv empty_stack_world)1[]pass_arm[]).
  - exact no_solver_sound.
  - exact no_pred_local.
  - apply empty_leave_updater_sound.
  - exact empty_leave_updater_scoped.
  - exact initialized_model.
  - split; [constructor; [exact I|constructor]|discriminate].
  - intros z Member; cbn in Member; destruct Member as[<-|[<-|[<-|[]]]]; lia.
  - intros z[<-|[]]; lia.
  - intros z Member; contradiction.
  - constructor.
  - exact pass_arm_preserves.
  - reflexivity.
  - constructor.
Qed.
Definition released := released_world initialized_world 2(wenv empty_stack_world).
Example concrete_cleanup_releases_slot : wmem released 2=None /\ ~wperm released 2 /\wenv released 3=None.
Proof. split; [reflexivity|]. split; [intros[_ Not]; exact(Not eq_refl)|reflexivity]. Qed.
Theorem stale_cache_after_cleanup_would_be_false :
  ~holds_in(data_at 2 0 9)released.
Proof. intros[p[Sub[_[Mem Foot]]]]; discriminate. Qed.

(* An actual initialized-declaration pipeline: declare, ordinary assignment,
   and lexical cleanup. Its VCs refer to undef_data_at, never a guessed 0. *)
Definition cleanup_cont (next : nat) out log := scope_leave_cps no_pred no_solver empty_leave_updater 0 out exit_event log pass_arm.
Definition initialize_cont next out log := exec_assignment no_pred no_solver empty_write_updater 0 2 out
  (LocalLvalue 3)(CAtom(EValue(Lit 9)))0 next log cleanup_cont.
Definition initialized_block := declaration_cps empty_declaration_updater 0 1 stack_entry 3 0 0[]initialize_cont.
Definition initialized_block_log := Eval cbv in snd initialized_block.
Example initialized_block_actual_log : initialized_block=(true,initialized_block_log) /\length initialized_block_log=2.
Proof. split; reflexivity. Qed.
Lemma initialized_block_vcs_valid : log_valid no_pred read_nl initialized_block_log.
Proof.
  do 2(constructor; [intros rho w Model; exact(@snapshot_resource_holds no_pred read_nl rho(freeze entered)w
    (Storage(Cell(Sym 0)0 None))Model(or_introl(or_introl eq_refl)))|]); constructor.
Qed.
Lemma initializer_keeps_log next : preserves_log(initialize_cont next).
Proof.
  intros out log v Member; apply exec_assignment_keeps_log; [|exact Member].
  intros n st ll vc M; apply scope_leave_keeps_log; [exact pass_arm_preserves|exact M].
Qed.
Theorem declaration_reaches_actual_initializer a after : concrete_declare empty_stack_world 3 0 a after ->
  program_post no_pred read_nl(fun _=>0)0 after initialize_cont.
Proof.
  intro Actual; eapply(@declaration_cps_sound no_pred read_nl(fun _=>0)empty_declaration_updater 0 1 stack_entry empty_stack_world
    3 0 0[]initialize_cont initialized_block_log a after).
  - exact no_pred_local.
  - apply empty_declaration_updater_sound.
  - exact empty_declaration_updater_scoped.
  - exact empty_stack_model.
  - split; [constructor|discriminate].
  - intros z Member; contradiction.
  - exact initializer_keeps_log.
  - exact(proj1 initialized_block_actual_log).
  - exact initialized_block_vcs_valid.
  - exact Actual.
Qed.

Definition outer := State(Snapshot true[][Storage(Cell(Lit 1)0(Some(Lit 7)))][][(3,Lit 1)][]) [].
Definition outer_world := World m_entry(fun a=>a=1)(fun x=>if Nat.eq_dec x 3 then Some 1 else None).
Definition shadowed := update_declaration empty_declaration_updater 0 outer(DeclarationEvent 1 3 0(Sym 0))(declare_symbolic outer 3 0 0).
Definition shadow_world := allocated_world outer_world 3 0 2.
Definition shadow_exit := LeaveEvent 2(Sym 0)0(gamma(freeze outer)).
Definition shadow_restored := with_eta(with_gamma(with_heaps shadowed[Storage(Cell(Lit 1)0(Some(Lit 7)))][])(gamma(freeze outer))) [].
Example shadowing_rebinds_only_the_name : gamma(freeze shadowed)=[(3,Sym 0)] /\
  h(freeze shadowed)=[Storage(Cell(Sym 0)0 None);Storage(Cell(Lit 1)0(Some(Lit 7)))].
Proof. split; reflexivity. Qed.
Example scope_exit_retains_the_outer_store Q log :
  scope_leave_cps no_pred no_solver empty_leave_updater 0 shadowed shadow_exit log Q=Q shadow_restored log /\
  h(freeze shadow_restored)=[Storage(Cell(Lit 1)0(Some(Lit 7)))] /\gamma(freeze shadow_restored)=[(3,Lit 1)].
Proof. repeat split; reflexivity. Qed.
Example concrete_shadow_exit_restores_outer_value :
  wenv(released_world shadow_world 2(wenv outer_world))3=Some 1 /\
  wmem(released_world shadow_world 2(wenv outer_world))1=Some(0,Some 7).
Proof. split; reflexivity. Qed.
Theorem different_symbol_names_need_not_be_distinct :
  exists rho,stack_address_eq(Sym 0)(Sym 1)=false /\denote rho(Sym 0)=denote rho(Sym 1).
Proof. exists(fun _=>2); split; reflexivity. Qed.

(* All concrete fresh address choices, not just the address 2 used in the
   computation examples, reach the initializer and the actual cleanup. *)
Theorem initialized_block_sound_for_every_fresh_address a : stack_fresh empty_stack_world a ->
  exists rho next middle after out,
    concrete_declare empty_stack_world 3 0 a(allocated_world empty_stack_world 3 0 a) /\
    assignment_executes(assign_symbol(fun _=>0)0 a)(allocated_world empty_stack_world 3 0 a)
      (LocalLvalue 3)(CAtom(EValue(Lit 9)))0 middle /\
    concrete_leave middle a 0(wenv empty_stack_world)after /\
    models no_pred read_nl rho out after /\heap_wf(freeze out) /\bounded_state next out.
Proof.
  intro Fresh; set(rho0:=assign_symbol(fun _=>0)0 a).
  assert(models no_pred read_nl rho0 entered(allocated_world empty_stack_world 3 0 a))as Entry.
  { apply reattach_updated_nl; [|constructor]. eapply declaration_symbolic_sound.
    - exact no_pred_local.
    - apply fresh_preserves_full_snapshot; [intros F; contradiction|exact empty_stack_model].
    - exact Fresh.
    - apply fresh_return_value. }
  assert(forall n,preserves_log(cleanup_cont n))as Keep.
  { intros n st ll v Member; apply scope_leave_keeps_log; [exact pass_arm_preserves|exact Member]. }
  destruct(@exec_assignment_sound no_pred read_nl rho0 no_solver empty_write_updater 0 2 entered
    (allocated_world empty_stack_world 3 0 a)(LocalLvalue 3)(CAtom(EValue(Lit 9)))0 1[]cleanup_cont initialized_block_log
    no_solver_sound no_pred_local(@empty_write_updater_sound no_pred read_nl)empty_write_updater_scoped Entry
    ltac:(split; [constructor|discriminate])ltac:(intros z Member; cbn in Member; destruct Member as[<-|[<-|[]]]; lia)
    ltac:(intros z Member; contradiction)ltac:(intros z Member; contradiction)Keep
    ltac:(exact(proj1 initialized_block_actual_log))initialized_block_vcs_valid)
    as[rho1[next[st[middle[ll[lf[Agree[Le[Writes[Model[Wf[Bound[Exit[Vl Vf]]]]]]]]]]]]]].
  destruct(@scope_leave_cps_sound no_pred read_nl rho1 no_solver empty_leave_updater 0 st middle exit_event
    (wenv empty_stack_world)next ll pass_arm lf no_solver_sound no_pred_local
    (@empty_leave_updater_sound no_pred read_nl)empty_leave_updater_scoped Model Wf Bound
    ltac:(intros z[<-|[]]; lia)ltac:(intros z Member; contradiction)ltac:(constructor)pass_arm_preserves Exit Vf)
    as[after[out[log[Leave[Final[Wfinal[Bfinal Rest]]]]]]].
  assert(denote rho1(Sym 0)=a)as Addr.
  { cbn; rewrite Agree by lia; apply fresh_return_value. }
  exists rho1,next,middle,after,out; split; [constructor; exact Fresh|]. split; [exact Writes|].
  split; [change(concrete_leave middle(denote rho1(Sym 0))0(wenv empty_stack_world)after)in Leave; rewrite Addr in Leave; exact Leave|].
  auto.
Qed.
