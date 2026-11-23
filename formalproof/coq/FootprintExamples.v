From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision PrecisionExample QuantifiedSupport ProductionBinders MemoryFrame WriteCPS AssignmentCPS
  CallArguments SourceCall ProgramExec HybridContracts HybridInstantiation HybridCallBoundary HybridProgram HybridEffects HybridHavoc
  LoopPrefixes HybridLoopEffects Havoc SourceLoop FramedLoopPrefixes EffectAnalysis OwnedCallAnalysis FootprintFrames
  SourceExamples SourceCallExamples HybridContractsExamples HybridTemplateExamples HybridProgramExamples FramedLoopExamples
  LocalFrame StorageConsume ReturnCall WriteBounds CallBounds.
Import ListNotations.
Definition frame_world := World two_memory(union_perm one two)(fun x=>if Nat.eq_dec x 3 then Some 1 else None).
Definition frame_state := State(Snapshot true[][private_cell;Predicate 0[]][][(3,Lit 1)][])[].
Definition selected := select_havoc no_solver frame_state(effect_hints local_body).
Definition after_write := written_world frame_world 1 0 0.
Lemma choice_local : predicates_local choice_pred.
Proof. intros id args; apply or_local; apply data_at_local. Qed.
Lemma frame_heap : heap_meaning choice_pred(fun _=>0)(h(freeze frame_state))(wmem frame_world)(union_perm one two).
Proof.
  exists one,two; split; [exact one_two_disjoint|]. split; [intro a; reflexivity|]. split; [exact A_one|].
  exists two,(fun _=>False); split; [intros a _ F; contradiction|]. split; [intro a; cbn; tauto|].
  split; [right; exact B_two|intros a F; contradiction].
Qed.
Lemma frame_model : models choice_pred parameter_nl(fun _=>0)frame_state frame_world.
Proof.
  split; [exists(union_perm one two); split; [intros a H; exact H|exact frame_heap]|].
  split; [constructor|]. split; [constructor; [reflexivity|constructor]|]. split; constructor.
Qed.
Lemma all_addresses_protected a : owned_calls_protect choice_pred parameter_nl hybrid_bit_specs(fun _=>0)
  (wenv frame_world)(effect_hints local_body)a.
Proof. apply unconditional_implies_owned,no_calls_need_no_protection,writes_only_has_no_calls; reflexivity. Qed.
Lemma second_is_unwritten : footprint_unwritten(wenv frame_world)(effect_hints local_body)two.
Proof.
  intros a Eq; unfold two in Eq; subst a; intros[Impossible|[x[Site Address]]]; [destruct Impossible as[Impossible|[]]; discriminate|].
  destruct Site as[Eq|[]]; inversion Eq; subst x; discriminate.
Qed.
Lemma frame_scoped : scoped_heap selected choice_pred parameter_nl hybrid_bit_specs(fun _=>0)
  (wenv frame_world)(effect_hints local_body)(h(freeze frame_state))(wmem frame_world)(union_perm one two).
Proof.
  exists one,two; split; [exact one_two_disjoint|]. split; [intro a; reflexivity|]. split.
  - split; [exact A_one|]. split; [intros a Own; apply all_addresses_protected|exact I].
  - exists two,(fun _=>False); split; [intros a _ F; contradiction|]. split; [intro a; cbn; tauto|]. split.
    + split; [right; exact B_two|]. split; [intros a Own; apply all_addresses_protected|exact second_is_unwritten].
    + intros a F; contradiction.
Qed.
Lemma actual_write : hybrid_effect_run choice_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)
  frame_world local_body after_write[Wrote 1].
Proof.
  econstructor; [constructor; reflexivity|constructor; constructor|].
  econstructor; [left; reflexivity|discriminate|reflexivity].
Qed.
Lemma actual_prefix : hybrid_effect_prefix choice_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)
  local_guard local_body 1 frame_world after_write[Wrote 1].
Proof.
  change(hybrid_effect_prefix choice_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)
    local_guard local_body 1 frame_world after_write([Wrote 1]++[])).
  econstructor; [constructor; econstructor; [reflexivity|left; reflexivity|discriminate|reflexivity]|discriminate|exact actual_write|constructor].
Qed.
Theorem actual_predicate_frame_survives :
  havoc_heap_meaning selected choice_pred(fun _=>0)(h(freeze frame_state))(wmem after_write)(union_perm one two).
Proof.
  exact(proj2(@scoped_heap_after_prefix(h(freeze frame_state))selected choice_pred parameter_nl hybrid_bit_specs
    hybrid_bit_impl(fun _=>0)local_guard local_body 1 frame_world after_write[Wrote 1](union_perm one two)
    choice_local actual_prefix ltac:(intros a H; exact H)frame_scoped)).
Qed.
Theorem old_all_footprints_scope_rejects_this_execution :
  ~traced_heap_scope selected choice_pred(fun _=>0)frame_world[Wrote 1](h(freeze frame_state)).
Proof.
  intro Scope; specialize(Scope(Predicate 0[])(or_intror(or_introl eq_refl))).
  pose proof(Scope one(or_introl A_one)1 eq_refl)as Kept.
  exact(Forall_inv Kept eq_refl).
Qed.
Theorem predicate_is_genuinely_not_precise : ~precise(choice_pred 0[]).
Proof. exact ambiguous_not_precise. Qed.

Definition cache := [Predicate 0[];Storage(Cell(Lit 2)0(Some(Lit 9)));Predicate 0[]].
Theorem overlapping_caches_survive :
  Forall(fun r=>holds_in(resource_meaning choice_pred(fun _=>0)r)after_write)cache.
Proof.
  eapply optimistic_cache_after_prefix; [exact choice_local|exact actual_prefix|].
  intros r Member; exists two; split; [intros a H; right; exact H|]. split.
  - destruct Member as[Eq|[Eq|[Eq|[]]]]; subst r; [right; exact B_two|exact B_two|right; exact B_two].
  - split; [intros a Own; apply all_addresses_protected|exact second_is_unwritten].
Qed.
Theorem changed_cache_cannot_be_kept :
  ~holds_in(resource_meaning choice_pred(fun _=>0)private_cell)after_write.
Proof. intros[p[Sub[_[Value Foot]]]]; discriminate. Qed.
Theorem writing_the_actual_predicate_footprint_breaks_it :
  ~holds_in(choice_pred 0[])(written_world after_write 2 0 0).
Proof. intros[p[Sub[[_[Value _]]|[_[Value _]]]]]; discriminate. Qed.

Lemma frame_interfaces : hybrid_interfaces choice_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater hybrid_bit_specs hybrid_bit_impl.
Proof.
  constructor.
  - exact no_solver_sound.
  - intros id args E; discriminate.
  - exact choice_local.
  - apply empty_write_updater_sound.
  - exact empty_write_updater_scoped.
  - apply empty_call_updater_sound.
  - exact empty_call_updater_scoped.
  - exact hybrid_bit_contract.
  - intro fn; exact choose_atom_scoped.
  - intros fn s args rho w n M Bs Ba rho' Agree r p Kept; discriminate.
Qed.
Definition predicate_loop := exec_source_loop choice_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater hybrid_bit_specs 0 9(fun _=>true)(fun _=>false)selected choose_atom
  frame_state local_invariant local_guard local_body 0[](fun _=>pass_arm).
Definition predicate_log := Eval cbv in snd predicate_loop.
Example predicate_loop_actual_log : predicate_loop=(true,predicate_log).
Proof. vm_compute; reflexivity. Qed.
Example predicate_loop_vc_count : length predicate_log=11.
Proof. reflexivity. Qed.

Lemma read_first rho s w v : snapshot_models choice_pred parameter_nl rho s w ->
  In(Storage(Cell(Lit 1)0(Some v)))(h s) ->read_access(Lit 1)0 rho w.
Proof.
  intros Model Member.
  pose proof(@snapshot_resource_holds choice_pred parameter_nl rho s w(Storage(Cell(Lit 1)0(Some v)))Model(or_introl Member))as R.
  destruct(@storage_holds_cell choice_pred rho w(Cell(Lit 1)0(Some v))R)as[Own[N Value]].
  split; [exact Own|]. split; [exact N|exists(denote rho v); exact Value].
Qed.
Lemma write_first rho s w v : snapshot_models choice_pred parameter_nl rho s w ->
  In(Storage(Cell(Lit 1)0(Some v)))(h s) ->holds_in(undef_data_at 1 0)w.
Proof.
  intros Model Member.
  destruct(@snapshot_resource_holds choice_pred parameter_nl rho s w(Storage(Cell(Lit 1)0(Some v)))Model(or_introl Member))as[p[Sub R]].
  exists p; split; [exact Sub|exact(@initialized_implies_permission 1 0(denote rho v)(wmem w)p R)].
Qed.
Ltac simple_vc := intros rho w Model;
  first [ solve[exists(fun _=>False); split; intros a F; contradiction]
  | solve[eapply read_first; [exact Model|left; reflexivity]]
  | solve[eapply write_first; [exact Model|left; reflexivity]]
  | solve[exists(fun _=>False); split; [intros a F; contradiction|]; split;
      [eapply read_first; [exact Model|left; reflexivity]|intros a F; contradiction]]
  | solve[intros pc po Sub[NL Emp]Heap a C O; exact(Emp a C)] ].
Lemma predicate_loop_log_valid : log_valid choice_pred parameter_nl predicate_log.
Proof. do 11(constructor; [simple_vc|]); constructor. Qed.
Local Opaque exec_source_loop.
Theorem complete_predicate_loop_prefixes :
  while_prefix_safe hybrid_bit_impl(fun _=>0)local_guard local_body frame_world /\
  forall count after,while_prefix hybrid_bit_impl(fun _=>0)local_guard local_body count frame_world after ->
    (exists pc,subperm pc(wperm after) /\ hybrid_meaning choice_pred parameter_nl(fun _=>0)after local_invariant pc) /\
    exists events,hybrid_effect_prefix choice_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)
      local_guard local_body count frame_world after events.
Proof.
  eapply(@source_loop_prefix_with_footprints choice_pred parameter_nl hybrid_bit_impl(fun _=>0)
    (fun _ _=>false)no_solver empty_write_updater empty_call_updater hybrid_bit_specs 0 9
    (fun _=>true)(fun _=>false)selected choose_atom frame_state frame_world local_invariant local_guard local_body
    0[](fun _=>pass_arm)predicate_log(union_perm one two)).
  - exact frame_interfaces.
  - exact choose_atom_scoped.
  - exact frame_model.
  - split; [constructor|discriminate].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intro next; exact pass_arm_preserves.
  - intros a H; exact H.
  - exact frame_scoped.
  - exact predicate_loop_actual_log.
  - exact predicate_loop_log_valid.
Qed.

(* Exercise the reconstructed source exit with a nonempty predicate frame,
   then run the real assignment continuation rather than a pass-only stub. *)
Definition frame_tail := PAssign 20(LocalLvalue 3)(CAtom(EValue(Lit 42)))0.
Definition frame_tail_cont next out log := exec_hybrid_program choice_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater hybrid_bit_specs 0 out frame_tail next log(fun _=>pass_arm).
Definition frame_exit := LoopAfter.reconstruct_loop_exit no_solver selected frame_state local_invariant local_guard 0[]frame_tail_cont.
Definition frame_exit_log := Eval cbv in snd frame_exit.
Example frame_exit_actual_log : frame_exit=(true,frame_exit_log).
Proof. vm_compute; reflexivity. Qed.
Example frame_exit_vc_count : length frame_exit_log=2.
Proof. reflexivity. Qed.
Lemma frame_exit_log_valid : log_valid choice_pred parameter_nl frame_exit_log.
Proof. do 2(constructor; [simple_vc|]); constructor. Qed.
Theorem actual_predicate_exit_reaches_tail :
  program_post choice_pred parameter_nl(fun _=>0)0 after_write frame_tail_cont.
Proof.
  eapply(@reconstruct_exit_with_footprints choice_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)
    no_solver selected frame_state local_invariant local_guard local_body 1 0 frame_world(fun _=>False)
    after_write[Wrote 1](fun _=>False)(union_perm one two)[]frame_tail_cont frame_exit_log).
  - exact choice_local.
  - exact no_solver_sound.
  - destruct frame_model as[H[Opt[Env[Path NL]]]]. split.
    + exists(union_perm one two); split; [intros a Own; split; [exact Own|tauto]|exact frame_heap].
    + split; [constructor|]. split; assumption.
  - split; [constructor|discriminate].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - exact actual_prefix.
  - intros a Own; exact Own.
  - exact frame_scoped.
  - intros r Member; contradiction.
  - split; [|intros a F; contradiction]. split; [left; reflexivity|]. split; [discriminate|exists 0; reflexivity].
  - intros a F; contradiction.
  - intros a F; contradiction.
  - constructor; econstructor; [reflexivity|left; reflexivity|discriminate|reflexivity].
  - intros next out ll v Member; apply exec_hybrid_program_keeps_log; [intro n; apply pass_arm_preserves|exact Member].
  - exact frame_exit_actual_log.
  - exact frame_exit_log_valid.
Qed.
Example actual_tail_changes_only_first_cell :
  program_runs hybrid_bit_impl(fun _=>0)after_write frame_tail(written_world after_write 1 0 42) /\
  wmem(written_world after_write 1 0 42)2=Some(0,Some 9).
Proof.
  split; [|reflexivity]. constructor; exists 1,42; split; [constructor; reflexivity|].
  split; [constructor; constructor|]. econstructor; [left; reflexivity|discriminate|reflexivity].
Qed.
