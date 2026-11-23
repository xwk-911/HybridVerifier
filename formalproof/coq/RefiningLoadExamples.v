From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions
 PredicateConsume ResourceProduction ProductionBinders Expand ControlExpansion AliasLoad RefiningLoad SourceExamples.
Import ListNotations.

Definition unknown_read_state := State(Snapshot false [] [Storage(Cell(Lit 1)0 None)] [] [] []) [].
Definition initialized_unknown_world := World m_entry(fun a=>a=1)(fun _=>None).
Definition uninitialized_unknown_world := World
 (fun a=>if Nat.eq_dec a 1 then Some(0,None)else None)(fun a=>a=1)(fun _=>None).
Definition zero_valuation : valuation := fun _=>0.
Lemma unknown_read_model rho : models no_pred read_nl rho unknown_read_state initialized_unknown_world.
Proof.
 split.
 - exists(fun a=>a=1); split; [intros a H; exact H|].
   exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
   split; [intro a; tauto|]. split.
   + split; [discriminate|]. split; [exists(Some 7); reflexivity|intro a; reflexivity].
   + intros a F; contradiction.
 - split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Lemma unknown_read_bounded : bounded_state 0 unknown_read_state.
Proof. intros x Member; cbn in Member; contradiction. Qed.
Lemma unknown_read_heap rho :
 heap_meaning no_pred rho(h(freeze unknown_read_state))(wmem initialized_unknown_world)(fun a=>a=1).
Proof.
 exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
 split; [intro a; tauto|]. split.
 - split; [discriminate|]. split; [exists(Some 7); reflexivity|intro a; reflexivity].
 - intros a F; contradiction.
Qed.
Theorem old_unknown_read_has_no_path rho p :
 In p(expand_alias_load no_solver unknown_read_state(Lit 1)0 0) ->~path_holds rho p.
Proof.
 cbn; intros[<-|[]]Tests; inversion Tests as[|t ts Guard Rest]; cbn in Guard; contradiction.
Qed.
Definition unknown_read_branch := unknown_load_path unknown_read_state(Lit 1)0
 (Lit 1,[Storage(Cell(Lit 1)0(Some(Sym 0)))]).
Example unknown_read_new_branch_present :
 In unknown_read_branch(expand_refining_load no_solver unknown_read_state(Lit 1)0 0).
Proof. right; left; reflexivity. Qed.
Example unknown_read_has_one_owner :
 length(h(freeze(refining_state unknown_read_branch)))=1.
Proof. reflexivity. Qed.
Theorem unknown_read_new_branch_complete :
 exists rho',agrees_below 0 zero_valuation rho' /\
 Forall(fun t=>denote rho' t<>0)(refining_tests unknown_read_branch) /\
 models no_pred read_nl rho'(refining_state unknown_read_branch)initialized_unknown_world /\
 denote rho'(refining_value unknown_read_branch)=7.
Proof.
 destruct(@unknown_load_coverage no_pred read_nl zero_valuation unknown_read_state initialized_unknown_world
 (Lit 1)(Lit 1)0 0 7(fun a=>a=1)(unknown_read_model _)unknown_read_bounded
 ltac:(intros x H; contradiction)ltac:(left; reflexivity)eq_refl(unknown_read_heap _)eq_refl)
 as[rho'[hs[Agree[Member[Tests[Heap[Model Value]]]]]]].
 cbn in Member; destruct Member as[Eq|[]]; inversion Eq; subst hs.
 exists rho'; auto.
Qed.
Theorem refined_read_rejects_uninitialized rho p :
 In p(expand_refining_load no_solver unknown_read_state(Lit 1)0 0) ->
 Forall(fun t=>denote rho t<>0)(refining_tests p) ->
 ~models no_pred read_nl rho(refining_state p)uninitialized_unknown_world.
Proof.
 intros Member Tests Model.
 pose proof(@refining_load_correct no_pred read_nl rho no_solver unknown_read_state uninitialized_unknown_world
  (Lit 1)0 0 p no_solver_sound Member Tests Model)as[_[_ Read]].
 discriminate.
Qed.
Theorem storage_load_handles_unknown_values :
 exists rho' p,agrees_below 0 zero_valuation rho' /\
 In p(expand_refining_load no_solver unknown_read_state(Lit 1)0 0) /\
 Forall(fun t=>denote rho' t<>0)(refining_tests p) /\
 models no_pred read_nl rho'(refining_state p)initialized_unknown_world /\denote rho'(refining_value p)=7.
Proof.
 apply(@storage_load_coverage no_pred read_nl zero_valuation no_solver unknown_read_state
  initialized_unknown_world(Lit 1)0 0 7(fun a=>a=1)).
 - exact no_solver_sound.
 - apply unknown_read_model.
 - exact unknown_read_bounded.
 - intros x F; contradiction.
 - constructor; [exact I|constructor].
 - apply unknown_read_heap.
 - intros a H; exact H.
 - reflexivity.
 - discriminate.
 - reflexivity.
Qed.
