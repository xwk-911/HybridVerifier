From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState MemoryFrame ScopeExitCPS FiniteExecution DeclarationCPS.
Import ListNotations.
Set Implicit Arguments.
Definition parameter_slot_live w(slot:nat*nat) :=
 wperm w(fst slot) /\fst slot<>0 /\exists contents,wmem w(fst slot)=Some(snd slot,contents).
Definition restore_caller_environment w saved :=World(wmem w)(wperm w)saved.
Inductive parameters_cleanup :world->list(nat*nat)->cenv->world->Prop :=
 | Cleanup_nil w saved :parameters_cleanup w[]saved(restore_caller_environment w saved)
 | Cleanup_cons w middle after address T rest saved :concrete_leave w address T saved middle ->
   parameters_cleanup middle rest saved after ->parameters_cleanup w((address,T)::rest)saved after.
Lemma live_slot_after_release w address saved other T :other<>address ->parameter_slot_live w(other,T) ->
 parameter_slot_live(released_world w address saved)(other,T).
Proof.
 intros Distinct[Owned[Nonzero[contents Cell]]]; cbn in *.
 split; [split; assumption|]. split; [exact Nonzero|]. exists contents.
 change(released_memory(wmem w)address other=Some(T,contents)); unfold released_memory; destruct(Nat.eq_dec other address); [contradiction|exact Cell].
Qed.
Theorem parameters_cleanup_progress slots w saved :NoDup(map fst slots) ->Forall(parameter_slot_live w)slots ->
 exists after,parameters_cleanup w slots saved after.
Proof.
 revert w; induction slots as[|[address T]rest IH]; intros w Unique Live.
 - exists(restore_caller_environment w saved); constructor.
 - inversion Unique as[|a xs Fresh RestUnique]; subst.
   inversion Live as[|slot slots Head Tail]; subst.
   destruct Head as[Owned[Nonzero[contents Cell]]].
   assert(Forall(parameter_slot_live(released_world w address saved))rest)as RestLive.
   { apply Forall_forall; intros[other U]Member; apply live_slot_after_release.
     - intro Equal; subst other; apply Fresh; apply in_map_iff; exists(address,U); auto.
     - apply Forall_forall with(x:=(other,U))in Tail; assumption. }
   destruct(IH(released_world w address saved)RestUnique RestLive)as[after Cleanup].
   exists after; econstructor; [eapply Concrete_leave; eassumption|exact Cleanup].
Qed.
Theorem parameters_cleanup_environment w slots saved after :parameters_cleanup w slots saved after ->wenv after=saved.
Proof. intro Cleanup; induction Cleanup; [reflexivity|exact IHCleanup]. Qed.
Theorem parameters_cleanup_permissions w slots saved after :parameters_cleanup w slots saved after ->
 forall a,wperm after a <->wperm w a /\~In a(map fst slots).
Proof.
 intro Cleanup; induction Cleanup; intro a.
 - cbn; tauto.
 - rewrite IHCleanup; inversion H; subst; cbn; unfold without; intuition congruence.
Qed.
Theorem parameters_cleanup_memory w slots saved after :parameters_cleanup w slots saved after ->
 forall a,~In a(map fst slots) ->wmem after a=wmem w a.
Proof.
 intro Cleanup; induction Cleanup; intros a Outside; [reflexivity|].
 rewrite IHCleanup; [|cbn in Outside; tauto]. inversion H; subst; cbn; unfold released_memory.
 destruct(Nat.eq_dec a address); [subst a; exfalso; apply Outside; left; reflexivity|reflexivity].
Qed.
Theorem parameters_cleanup_frame w slots saved after frame :parameters_cleanup w slots saved after ->
 subperm frame(wperm w) ->disjoint frame(fun a=>In a(map fst slots)) ->
 subperm frame(wperm after) /\memory_agrees frame(wmem w)(wmem after).
Proof.
 intros Cleanup Sub Apart; split.
 - intros a Own; apply(parameters_cleanup_permissions Cleanup a); split; [apply Sub,Own|exact(Apart a Own)].
 - intros a Own; symmetry; apply(parameters_cleanup_memory Cleanup a); exact(Apart a Own).
Qed.
Theorem parameters_cleanup_finite w slots saved after :parameters_cleanup w slots saved after ->finite_world w ->finite_world after.
Proof.
 intro Cleanup; induction Cleanup; intro Fin.
 - exact Fin.
 - apply IHCleanup; inversion H; subst; apply leave_keeps_finiteness,Fin.
Qed.

Lemma live_slot_before_release w address saved slot :parameter_slot_live(released_world w address saved)slot ->parameter_slot_live w slot.
Proof.
 destruct slot as[other T]; intros[[Own Distinct][Nonzero[contents Cell]]].
 split; [exact Own|]. split; [exact Nonzero|]. exists contents.
 change(released_memory(wmem w)address other=Some(T,contents))in Cell.
 unfold released_memory in Cell; destruct(Nat.eq_dec other address); [contradiction|exact Cell].
Qed.
Theorem parameters_cleanup_requires_live w slots saved after :parameters_cleanup w slots saved after ->
 Forall(parameter_slot_live w)slots.
Proof.
 intro Cleanup; induction Cleanup; [constructor|].
 inversion H; subst; constructor.
 - split; [assumption|]. split; [assumption|eexists; eassumption].
 - eapply Forall_impl; [|exact IHCleanup]. intros slot Live; eapply live_slot_before_release; exact Live.
Qed.
Theorem parameters_cleanup_exists_iff slots w saved :NoDup(map fst slots) ->
 ((exists after,parameters_cleanup w slots saved after) <->Forall(parameter_slot_live w)slots).
Proof.
 intro Unique; split.
 - intros[after Cleanup]; exact(parameters_cleanup_requires_live Cleanup).
 - intro Live; apply parameters_cleanup_progress; assumption.
Qed.
