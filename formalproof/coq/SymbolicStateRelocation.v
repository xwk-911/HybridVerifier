From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes
 FreshSymbolRelocation ReadSeedRelocation ResourceRelocationMeaning.
Import ListNotations.
Set Implicit Arguments.
Definition relocation_index start offset x := if x <? start then x else offset+x.
Definition relocate_sprop (start offset:nat) (P:sprop) :sprop.
Proof.
 refine (@CertifiedSProp (map (relocation_index start offset) (prop_vars P))
   (fun rho=>prop_meaning P (relocation_pullback start offset rho)) _ (prop_ground P) _).
 - intros rho rho' Agree; apply prop_stable; intros x Member.
   apply Agree; exact (in_map (relocation_index start offset) (prop_vars P) x Member).
 - intros b Ground rho; apply prop_ground_valid, Ground.
Defined.
Definition relocate_nl start offset n := NLAtom (nl_id n) (map (relocate_value start offset) (nl_args n)).
Definition relocate_binding start offset (xt:nat*term) := (fst xt,relocate_value start offset (snd xt)).
Definition relocate_snapshot start offset s := Snapshot (isHybrid s)
 (map (relocate_nl start offset) (eta s))
 (map (relocate_resource start offset) (h s))
 (map (relocate_resource start offset) (hopt s))
 (map (relocate_binding start offset) (gamma s))
 (map (relocate_sprop start offset) (pi s)).
Definition relocate_vc start offset v := HVC (location v)
 (relocate_snapshot start offset (antecedent v))
 (fun rho w=>vc_goal v (relocation_pullback start offset rho) w).
Definition relocate_state start offset s := State (relocate_snapshot start offset (freeze s))
 (map (relocate_vc start offset) (vcs s)).
Lemma relocated_path_conditions ps start offset rho :
 Forall (fun P=>prop_meaning P rho) (map (relocate_sprop start offset) ps) <->
 Forall (fun P=>prop_meaning P (relocation_pullback start offset rho)) ps.
Proof. rewrite Forall_map; reflexivity. Qed.
Lemma relocated_environment gamma start offset rho env :
 env_matches rho (map (relocate_binding start offset) gamma) env <->
 env_matches (relocation_pullback start offset rho) gamma env.
Proof.
 unfold env_matches; induction gamma as[|[x t] rest IH]; cbn; [split; intros; constructor|].
 rewrite !Forall_cons_iff; cbn; rewrite relocated_value_denote, IH; reflexivity.
Qed.
Lemma relocated_nl_meaning n start offset nl rho w :
 nl_holds nl rho (relocate_nl start offset n) w <->
 nl_holds nl (relocation_pullback start offset rho) n w.
Proof. change (nl (nl_id n) (terms_denote rho (map (relocate_value start offset) (nl_args n))) w <->
 nl (nl_id n) (terms_denote (relocation_pullback start offset rho) (nl_args n)) w).
 rewrite relocated_terms_denote; reflexivity. Qed.
Lemma relocated_nl_list ns start offset nl rho w :
 Forall (fun n=>nl_holds nl rho n w) (map (relocate_nl start offset) ns) <->
 Forall (fun n=>nl_holds nl (relocation_pullback start offset rho) n w) ns.
Proof.
 induction ns; cbn; [split; intros; constructor|].
 rewrite !Forall_cons_iff, relocated_nl_meaning, IHns; reflexivity.
Qed.
Lemma relocated_optimistic_heap rs start offset pred rho w :
 Forall (fun r=>holds_in (resource_meaning pred rho r) w) (map (relocate_resource start offset) rs) <->
 Forall (fun r=>holds_in (resource_meaning pred (relocation_pullback start offset rho) r) w) rs.
Proof.
 induction rs; cbn; [split; intros; constructor|].
 rewrite !Forall_cons_iff, IHrs; unfold holds_in.
 setoid_rewrite relocated_resource_meaning; reflexivity.
Qed.
Theorem relocated_snapshot_model s start offset pred nl rho w :
 snapshot_models pred nl rho (relocate_snapshot start offset s) w <->
 snapshot_models pred nl (relocation_pullback start offset rho) s w.
Proof.
 unfold snapshot_models, relocate_snapshot; cbn.
 rewrite relocated_optimistic_heap, relocated_environment, relocated_path_conditions, relocated_nl_list.
 unfold holds_in; setoid_rewrite relocated_heap_meaning; reflexivity.
Qed.
Theorem relocated_state_model s start offset pred nl rho w :
 models pred nl rho (relocate_state start offset s) w <->
 models pred nl (relocation_pullback start offset rho) s w.
Proof. apply relocated_snapshot_model. Qed.
Theorem relocated_state_realizes s start offset pred nl rho w :
 models pred nl (relocation_valuation start offset rho) (relocate_state start offset s) w <->
 models pred nl rho s w.
Proof.
 rewrite relocated_state_model; apply snapshot_agree.
 intros x Member; apply relocation_valuation_recovers.
Qed.
Theorem relocated_vc_valid v start offset pred nl :
 vc_valid pred nl v -> vc_valid pred nl (relocate_vc start offset v).
Proof.
 intros Valid rho w Model; apply Valid.
 apply (relocated_snapshot_model (antecedent v) start offset pred nl rho w), Model.
Qed.
Theorem relocated_log_valid log start offset pred nl :
 log_valid pred nl log -> log_valid pred nl (map (relocate_vc start offset) log).
Proof.
 unfold log_valid; intro Valid; induction Valid; cbn; constructor; [apply relocated_vc_valid,H|exact IHValid].
Qed.
Theorem relocated_solver_answer check ps P start offset :
 symcheck_sound check ->
 check (map (relocate_sprop start offset) ps) (relocate_sprop start offset P)=true ->
 forall rho, Forall (fun F=>prop_meaning F rho) ps -> prop_meaning P rho.
Proof.
 intros Sound Accepted rho Path.
 assert (Forall (fun F=>prop_meaning F (relocation_valuation start offset rho))
   (map (relocate_sprop start offset) ps)) as Shifted.
 { apply relocated_path_conditions. eapply Forall_impl; [|exact Path].
   intros F Holds; apply (proj2 (prop_stable F
     (fun x _=>relocation_valuation_recovers start offset rho x))); exact Holds. }
 pose proof (Sound _ _ Accepted _ Shifted) as Result.
 change (prop_meaning P (relocation_pullback start offset (relocation_valuation start offset rho))) in Result.
 apply (proj1 (prop_stable P (fun x _=>relocation_valuation_recovers start offset rho x))), Result.
Qed.
From HybridQCP Require Import PredicateConsume ResourceProduction.
Lemma relocate_state_with_heaps s hs opt start offset :
 relocate_state start offset (with_heaps s hs opt)=
 with_heaps (relocate_state start offset s)
 (map (relocate_resource start offset) hs) (map (relocate_resource start offset) opt).
Proof. reflexivity. Qed.
Lemma relocate_state_add_resources s rs start offset :
 relocate_state start offset (add_resources s rs)=
 add_resources (relocate_state start offset s) (map (relocate_resource start offset) rs).
Proof. unfold add_resources; rewrite relocate_state_with_heaps; cbn; rewrite map_app; reflexivity. Qed.
Lemma relocate_state_with_pi s ps start offset :
 relocate_state start offset (with_pi s ps)=
 with_pi (relocate_state start offset s) (map (relocate_sprop start offset) ps).
Proof. reflexivity. Qed.
Lemma relocated_value_realizes t start offset rho :
 denote (relocation_valuation start offset rho) (relocate_value start offset t)=denote rho t.
Proof.
 rewrite relocated_value_denote; apply term_agree.
 intros x Member; apply relocation_valuation_recovers.
Qed.
