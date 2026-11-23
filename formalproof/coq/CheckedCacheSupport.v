From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS.
From HybridQCP Require Import ProjectedUpdaterSupport.
Import ListNotations.
Set Implicit Arguments.
Definition check_cache_support demand context loc log (Q:continuation) :=
 let '(_,logs):=addcheck(with_eta context[])loc(fun rho w=>nl_atoms_supported demand rho w(eta(freeze context)))log in
 Q context logs.
Lemma check_cache_support_keeps demand context loc log Q :preserves_log Q ->forall v,In v log ->In v(snd(check_cache_support demand context loc log Q)).
Proof. intros Keep v Member; apply Keep; right; exact Member. Qed.
Theorem checked_cache_support_reflects pred nl demand context loc log Q final rho w :
 symbolic_models pred rho(freeze context)w ->preserves_log Q ->check_cache_support demand context loc log Q=(true,final) ->
 log_valid pred nl final ->nl_atoms_supported demand rho w(eta(freeze context)).
Proof.
 intros Model Keep Run Valid.
 set(vc:=HVC loc(freeze(with_eta context[]))(fun rho w=>nl_atoms_supported demand rho w(eta(freeze context)))).
 change(Q context(vc::log)=(true,final))in Run.
 pose proof(Keep context(vc::log)vc(or_introl eq_refl))as Member; rewrite Run in Member; cbn in Member.
 apply Forall_forall with(x:=vc)in Valid; [|exact Member].
 apply(Valid rho w); eapply reattach_updated_nl; [exact Model|constructor].
Qed.
