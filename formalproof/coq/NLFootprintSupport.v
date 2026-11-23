From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState QuantifiedAssertions MixedAssertions
 MemoryFrame PredicateFormulaLocality SourceExamples.
Import ListNotations.
Set Implicit Arguments.
Definition nl_demand :=nat->list nat->list nat.
(* A declaration says which addresses suffice to preserve this NL observation.
   Both worlds must own those addresses and agree there. Local bindings are
   deliberately unrestricted; an NL inspecting them needs a richer certificate. *)
Definition nl_demand_sound(nl:nl_interpretation)(demand:nl_demand) :=forall id args w w',
 Forall(wperm w)(demand id args) ->Forall(wperm w')(demand id args) ->
 memory_agrees(fun a=>In a(demand id args))(wmem w)(wmem w') ->nl id args w ->nl id args w'.
Definition supported_nl nl(demand:nl_demand)(owned:permission) :nl_interpretation :=
 fun id args w=>nl id args w /\Forall owned(demand id args).
Definition mixed_supported pred nl demand rho env w f owned :=
 mixed_meaning pred(supported_nl nl demand owned)rho env w f owned.
Theorem mixed_nl_world_map f :forall pred nl nl' rho env w w' protected p,
 predicates_local pred ->memory_agrees protected(wmem w)(wmem w') ->subperm p protected ->
 (forall id args,nl id args w ->nl' id args w') ->
 mixed_meaning pred nl rho env w f p ->mixed_meaning pred nl' rho env w' f p.
Proof.
 induction f as[f|id args f|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb];
 intros pred nl nl' rho env w w' protected p Local Mem Sub NL Meaning; cbn in *.
 - apply(@formula_assertion_local f pred rho env Local(wmem w)(wmem w')p); [intros address Own; apply Mem,Sub,Own|exact Meaning].
 - destruct(eval_qterms rho env args); [|contradiction]. destruct Meaning as[Condition Body]; split; [apply NL,Condition|].
   apply(@formula_assertion_local f pred rho env Local(wmem w)(wmem w')p); [intros address Own; apply Mem,Sub,Own|exact Body].
 - destruct Meaning as[pa[pb[D[J[A B]]]]]; exists pa,pb; split; [exact D|]. split; [exact J|]. split.
   + eapply IHa; [exact Local|exact Mem|intros address Own; apply Sub,J; left; exact Own|exact NL|exact A].
   + eapply IHb; [exact Local|exact Mem|intros address Own; apply Sub,J; right; exact Own|exact NL|exact B].
 - destruct Meaning as[A|B]; [left; eapply IHa|right; eapply IHb]; eassumption.
 - destruct Meaning as[v Body]; exists v; eapply IH; eassumption.
 - destruct(eval_qterm rho env g)as[v|]; [destruct(Nat.eqb v 0); [eapply IHb|eapply IHa]; eassumption|contradiction].
Qed.
Theorem mixed_supported_restrict pred nl demand rho env w f p :
 predicates_local pred ->nl_demand_sound nl demand ->subperm p(wperm w) ->
 mixed_supported pred nl demand rho env w f p ->
 mixed_meaning pred nl rho env(World(wmem w)p(fun _=>None))f p.
Proof.
 intros Local Demand Sub Body; eapply mixed_nl_world_map; [exact Local| | | |exact Body].
 - intros address Own; reflexivity.
 - intros address Own; exact Own.
 - intros id args[Condition Support]; apply(Demand id args w(World(wmem w)p(fun _=>None))).
   + apply Forall_forall; intros a Member; apply Sub; rewrite Forall_forall in Support; apply Support,Member.
   + exact Support.
   + intros a Member; reflexivity.
   + exact Condition.
Qed.
Theorem mixed_supported_forget pred nl demand rho env w f p :predicates_local pred ->
 mixed_supported pred nl demand rho env w f p ->mixed_meaning pred nl rho env w f p.
Proof.
 intros Local Body; eapply mixed_nl_world_map; [exact Local| | | |exact Body].
 - intros address Own; reflexivity.
 - intros address Own; exact Own.
 - intros id args[Condition Support]; exact Condition.
Qed.
Definition read_nl_demand :nl_demand :=fun _ args=>match args with[a]=>[a]|_=>[]end.
Theorem read_nl_demand_sound :nl_demand_sound read_nl read_nl_demand.
Proof.
 intros id args w w' Old New Mem; destruct args as[|a[|extra rest]]; cbn; try tauto.
 intros[Own[Nonzero[v Cell]]]; split; [inversion New; assumption|]. split; [exact Nonzero|].
 exists v; rewrite <-Mem; [exact Cell|left; reflexivity].
Qed.
