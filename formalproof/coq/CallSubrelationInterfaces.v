From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState TemplateCall ReturnCall FiniteExecution
 ProjectedCallRelation CheckedSupportedTemplate.
Set Implicit Arguments.
Definition call_subrelation (small large:function_semantics) :=
 forall fn values before value after,small fn values before value after ->large fn values before value after.
Lemma projected_call_subrelation frame small large :call_subrelation small large ->
 call_subrelation(frame_projected_returns frame small)(frame_projected_returns frame large).
Proof.
 intros Sub fn values before value after[full[returned[Before[Run After]]]].
 exists full,returned; split; [exact Before|]. split; [apply Sub,Run|exact After].
Qed.
Lemma call_updater_subrelation pred nl small large upd :call_subrelation small large ->
 call_updater_sound pred nl(interpreted_call large)upd ->call_updater_sound pred nl(interpreted_call small)upd.
Proof.
 intros Sub Sound code before event after rho w middle written Model Step Write Symbolic.
 eapply Sound; [exact Model|apply Sub,Step|exact Write|exact Symbolic].
Qed.
Lemma call_finiteness_subrelation small large :call_subrelation small large ->
 functions_preserve_finiteness large ->functions_preserve_finiteness small.
Proof. intros Sub Fin fn values before value after Before Run; eapply Fin; [exact Before|apply Sub,Run]. Qed.
Lemma supported_contract_subrelation pred nl demand small large fn protected pre post :
 call_subrelation small large ->supported_source_partial_contract pred nl demand large fn protected pre post ->
 supported_source_partial_contract pred nl demand small fn protected pre post.
Proof.
 intros Sub Contract rho values before logical Owned Pre value after Run.
 eapply Contract; [exact Owned|exact Pre|apply Sub,Run].
Qed.
