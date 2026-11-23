From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes ResourceProduction
 QuantifiedAssertions QuantifiedSupport ProductionBinders ElaborationClosure SourceArgumentCompilation SharedResourceCompilation
 ReadArguments GroupedReadArguments ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadResourceSeeds.
Import ListNotations.
Set Implicit Arguments.
Definition fresh_read_parameters start count :=map Sym(seq start count).
Lemma fresh_read_parameters_length start count :length(fresh_read_parameters start count)=count.
Proof. unfold fresh_read_parameters; rewrite length_map,length_seq; reflexivity. Qed.
Lemma fresh_read_parameters_bounded start count :below(start+count)(terms_vars(fresh_read_parameters start count)).
Proof.
 intros x Member; unfold terms_vars in Member; apply in_flat_map in Member as[t[Mt X]].
 apply in_map_iff in Mt as[y[<- Y]]; destruct X as[<-|[]]; apply in_seq in Y; lia.
Qed.
Theorem fresh_read_parameters_realize start rho values :
 terms_denote(env_valuation start rho values)(fresh_read_parameters start(length values))=values.
Proof.
 unfold terms_denote,fresh_read_parameters; rewrite map_map; apply nth_error_ext; intro i.
 rewrite nth_error_map,nth_error_seq; destruct(i<?length values)eqn:E; cbn.
 - unfold env_valuation; assert((start+i<?start)=false)as Low by(apply Nat.ltb_ge; lia).
   rewrite Low; replace(start+i-start)with i by lia; symmetry; apply nth_error_nth'; apply Nat.ltb_lt,E.
 - symmetry; apply nth_error_None; apply Nat.ltb_ge,E.
Qed.
Definition read_seed_parameters c start :=fresh_read_parameters start(length(read_case_arguments c)).
Definition read_seed_next c start :=start+length(read_case_arguments c).
Definition prepare_read_seed c start :=read_case_seed c(read_seed_parameters c start).
Theorem source_case_has_seed pred nl rho w c start logical_owned :read_case_meaning pred nl rho[]w c logical_owned ->
 exists values rho' rs,
 length values=length(read_case_arguments c) /\agrees_below start rho rho' /\
 arguments_evaluate rho[]w(read_case_arguments c)values /\read_case_values pred nl w c values logical_owned /\
 terms_denote rho'(read_seed_parameters c start)=values /\prepare_read_seed c start=Some rs /\
 read_case_constraints nl w c values /\heap_meaning pred rho' rs(wmem w)logical_owned.
Proof.
 intro Source; apply read_case_arguments_meaning in Source as[values[Eval Meaning]].
 pose proof(@arguments_length rho[]w(read_case_arguments c)values Eval)as Length.
 set(rho':=env_valuation start rho values).
 assert(terms_denote rho'(read_seed_parameters c start)=values)as Values.
 { unfold read_seed_parameters; rewrite Length; apply fresh_read_parameters_realize. }
 rewrite <-Values in Meaning; destruct(@read_case_seed_complete c(read_seed_parameters c start)pred nl rho' w logical_owned Meaning)as[rs[Run[Tests Heap]]].
 exists values,rho',rs; split; [symmetry; exact Length|]. split; [apply env_valuation_agrees|]. split; [exact Eval|]. split; [rewrite <-Values; exact Meaning|].
 split; [exact Values|]. split; [exact Run|]. split; [rewrite Values in Tests; exact Tests|exact Heap].
Qed.
Theorem prepared_read_seed_bounded c start rs :prepare_read_seed c start=Some rs ->below(read_seed_next c start)(flat_map resource_vars rs).
Proof. intro Run; eapply read_case_seed_bounded; [exact Run|apply fresh_read_parameters_bounded]. Qed.
Theorem source_seeded_context_model pred nl rho context w c start logical_owned private_owned :
 models pred nl rho context w ->bounded_state start context ->read_case_meaning pred nl rho[]w c logical_owned ->
 heap_meaning pred rho(h(freeze context))(wmem w)private_owned ->subperm private_owned(wperm w) ->
 subperm logical_owned(wperm w) ->disjoint logical_owned private_owned ->
 exists rho' rs,agrees_below start rho rho' /\prepare_read_seed c start=Some rs /\
 production_frame pred rho' context w rs /\models pred nl rho'(add_resources context rs)w /\
 bounded_state(read_seed_next c start)(add_resources context rs).
Proof.
 intros Model State Source Private SubPrivate SubSource Apart.
 destruct(@source_case_has_seed pred nl rho w c start logical_owned Source)as[values[rho'[rs[Length[Agree[Eval[Result[Values[Run[Tests Heap]]]]]]]]]].
 assert(models pred nl rho' context w)as Model' by(apply(@snapshot_agree pred nl rho rho'(freeze context)w(bounded_agreement State Agree)); exact Model).
 assert(heap_meaning pred rho'(h(freeze context))(wmem w)private_owned)as Private'.
 { apply(@heap_agree pred rho rho'(h(freeze context))(bounded_agreement(bound_h State)Agree)); exact Private. }
 assert(production_frame pred rho' context w rs)as Frame by(exists private_owned,logical_owned; auto).
 exists rho',rs; split; [exact Agree|]. split; [exact Run|]. split; [exact Frame|]. split.
 - apply produce_resources_sound; assumption.
 - apply add_resources_bounded; [apply(@below_mono start(read_seed_next c start)_ ltac:(unfold read_seed_next; lia)),State|apply prepared_read_seed_bounded,Run].
Qed.
