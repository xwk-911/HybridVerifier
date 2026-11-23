From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions MixedMatching
 BoundReadExpressions ReadArguments ArgumentCoverage AliasLoad SourceArgumentCompilation GroundChecker RefiningLoad RefiningArguments RefiningHeapOrigin
 RefiningContextNL RefiningPathConsume RefiningWitnesses RefiningExplicitResources RefiningExplicitConsume RefiningPredicateConsume RefiningResourceExposure
 RefiningArgumentExamples RefiningLoadExamples RefiningExplicitExamples SourceExamples.
Import ListNotations.
Definition opaque_pred : pred_interpretation := fun _ _=>sl_or(data_at 1 0 7)(data_at 3 0 8).
Definition nine_nl : nl_interpretation := fun _ values _=>values=[9].
Definition opaque_resources := [Predicate 0 []].
Definition opaque_arguments := [BRead(BValue(QBound 0))1].
Definition opaque_runtime := State(Snapshot true[NLAtom 0[Lit 9]][Predicate 0 [];private_two][][][])[] .
Definition opaque_path := RefiningArgumentPath[Lit 9]0
 (add_resources explicit_private_context opaque_resources)[].
Example opaque_selected_path :
 nth_error(expand_refining_arguments ground_checker(add_resources explicit_private_context opaque_resources)[Lit 2]opaque_arguments 0)0=Some opaque_path.
Proof. reflexivity. Qed.
Definition opaque_consume_run := consume_refining_resources opaque_pred nine_nl conservative_policy ground_checker 0
 explicit_private_context opaque_resources[Lit 2]opaque_arguments 0 0 0[]opaque_runtime(PlanSep PlanAtom PlanAtom)[]
 (fun _ log=>(true,log)).
Definition opaque_consume_log := Eval cbv in snd opaque_consume_run.
Example opaque_consume_success : opaque_consume_run=(true,opaque_consume_log).
Proof. reflexivity. Qed.
Example opaque_consume_clears_uncertified_residual :
 consume_refining_resources opaque_pred nine_nl conservative_policy ground_checker 0
 explicit_private_context opaque_resources[Lit 2]opaque_arguments 0 0 0[]opaque_runtime(PlanSep PlanAtom PlanAtom)[]
 (fun out log=>(match h(freeze out),hopt(freeze out)with [],[]=>true|_,_=>false end,log))=(true,opaque_consume_log).
Proof. reflexivity. Qed.
Lemma opaque_read_certificate : vc_valid opaque_pred nine_nl
 (refining_path_vc opaque_pred nine_nl 0 opaque_runtime 0 opaque_path).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub Heap]].
 exists owned; split; [exact Sub|]. apply open_refining_context_meaning; split; [reflexivity|].
 split; [exact Heap|constructor].
Qed.
Lemma opaque_transfer_certificate : vc_valid opaque_pred nine_nl
 (HVC 0(freeze opaque_runtime)(mixed_goal opaque_pred nine_nl(open_refining_transfer explicit_private_context 0 opaque_path))).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub[pe[po[D[J[Pred Tail]]]]]]].
 exists pe; split; [intros a H; apply Sub,J; left; exact H|].
 apply open_refining_transfer_meaning; split; [reflexivity|]. split.
 - exists pe,(fun _=>False); split; [intros a H F; contradiction|].
   split; [intro a; tauto|split; [exact Pred|intros a F; contradiction]].
 - constructor.
Qed.
Lemma opaque_consume_log_valid : log_valid opaque_pred nine_nl opaque_consume_log.
Proof.
 constructor; [intros rho w Model; constructor|]. constructor.
 - intros rho w Model; destruct(proj1 Model)as[owned[Sub[pe[po[D[J[Pred Tail]]]]]]].
   exists pe; split; [intros a H; apply Sub,J; left; exact H|exact Pred].
 - constructor; [exact opaque_transfer_certificate|].
   constructor; [exact opaque_transfer_certificate|].
   constructor; [exact opaque_read_certificate|constructor].
Qed.
Lemma opaque_private_model rho : models opaque_pred nine_nl rho explicit_private_context explicit_world.
Proof.
 split; [exists(fun a=>a=2); split; [intros a H; right; exact H|exact(explicit_private_heap rho)]|].
 split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Lemma opaque_runtime_model rho : models opaque_pred nine_nl rho opaque_runtime explicit_world.
Proof.
 split.
 - exists(fun a=>a=1 \/a=2); split; [intros a H; exact H|].
   exists(fun a=>a=1),(fun a=>a=2); split; [intros a A B; congruence|].
   split; [intro a; reflexivity|]. split.
   + left; split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
   + exact(explicit_private_heap rho).
 - split; [constructor|]. split; [constructor|]. split; [constructor|].
   constructor; [reflexivity|constructor].
Qed.
Definition opaque_alternative_memory : memory :=fun a=>if Nat.eq_dec a 1 then Some(0,Some 7)
 else if Nat.eq_dec a 3 then Some(0,Some 8)else None.
Lemma opaque_pred_is_not_precise : ~precise(opaque_pred 0 []).
Proof.
 intro Unique.
 assert(opaque_pred 0 [] opaque_alternative_memory(fun a=>a=1))as Left.
 { left; split; [discriminate|]. split; [reflexivity|intro a; reflexivity]. }
 assert(opaque_pred 0 [] opaque_alternative_memory(fun a=>a=3))as Right.
 { right; split; [discriminate|]. split; [reflexivity|intro a; reflexivity]. }
 pose proof(proj1(Unique _ _ _ Left Right 1)eq_refl)as Impossible; discriminate.
Qed.
Local Opaque consume_refining_resources opaque_consume_log.
Theorem opaque_consumption_has_source_model : exists pc out,
 source_argument_nl nine_nl zero_valuation[Lit 2]explicit_world opaque_arguments 0 /\
 symbolic_models opaque_pred zero_valuation(freeze out)(transfer explicit_world pc) /\
 ~wperm(transfer explicit_world pc)1.
Proof.
 destruct(@consume_refining_arbitrary_resources_sound opaque_pred nine_nl zero_valuation conservative_policy ground_checker 0
 explicit_private_context opaque_resources[Lit 2]opaque_arguments 0 0 0[]opaque_runtime explicit_world
 (PlanSep PlanAtom PlanAtom)[](fun _ log=>(true,log))opaque_consume_log
 ground_checker_sound(conservative_policy_sound _)(opaque_runtime_model _)
 ltac:(split; [constructor|discriminate])(opaque_private_model _)
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)
 ltac:(constructor; [cbn; lia|constructor])ltac:(intros s log vc Member; exact Member)
 opaque_consume_success opaque_consume_log_valid)
 as[owned[pc[pe[out[ll[lf[Closed[Frame[Source[Sub[Explicit[Sube[After Rest]]]]]]]]]]]]].
 exists pc,out; split; [exact Source|]. split; [exact After|].
 intros[Own NotTaken]; apply NotTaken,Sube.
 destruct Explicit as[pr[pt[D[J[Pred Tail]]]]]; apply J; left.
 destruct Pred as[[NZ[Memory Foot]]|[NZ[Memory Foot]]]; [apply Foot; reflexivity|discriminate Memory].
Qed.

(* A predicate can hide the very cell read by a source argument. The source
   read is valid, but adding a fresh cell beside the still-folded predicate
   duplicates ownership. This is a coverage obligation, not a soundness axiom. *)
Definition seven_nl : nl_interpretation :=fun _ values _=>values=[7].
Lemma opaque_internal_read_source : source_argument_nl seven_nl zero_valuation[Lit 1]explicit_world[repeated_bound_read]0.
Proof.
 exists[7]; split; [|reflexivity]. constructor; [|constructor].
 eapply BE_read with(p:=1); [apply BE_value; reflexivity|left; reflexivity|discriminate|reflexivity].
Qed.
Theorem opaque_internal_read_not_covered owned :
 ~mixed_meaning opaque_pred seven_nl zero_valuation[]explicit_world
 (compile_refining_resources ground_checker explicit_private_context opaque_resources[Lit 1][repeated_bound_read]0 0)owned.
Proof.
 intro Formula.
 destruct(@compiled_refining_context_partition opaque_pred seven_nl zero_valuation ground_checker
 (add_resources explicit_private_context opaque_resources)explicit_world[Lit 1][repeated_bound_read]0 0 owned
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)
 ltac:(intros x F; cbn in F; contradiction)Formula)
 as[rho'[p[added[retained[Agree[Member[NL[Delta[Base[Old[Apart Join]]]]]]]]]]].
 cbn in Member; destruct Member as[<-|[]].
 assert(added 1)as Fresh.
 { destruct Delta as[pr[pt[D[J[[NZ[Memory Foot]]Tail]]]]]; apply J; left; apply Foot; reflexivity. }
 assert(retained 1)as Hidden.
 { destruct Old as[pr[pt[D[J[Pred Tail]]]]]; apply J; left.
   destruct Pred as[[NZ[Memory Foot]]|[NZ[Memory Foot]]]; [apply Foot; reflexivity|discriminate Memory]. }
 exact(Apart 1 Fresh Hidden).
Qed.
Definition opaque_views := [[Storage(Cell(Lit 1)0(Some(Lit 7)))];[Storage(Cell(Lit 3)0(Some(Lit 8)))]].
Lemma singleton_storage_heap pred rho a T v m p :
 heap_meaning pred rho[Storage(Cell a T(Some v))]m p <->data_at(denote rho a)T(denote rho v)m p.
Proof.
 split.
 - intros[pr[pt[D[J[[NZ[Mem Foot]]Tail]]]]]; split; [exact NZ|]. split; [exact Mem|].
   intro x; split.
   + intro H; apply J in H as[H|F]; [apply Foot; exact H|exfalso; exact(Tail x F)].
   + intro H; apply J; left; apply Foot; exact H.
 - intro Cell; exists p,(fun _=>False); split; [intros x H F; contradiction|].
   split; [intro x; tauto|split; [exact Cell|intros x F; contradiction]].
Qed.
Lemma opaque_views_sound : exposure_sound opaque_pred opaque_resources opaque_views.
Proof.
 intros rho rs Member m p Heap; cbn in Member; destruct Member as[<-|[<-|[]]];
 apply singleton_storage_heap in Heap;
 exists p,(fun _=>False); split; [intros a H F; contradiction| |intros a H F; contradiction|];
 split; try(intro a; tauto); split; try(intros a F; contradiction); [left|right]; exact Heap.
Qed.
Lemma opaque_views_complete : exposure_complete opaque_pred opaque_resources opaque_views.
Proof.
 intros rho m p[pr[pt[D[J[Pred Tail]]]]].
 assert(forall a,p a<->pr a)as Equal by(intro a; rewrite (J a); split; [intros[H|F]; [exact H|exfalso; exact(Tail a F)]|auto]).
 destruct Pred as[[NZ[Mem Foot]]|[NZ[Mem Foot]]].
 - exists[Storage(Cell(Lit 1)0(Some(Lit 7)))]; split; [left; reflexivity|].
   apply singleton_storage_heap; split; [exact NZ|]. split; [exact Mem|intro a; rewrite (Equal a); apply Foot].
 - exists[Storage(Cell(Lit 3)0(Some(Lit 8)))]; split; [right; left; reflexivity|].
   apply singleton_storage_heap; split; [exact NZ|]. split; [exact Mem|intro a; rewrite (Equal a); apply Foot].
Qed.
Lemma opaque_original_frame rho : production_frame opaque_pred rho explicit_private_context explicit_world opaque_resources.
Proof.
 exists(fun a=>a=2),(fun a=>a=1); split; [exact(explicit_private_heap rho)|].
 split.
 - apply(@opaque_views_sound rho [Storage(Cell(Lit 1)0(Some(Lit 7)))]) ; [left; reflexivity|].
   apply singleton_storage_heap; split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
 - split; [intros a A B; congruence|]. split; [intros a H; right; exact H|intros a H; left; exact H].
Qed.
Theorem opaque_internal_read_covered_after_exposure : exists owned,
 mixed_meaning opaque_pred seven_nl zero_valuation[]explicit_world
 (compile_exposed_resources ground_checker explicit_private_context opaque_views[Lit 1][repeated_bound_read]0 0)owned /\
 subperm owned(wperm explicit_world).
Proof.
 eapply source_exposed_resources_compile with(original:=opaque_resources).
 - exact ground_checker_sound.
 - split; [exists(fun a=>a=2); split; [intros a H; right; exact H|exact(explicit_private_heap zero_valuation)]|].
   split; [constructor|]. split; [constructor|]. split; constructor.
 - intros x F; cbn in F; contradiction.
 - repeat constructor; intros x F; cbn in F; contradiction.
 - repeat constructor.
 - intros x F; cbn in F; contradiction.
 - intros x F; cbn in F; contradiction.
 - constructor; [cbn; lia|constructor].
 - repeat constructor.
 - constructor; [exact(Forall_inv shared_bound_arguments_locals)|constructor].
 - exact opaque_views_complete.
 - apply opaque_original_frame.
 - exact opaque_internal_read_source.
Qed.
Definition opaque_exposed_produce := produce_exposed_resources ground_checker explicit_private_context opaque_views
 [Lit 1][repeated_bound_read]0 0[](fun _ _ log=>(true,log)).
Example opaque_exposed_produce_success : opaque_exposed_produce=(true,[]).
Proof. reflexivity. Qed.
Theorem opaque_exposed_produce_has_model : exists rho' next out,
 agrees_below 0 zero_valuation rho' /\bounded_state next out /\models opaque_pred seven_nl rho' out explicit_world.
Proof.
 destruct(@produce_exposed_resources_sound opaque_pred seven_nl zero_valuation ground_checker explicit_private_context explicit_world
 opaque_resources opaque_views[Lit 1][repeated_bound_read]0 0[](fun _ _ log=>(true,log))[]
 ground_checker_sound
 ltac:(split; [exists(fun a=>a=2); split; [intros a H; right; exact H|exact(explicit_private_heap zero_valuation)]|];
   [split; [constructor|]; split; [constructor|]; split; constructor])
 ltac:(split; [constructor|reflexivity])ltac:(intros x F; cbn in F; contradiction)
 ltac:(repeat constructor; intros x F; cbn in F; contradiction)ltac:(repeat constructor)
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)
 ltac:(constructor; [cbn; lia|constructor])ltac:(repeat constructor)
 ltac:(constructor; [exact(Forall_inv shared_bound_arguments_locals)|constructor])
 opaque_views_complete(opaque_original_frame _)opaque_internal_read_source
 ltac:(intros next s log vc Member; exact Member)opaque_exposed_produce_success ltac:(constructor))
 as[rho'[next[out[pout[owned[ll[lf[A[Le[B[Model Rest]]]]]]]]]]].
 exists rho',next,out; auto.
Qed.
