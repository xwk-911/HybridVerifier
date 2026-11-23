From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes ResourceProduction
 QuantifiedAssertions QuantifiedSupport ProductionBinders ProduceCPS SourceArgumentCompilation GuardedResourceViews.
Import ListNotations.
Set Implicit Arguments.
Definition same_permission (p q:permission) :=forall a,p a<->q a.
Definition permission_closure (F:permission->Prop) p :=exists q,same_permission p q /\F q.
Lemma closure_equivalent F p q : same_permission p q ->permission_closure F p ->permission_closure F q.
Proof. intros Equal[r[E H]]; exists r; split; [intro a; rewrite <-(Equal a); apply E|exact H]. Qed.
Lemma closure_or F G p : permission_closure(fun p=>F p \/G p)p <->permission_closure F p \/permission_closure G p.
Proof. unfold permission_closure; firstorder. Qed.
Lemma closure_sep F G p :
 permission_closure(fun p=>exists pa pb,disjoint pa pb /\joins pa pb p /\F pa /\G pb)p <->
 exists pa pb,disjoint pa pb /\joins pa pb p /\permission_closure F pa /\permission_closure G pb.
Proof.
 split.
 - intros[q[E[pa[pb[D[J[A B]]]]]]]; exists pa,pb; split; [exact D|].
   split; [intro a; rewrite(E a); apply J|]. split; [exists pa|exists pb]; split; [intro a; reflexivity|exact A|intro a; reflexivity|exact B].
 - intros[pa[pb[D[J[[qa[Ea A]][qb[Eb B]]]]]]]; exists p; split; [intro a; reflexivity|].
   exists qa,qb; split.
   + intros a H K; apply(D a); [apply Ea,H|apply Eb,K].
   + split; [intro a; rewrite(J a),(Ea a),(Eb a); reflexivity|auto].
Qed.
Lemma resource_singleton_closure pred rho r m p :
 heap_meaning pred rho[r]m p <->permission_closure(resource_meaning pred rho r m)p.
Proof.
 split.
 - intros[pr[pt[D[J[R Empty]]]]]; exists pr; split; [|exact R]. intro a; rewrite(J a); split; [intros[H|F]; [exact H|exfalso; exact(Empty a F)]|auto].
 - intros[q[E R]]; exists q,(fun _=>False); split; [intros a H F; contradiction|].
   split; [intro a; rewrite(E a); tauto|split; [exact R|intros a F; contradiction]].
Qed.
Lemma resource_heap_append pred rho left right m p :
 heap_meaning pred rho(left++right)m p <->
 exists pa pb,disjoint pa pb /\joins pa pb p /\heap_meaning pred rho left m pa /\heap_meaning pred rho right m pb.
Proof.
 split.
 - intro Heap; destruct(@heap_append_split pred rho left right m p Heap)as[pa[pb[A[B[D J]]]]]; exists pa,pb; auto.
 - intros[pa[pb[D[J[A B]]]]]; destruct(@heap_join pred rho left right m pa pb A B D)as[q[Heap Join]].
   eapply heap_footprint_equivalent; [|exact Heap]. intro a; rewrite(Join a),(J a); reflexivity.
Qed.
Record resource_case := ResourceCase {case_resources:list resource; case_relation:list nat->Prop;case_terms:list term}.
Definition case_meaning pred rho m c p :=case_relation c(terms_denote rho(case_terms c)) /\heap_meaning pred rho(case_resources c)m p.
Definition cases_meaning pred rho m cases p :=exists c,In c cases /\case_meaning pred rho m c p.
Definition case_vars c :=flat_map resource_vars(case_resources c)++terms_vars(case_terms c).
Lemma case_footprint_equivalent pred rho m c p q :same_permission p q ->case_meaning pred rho m c p ->case_meaning pred rho m c q.
Proof. intros Equal[Guard Heap]; split; [exact Guard|eapply heap_footprint_equivalent; eassumption]. Qed.
Definition combine_cases a b :=ResourceCase(case_resources a++case_resources b)
 (fun values=>case_relation a(firstn(length(case_terms a))values) /\case_relation b(skipn(length(case_terms a))values))
 (case_terms a++case_terms b).
Lemma combine_cases_meaning pred rho m a b p :
 case_meaning pred rho m(combine_cases a b)p <->
 exists pa pb,disjoint pa pb /\joins pa pb p /\case_meaning pred rho m a pa /\case_meaning pred rho m b pb.
Proof.
 unfold case_meaning,combine_cases; cbn[case_relation case_terms case_resources].
 unfold terms_denote; rewrite map_app.
 replace(length(case_terms a))with(length(map(denote rho)(case_terms a)))by(apply length_map).
 rewrite firstn_app,skipn_app,firstn_all,skipn_all,Nat.sub_diag; cbn; rewrite app_nil_r,resource_heap_append.
 split.
 - intros[[Ga Gb][pa[pb[D[J[A B]]]]]]; exists pa,pb; auto.
 - intros[pa[pb[D[J[[Ga A][Gb B]]]]]]; split; [auto|exists pa,pb; auto].
Qed.
Definition case_product left right :=flat_map(fun a=>map(combine_cases a)right)left.
Lemma case_product_meaning pred rho m left right p :
 cases_meaning pred rho m(case_product left right)p <->
 exists pa pb,disjoint pa pb /\joins pa pb p /\cases_meaning pred rho m left pa /\cases_meaning pred rho m right pb.
Proof.
 split.
 - intros[c[Member Meaning]]; apply in_flat_map in Member as[a[Ma Member]].
   apply in_map_iff in Member as[b[<- Mb]]; apply combine_cases_meaning in Meaning as[pa[pb[D[J[A B]]]]].
   exists pa,pb; split; [exact D|]. split; [exact J|]. split; [exists a|exists b]; auto.
 - intros[pa[pb[D[J[[a[Ma A]][b[Mb B]]]]]]]; exists(combine_cases a b); split.
   + apply in_flat_map; exists a; split; [exact Ma|apply in_map,Mb].
   + apply combine_cases_meaning; exists pa,pb; auto.
Qed.
Lemma cases_append_meaning pred rho m left right p :
 cases_meaning pred rho m(left++right)p <->cases_meaning pred rho m left p \/cases_meaning pred rho m right p.
Proof. unfold cases_meaning; setoid_rewrite in_app_iff; firstorder. Qed.
Definition case_test guard (positive:bool)c :=ResourceCase(case_resources c)
 (fun values=>match values with []=>False|v::vs=>(if positive then v<>0 else v=0) /\case_relation c vs end)
 (guard::case_terms c).
Lemma case_test_meaning pred rho m guard positive c p :
 case_meaning pred rho m(case_test guard positive c)p <->
 (if positive then denote rho guard<>0 else denote rho guard=0) /\case_meaning pred rho m c p.
Proof. unfold case_meaning,case_test; cbn; tauto. Qed.
Lemma tested_cases_meaning pred rho m guard positive cases p :
 cases_meaning pred rho m(map(case_test guard positive)cases)p <->
 (if positive then denote rho guard<>0 else denote rho guard=0) /\cases_meaning pred rho m cases p.
Proof.
 split.
 - intros[c[Member Meaning]]; apply in_map_iff in Member as[old[<- Member]].
   apply case_test_meaning in Meaning as[Test Meaning]; split; [exact Test|exists old; auto].
 - intros[Test[c[Member Meaning]]]; exists(case_test guard positive c); split; [apply in_map,Member|apply case_test_meaning; auto].
Qed.
Fixpoint guard_valuation names values x :=match names,values with
 |name::ns,v::vs=>if Nat.eq_dec x name then v else guard_valuation ns vs x
 |_,_=>0 end.
Lemma guard_valuation_recovers names rho x :In x names ->guard_valuation names(map rho names)x=rho x.
Proof.
 induction names as[|name ns IH]; cbn; [contradiction|]. intros[<-|Member].
 - destruct(Nat.eq_dec name name); congruence.
 - destruct(Nat.eq_dec x name)as[->|Ne]; [reflexivity|apply IH,Member].
Qed.
Definition pure_resource_case P :=ResourceCase[]
 (fun values=>prop_meaning P(guard_valuation(prop_vars P)values))(map Sym(prop_vars P)).
Lemma pure_case_meaning pred rho m P p :
 case_meaning pred rho m(pure_resource_case P)p <->prop_meaning P rho /\empty p.
Proof.
 unfold case_meaning,pure_resource_case; cbn[case_relation case_resources case_terms heap_meaning].
 unfold terms_denote; rewrite map_map.
 change((prop_meaning P(guard_valuation(prop_vars P)(map rho(prop_vars P))) /\emp m p)<->prop_meaning P rho /\empty p).
 rewrite(prop_stable P(guard_valuation_recovers(prop_vars P)rho)); reflexivity.
Qed.
