From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
From HybridQCP Require Import ReadSourceInstantiation ReadInstantiationProperties ReadInstantiationCompilation CertifiedTaggedSourceConsume CertifiedTaggedSourceExit.
From HybridQCP Require Import TaggedSourceInstantiation.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import TaggedSourceContinuation TaggedSourceTreeFootprints.
From HybridQCP Require Import TaggedSourceScopedTransfer.
Definition resuming_scoped_tagged_source_transfer pred nl specs selected scope_env body rho w start logical private reads Q :=exists rho' next out ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\
 subperm(read_logical_permission logical(union_perm logical private)reads)(wperm w) /\
 symbolic_models pred rho'(freeze out)(transfer w(read_logical_permission logical(union_perm logical private)reads)) /\
 heap_wf(freeze out) /\hopt(freeze out)=[] /\heap_meaning pred rho'(h(freeze out))(wmem w)private /\
 subperm private(wperm(transfer w(read_logical_permission logical(union_perm logical private)reads))) /\
 Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf /\
 tagged_tree_scoped_heap selected pred nl specs rho' scope_env body(h(freeze out))(wmem w)private.
Lemma scoped_tagged_source_transfer_resumes pred nl specs selected scope_env body rho w start logical private reads Q :
 scoped_tagged_source_transfer pred nl specs selected scope_env body rho w start logical private reads(fun out ll=>Q(tagged_continuation_bound start out)out ll) ->
 resuming_scoped_tagged_source_transfer pred nl specs selected scope_env body rho w start logical private reads Q.
Proof.
 intros(rho' & out & ll & lf & Agree & Sub & Model & Wf & Empty & Private & Retained & Run & VL & VF & Scope).
 destruct(tagged_continuation_bounded start out)as[Le Bound].
 exists rho',(tagged_continuation_bound start out),out,ll,lf.
 split; [exact Agree|]; split; [exact Le|]; split; [exact Bound|]; split; [exact Sub|]; split; [exact Model|];
 split; [exact Wf|]; split; [exact Empty|]; split; [exact Private|]; split; [exact Retained|]; split; [exact Run|]; split; [exact VL|]; split; assumption.
Qed.
