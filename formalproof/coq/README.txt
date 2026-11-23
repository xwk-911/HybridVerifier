Hybrid source semantics
=======================

Run from the repository root:
  python3 formalproof/coq/check.py

Requires Coq 8.20.1 and coqchk. The checker compiles every module listed in
check.py and _CoqProject, audits theorem assumptions, and checks HybridQCP.Audit.

The current model covers mixed contracts, scoped and recursive execution,
resource operations, allocation and explicit interface assumptions. Source
elaboration and correspondence with the native implementation remain outside
the complete proof claim. See ../README.md and ../soundness.typ for scope.

The supplied proof sources are retained without changes to their statements.
Generated objects, old build logs and superseded audit archives are excluded.
