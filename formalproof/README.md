# Mechanized semantics

This directory contains the hybrid source semantics and its Rocq development.

- `coq/`: current proof modules, checked in `_CoqProject` order.
- `quality/`: separate updater-obligation models and counterexamples.
- `staging/`: supporting developments outside the main audit.
- `hybrid-qcp-semantics.typ` and `soundness.typ`: mathematical specification and
  scope. The original technical notes and PDFs are retained.

Run the main audit with Coq 8.20.1:

```sh
python3 formalproof/coq/check.py
```

It compiles the listed modules, audits theorem assumptions, and runs `coqchk`.
Historical compiled objects and large audit archives are omitted.

The theorems have explicit premises about the checker, updater, external
contracts, and model interfaces. They do not prove that an LLM satisfies those
premises or that the native C executor implements the model correctly.
