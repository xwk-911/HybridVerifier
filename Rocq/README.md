# Rocq libraries

These QCP libraries use **Coq 8.20.1**. Put `coqc`, `coqdep`, and `coqchk` on
your PATH, then run from the repository root:

```sh
python3 scripts/build_libraries.py --jobs 2
```

The build compiles the core libraries and the small shared library set used by
`examples/hybrid`. Generated benchmark proof collections are omitted. The root
`_CoqProject` supplies the logical namespace mappings.

`formalproof/coq` is a separate mechanized development with its own checker.
Compiling these libraries does not verify a C program. Framework assumptions and
QCP's generated automatic-proof trust boundary remain explicit.
