# Evaluation Datasets

Place cleaned initial task inputs here (C source, public entry contract, and required math definitions; no groundtruth proofs or private reference solutions):

- `dataset/rq1/`: Multi-function C tasks with known specification bugs for RQ1 localization (referenced by `manifests/rq1_cases.json`).
- `dataset/verdict/`: Cleaned multi-function C benchmarks for RQ2/RQ3 Verdict end-to-end parallel verification (referenced by `manifests/verdict_cases.json`).

Note: Large generated datasets or intermediate Coq artifacts should stay ignored via `.gitignore`.
