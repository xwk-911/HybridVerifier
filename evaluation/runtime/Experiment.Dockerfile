ARG BASE_IMAGE=qcp-hybrid-isolated:20260909
FROM ${BASE_IMAGE}
USER root
WORKDIR /opt/hybridverifier
COPY hybridverifier/ ./
ARG JOBS
RUN python3 scripts/build_libraries.py --jobs "$JOBS" || (tail -80 .build/libraries.log && exit 1)
COPY public/SpecHelpers.v Rocq/examples/LLM_bench/Codeforces/
RUN coqc $(cat _CoqProject) Rocq/examples/LLM_bench/Codeforces/SpecHelpers.v
COPY public/*.h public/*.strategies /opt/evaluation/include/
COPY hybrid_updater_limit.py ./scripts/
COPY skills/ /opt/evaluation/skills/
COPY verification_client.py /opt/evaluation/
COPY agent/ /opt/agent/
RUN ln -s /opt/hybridverifier/scripts/run_symexec.py /usr/local/bin/HybridVerifier
ENV PYTHONDONTWRITEBYTECODE=1 PATH=/opt/agent:/opt/opam/system/bin:/usr/local/bin:/usr/bin:/bin
WORKDIR /workspace
CMD ["/bin/bash"]
