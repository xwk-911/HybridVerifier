# Build from HybridVerifier repository root:
#   docker build -f evaluation/runtime/Experiment.Dockerfile -t hybridverifier-eval:latest .
ARG COQ_IMAGE=coqorg/coq:8.20.1-ocaml-4.13.1-flambda
FROM ${COQ_IMAGE}

USER root
RUN if ! command -v python3 >/dev/null || ! command -v make >/dev/null; then \
      apt-get update && apt-get install -y --no-install-recommends python3 make \
      && rm -rf /var/lib/apt/lists/*; fi

WORKDIR /opt/hybridverifier
COPY _CoqProject Makefile* ./
COPY linux-binary/ ./linux-binary/
COPY Rocq/ ./Rocq/
COPY scripts/ ./scripts/
COPY .agents/ ./.agents/
COPY evaluation/skills/ /opt/evaluation/skills/
COPY evaluation/runtime/verification_client.py /opt/evaluation/verification_client.py

RUN python3 scripts/build_libraries.py --jobs 2 \
 && mkdir -p /tools /workspace \
 && printf '#!/bin/sh\nexec python3 /opt/evaluation/verification_client.py "$@"\n' > /tools/symexec \
 && chmod +x /tools/symexec /opt/evaluation/verification_client.py \
 && ln -sf /tools/symexec /usr/local/bin/symexec

ENV PYTHONDONTWRITEBYTECODE=1
ENV HYBRIDVERIFIER_ROOT=/opt/hybridverifier
ENV PATH=/tools:/opt/opam/system/bin:/usr/local/bin:/usr/bin:/bin

WORKDIR /workspace
CMD ["/bin/bash"]
