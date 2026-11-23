ARG COQ_IMAGE=coqorg/coq:8.20.1-ocaml-4.13.1-flambda
FROM ${COQ_IMAGE}
USER root
RUN if ! command -v python3 >/dev/null || ! command -v make >/dev/null; then \
      apt-get update && apt-get install -y --no-install-recommends python3 make \
      && rm -rf /var/lib/apt/lists/*; fi
WORKDIR /opt/hybridverifier
COPY . .
RUN python3 scripts/build_libraries.py --jobs 2
CMD ["/bin/bash"]
