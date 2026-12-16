# Build from the repository root. Only dependency metadata enters the image.
FROM node:22-bookworm-slim@sha256:bb1bfa8eeb0ecbb463fc52f1b689d147b73f53cc57ab6cf0d22eb27504e27070 AS node
FROM rust:1-slim-bookworm@sha256:e7e97f5b70b6b2ddad4aa07a235d2cf56863618ea254483aebf9e93fbac6f3bc AS rust
FROM ubuntu:24.04@sha256:b70dd3c4c01054b2d52f59986b17a9b070612a0a8eee1bc8a8dde885bd120e18

RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    ca-certificates curl gcc git libc6-dev libstdc++6 zstd && rm -rf /var/lib/apt/lists/*
COPY --from=node /usr/local/ /usr/local/
COPY --from=rust /usr/local/rustup/toolchains/1.100.1-x86_64-unknown-linux-gnu/ /opt/rust/
ENV PATH="/opt/lean/bin:/opt/rust/bin:${PATH}"
RUN mkdir /opt/lean && curl -fLsS --retry 3 \
    https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst \
    -o /tmp/lean.tar.zst && \
    echo "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe  /tmp/lean.tar.zst" | sha256sum -c - && \
    tar --zstd -xf /tmp/lean.tar.zst --strip-components=1 -C /opt/lean && rm /tmp/lean.tar.zst && \
    lean --version && lake --version && node --version && rustc --version

USER ubuntu
WORKDIR /home/ubuntu
COPY --chown=ubuntu Cargo.toml Cargo.lock package.json package-lock.json seeds/
RUN cd seeds && mkdir src && touch src/lib.rs && \
    cargo fetch --locked --target x86_64-unknown-linux-gnu && \
    npm ci --ignore-scripts --no-audit --no-fund && rm -rf node_modules
ENV CARGO_NET_OFFLINE=true
