# syntax=docker/dockerfile:1.7

FROM golang:1.27-bookworm AS builder

WORKDIR /src

# Install C build toolchain for libpg_query (CGO)
RUN apt-get update \
    && apt-get install -y --no-install-recommends gcc libc6-dev \
    && rm -rf /var/lib/apt/lists/*

COPY go.mod go.sum ./
RUN go mod download

COPY . .
RUN CGO_ENABLED=1 go build -trimpath -ldflags="-s -w" -o /out/eql ./cmd/eql

FROM debian:bookworm-slim

RUN apt-get update \
    && apt-get install -y --no-install-recommends ca-certificates z3 \
    && rm -rf /var/lib/apt/lists/*

COPY --from=builder /out/eql /usr/local/bin/eql

ENTRYPOINT ["eql"]
