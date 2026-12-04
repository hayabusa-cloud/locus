#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
export GOWORK=off GOTOOLCHAIN=local

check_go() {
  local format
  go version
  format=$(gofmt -l .)
  if [[ -n "$format" ]]; then
    printf 'Unformatted Go files:\n%s\n' "$format" >&2
    return 1
  fi
  go mod tidy -diff
  go vet ./...
  go test -race -timeout 120s "$@" ./...
}

check_lean() {
  cd proofs
  local pin version
  local -a lake_command
  pin=$(< lean-toolchain)
  if [[ -n "${LAKE:-}" ]]; then
    lake_command=("$LAKE")
  else
    # elan run without --install requires an already installed toolchain.
    lake_command=(elan run "$pin" lake)
  fi
  version=$("${lake_command[@]}" env lean --version)
  if [[ "$version" != *"version ${pin##*:v},"* ]]; then
    printf 'Expected %s; found %s\n' "$pin" "$version" >&2
    return 1
  fi
  printf '%s\n' "$version"
  "${lake_command[@]}" build
  "${lake_command[@]}" env lean -DwarningAsError=true Claims.lean
}

case "${1-}" in
  '') check_go; check_lean ;;
  go) shift; check_go "$@" ;;
  lean) check_lean ;;
  *) printf 'usage: bash verify.sh [go [test flags] | lean]\n' >&2; exit 2 ;;
esac
