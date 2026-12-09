#!/bin/sh
# Build the library and audit its axioms. Needs `lake` (elan) on PATH.
set -eu
cd "$(dirname "$0")"
lake build
lake env lean Audit.lean
