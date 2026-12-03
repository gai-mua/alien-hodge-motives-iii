#!/usr/bin/env bash
set -eu
lake exe cache get
lake build
lake env lean MUTArthur.lean
lake env lean MUTKernel.lean
echo 'all files checked'
