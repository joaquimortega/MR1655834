#!/usr/bin/env bash
# Create a git worktree for an implementation task, sharing the prebuilt Mathlib packages and
# seeding the project build cache.
# Usage: scripts/new_worktree.sh <name>   (creates ../wt-MR1655834/<name> on branch impl/<name>)
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
name="$1"
wt="$(dirname "$root")/wt-MR1655834/$name"
git -C "$root" worktree add -q -b "impl/$name" "$wt" HEAD
mkdir -p "$wt/.lake"
ln -s "$root/.lake/packages" "$wt/.lake/packages"
cp -a "$root/.lake/build" "$wt/.lake/build"
echo "$wt"
