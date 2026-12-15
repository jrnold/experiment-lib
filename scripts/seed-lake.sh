#!/bin/zsh
# Seed this worktree's .lake/ from another worktree's, so a new worktree doesn't clone and
# compile Mathlib, PaperLib and this library from scratch.
# Usage: scripts/seed-lake.sh <other experiment-lib dir>
#   e.g. scripts/seed-lake.sh ~/code/experiment-lib
# Copies .lake/packages and .lake/build as APFS clones (cp -c): instant, and the copies share
# disk blocks with the source until either side rewrites a file, so ~18 GB costs almost nothing.
# Refuses unless both worktrees pin the same toolchain and lake-manifest.json, and refuses to
# overwrite an existing .lake/packages. Lake then rebuilds only modules whose sources differ.
set -eu
P=${0:A:h:h}
S=${1:?usage: $0 <other experiment-lib dir>}
S=${S:A}
[[ -d $S/.lake/packages ]] || { echo "no $S/.lake/packages" >&2; exit 1; }
[[ $S != $P ]] || { echo "source is this worktree" >&2; exit 1; }
cmp -s $S/lean-toolchain $P/lean-toolchain || { echo "lean-toolchain differs" >&2; exit 1; }
cmp -s $S/lake-manifest.json $P/lake-manifest.json \
  || { echo "lake-manifest.json differs; run lake update here instead" >&2; exit 1; }
[[ ! -e $P/.lake/packages ]] || { echo "$P/.lake/packages exists; remove it first" >&2; exit 1; }
if [[ -e $S/.lake/agent-lake.lock ]]; then
  echo "source worktree is building (lock held); try again when it finishes" >&2; exit 1
fi
mkdir -p $P/.lake
cp -c -R $S/.lake/packages $P/.lake/packages
[[ -d $S/.lake/build && ! -e $P/.lake/build ]] && cp -c -R $S/.lake/build $P/.lake/build
echo "seeded $P/.lake from $S"
