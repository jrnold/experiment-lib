#!/bin/zsh
# Run a lake command under this worktree's lake lock, so concurrent agents don't build at once.
# Usage: scripts/lake-locked.sh build ExperimentLib.Papers.<Folder>.Paper
# The lock is a directory in .lake/ (per worktree). Removed on exit, also on failure or Ctrl-C.
set -u
P=${0:A:h:h}
L=$P/.lake/agent-lake.lock
mkdir -p $P/.lake
until mkdir $L 2>/dev/null; do sleep 5; done
trap 'rmdir $L 2>/dev/null' EXIT INT TERM
export PATH=$HOME/.elan/bin:$PATH
unset GIT_DIR
cd $P
lake "$@"
