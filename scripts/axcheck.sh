#!/bin/zsh
# Print the axioms used by every alias in one or more papers' Paper.lean.
# Usage: scripts/axcheck.sh <Folder> [<Folder> ...]   (ExperimentLib/Papers/<Folder>/Paper.lean)
#        scripts/axcheck.sh --all                     (every paper folder)
# Pass: every alias depends only on propext, Classical.choice, Quot.sound; no sorryAx.
# All folders are checked in one `lean` run, so the shared imports load once: checking every
# paper takes a few minutes instead of half an hour with one run per folder.
# Takes the lake lock itself (via lake-locked.sh); don't wrap it in the lock.
set -u
P=${0:A:h:h}
if [[ ${1:-} == --all ]]; then
  folders=(${(f)"$(cd $P/ExperimentLib/Papers && for d in *(/); do
    [[ -f $d/Paper.lean ]] && echo $d; done)"})
else
  folders=("$@")
fi
(( ${#folders} )) || { echo "usage: $0 <Folder>... | --all" >&2; exit 2; }
out=$P/.lake/axcheck-$$.lean
map=$P/.lake/axcheck-$$.map
: > $map
{ for d in $folders; do echo "import ExperimentLib.Papers.$d.Paper"; done
  for d in $folders; do
    f=$P/ExperimentLib/Papers/$d/Paper.lean
    [[ -f $f ]] || { echo "no such paper folder: $d" >&2; continue; }
    # The namespace open at the first alias: join the `namespace` lines before it.
    ns=$(awk '/^alias [^ ]+ :=/{exit} /^namespace /{n = n (n ? "." : "") $2}
      /^end /{sub(/\.?[^.]*$/, "", n)} END{print n}' $f)
    grep -E '^alias [^ ]+ :=' $f | awk '{print $2}' | sort -u | while read a; do
      echo "#print axioms $ns.$a"; echo "$ns.$a $d" >> $map; done
  done; } > $out
$P/scripts/lake-locked.sh env lean $out > $out.out 2>&1
rc=$?
python3 - $out.out $map $rc <<'EOF'
import re, sys, collections
text, mapping, rc = open(sys.argv[1]).read(), sys.argv[2], int(sys.argv[3])
folder = dict(line.split() for line in open(mapping) if line.strip())
ok = {"propext", "Classical.choice", "Quot.sound"}
seen, bad = collections.Counter(), collections.defaultdict(list)
pat = r"'(\S+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
for name, axs in re.findall(pat, text):
    d = folder.get(name, "?")
    seen[d] += 1
    extra = sorted({a.strip() for a in axs.replace("\n", " ").split(",") if a.strip()} - ok)
    if extra:
        bad[d].append(f"{name}: {', '.join(extra)}")
expected = collections.Counter(folder.values())
for d in sorted(expected):
    status = "FAIL" if bad[d] or seen[d] != expected[d] else "ok"
    print(f"{status} {d}: {seen[d]}/{expected[d]} aliases")
    for b in bad[d]:
        print(f"    {b}")
errors = [l for l in text.splitlines() if "error:" in l]
for l in errors[:20]:
    print(l)
fails = sum(1 for d in expected if bad[d] or seen[d] != expected[d])
print(f"rc={rc} folders={len(expected)} aliases={sum(seen.values())} failed={fails}")
sys.exit(1 if rc or fails or errors else 0)
EOF
st=$?
rm -f $out $out.out $map
exit $st
