#!/bin/zsh
# Check every alias in one or more papers' Paper.lean: its axioms, whether its hypotheses are
# visibly contradictory, and whether a sequence statement's label has a satisfiability witness.
# Usage: scripts/axcheck.sh [--require-witness] <Folder> [<Folder> ...]
#        scripts/axcheck.sh [--require-witness] --all      (every paper folder)
# Pass:
# - every alias depends only on propext, Classical.choice, Quot.sound; no sorryAx;
# - no alias is vacuous by scripts/vacuity-probe.lean (its hypotheses at n = 0 or n = 1 let
#   linarith, simp_all or norm_num prove False);
# - every label tagged asStated, conditional, corrected or partialProof that has an alias about
#   a sequence (a binder `ℕ → _`, a hypothesis `∀ n : ℕ, _`, or `atTop` on ℕ) has a
#   `paper_witness`. This fails for folders not yet in docs/papers.json, and for every folder
#   with --require-witness; otherwise a missing witness is printed as a warning.
# All folders are checked in one `lean` run, so the shared imports load once: checking every
# paper takes a few minutes instead of half an hour with one run per folder.
# Takes the lake lock itself (via lake-locked.sh); don't wrap it in the lock.
set -u
P=${0:A:h:h}
reqwit=0
if [[ ${1:-} == --require-witness ]]; then reqwit=1; shift; fi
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
  echo "import Mathlib.Tactic.Linarith"; echo "import Mathlib.Tactic.NormNum"
  echo "set_option maxHeartbeats 40000"
  cat $P/scripts/vacuity-probe.lean
  for d in $folders; do
    f=$P/ExperimentLib/Papers/$d/Paper.lean
    [[ -f $f ]] || { echo "no such paper folder: $d" >&2; continue; }
    # The namespace open at the first alias: join the `namespace` lines before it.
    ns=$(awk '/^alias [^ ]+ :=/{exit} /^namespace /{n = n (n ? "." : "") $2}
      /^end /{sub(/\.?[^.]*$/, "", n)} END{print n}' $f)
    grep -E '^alias [^ ]+ :=' $f | awk '{print $2}' | sort -u | while read a; do
      echo "#print axioms $ns.$a"; echo "#vacuity_probe $ns.$a"; echo "$ns.$a $d" >> $map; done
  done; } > $out
$P/scripts/lake-locked.sh env lean $out > $out.out 2>&1
rc=$?
python3 - $out.out $map $rc $reqwit $P <<'EOF'
import json, re, sys, collections
text, mapping, rc = open(sys.argv[1]).read(), sys.argv[2], int(sys.argv[3])
reqwit, root = sys.argv[4] == "1", sys.argv[5]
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
# Vacuity probe and witness rule.
probe = {n: (v == "1", s == "1") for n, v, s in
         re.findall(r"PROBE (\S+) vacuous=([01]) seq=([01])", text)}
indexed = set()
try:
    for p in json.load(open(f"{root}/docs/papers.json"))["papers"]:
        indexed.update(f.rsplit("/", 1)[-1] for f in p.get("folders", []))
except (OSError, ValueError, KeyError):
    pass
claim = {"asStated", "conditional", "corrected", "partialProof"}
vac_fail = wit_fail = 0
for d in sorted(expected):
    src = open(f"{root}/ExperimentLib/Papers/{d}/Paper.lean").read()
    witnessed = {l for a in re.findall(r"@\[paper_witness((?:\s+\"[^\"]*\")+)\s*\]", src)
                 for l in re.findall(r'"([^"]*)"', a)}
    labels = collections.defaultdict(list)
    for lab, attrs, alias in re.findall(
            r'@\[paper_result\s+"([^"]+)"([^\]]*)\]\s*alias\s+(\S+)\s*:=', src):
        m = re.search(r"verdict\s*:=\s*\.?(\w+)", attrs)
        labels[lab].append((alias, m.group(1) if m else "asStated"))
    names = {n.rsplit(".", 1)[-1]: n for n, f in folder.items() if f == d}
    for n, f in folder.items():
        if f == d and n not in probe:
            print(f"FAIL {d}: vacuity probe gave no result for {n}")
            vac_fail += 1
        elif f == d and probe[n][0]:
            print(f"FAIL {d}: {n} is vacuous: its hypotheses at n = 0 or n = 1 prove False")
            vac_fail += 1
    strict = reqwit or d not in indexed
    for lab, al in sorted(labels.items()):
        seqs = [a for a, v in al if v in claim and probe.get(names.get(a, ""), (0, 0))[1]]
        if seqs and lab not in witnessed:
            tag = "FAIL" if strict else "warn"
            print(f"{tag} {d}: \"{lab}\" is about a sequence ({', '.join(seqs)}) "
                  f"but has no paper_witness")
            wit_fail += strict
errors = [l for l in text.splitlines() if "error:" in l]
for l in errors[:20]:
    print(l)
fails = sum(1 for d in expected if bad[d] or seen[d] != expected[d])
print(f"rc={rc} folders={len(expected)} aliases={sum(seen.values())} failed={fails} "
      f"vacuous={vac_fail} missing_witness={wit_fail}")
sys.exit(1 if rc or fails or errors or vac_fail or wit_fail else 0)
EOF
st=$?
rm -f $out $out.out $map
exit $st
