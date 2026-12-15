#!/usr/bin/env bash
# Render the results page and publish it to GitHub Pages.
#
# Renders tools/index/render_page.py into .lake/build/results-page/, commits that folder as the
# only commit of the `gh-pages` branch (force-pushed, so the branch never grows), and runs the
# `pages` workflow, which deploys the branch. Source links on the page point at HEAD, so HEAD must
# be committed and pushed, and the full index must come from it:
#
#   scripts/lake-locked.sh build && scripts/lake-locked.sh exe results_index
#   scripts/publish-pages.sh            # or --no-deploy to push the branch only
set -euo pipefail

root=$(git rev-parse --show-toplevel)
cd "${root}"
deploy=1
if [[ ${1-} == --no-deploy ]]; then
  deploy=0
fi

head=$(git rev-parse HEAD)
remotes=$(git branch -r --contains "${head}")
if [[ ${remotes} != *origin/* ]]; then
  echo "error: HEAD ${head:0:8} is not on origin; push it first (source links point at it)" >&2
  exit 1
fi
dirty=$(git status --porcelain -- ExperimentLib tools/index docs/papers.json)
if [[ -n ${dirty} ]]; then
  echo "error: uncommitted changes under ExperimentLib/, tools/index/ or docs/papers.json" >&2
  exit 1
fi

site=${root}/.lake/build/results-page
rm -rf "${site}"
uv run -q --with pyyaml python3 tools/index/render_page.py --out "${site}"
touch "${site}/.nojekyll"

gitdir=$(git rev-parse --absolute-git-dir)
index=$(mktemp)
trap 'rm -f "${index}"' EXIT
rm -f "${index}"
cd "${site}"
GIT_INDEX_FILE=${index} git --git-dir="${gitdir}" --work-tree=. add -A .
tree=$(GIT_INDEX_FILE=${index} git --git-dir="${gitdir}" write-tree)
cd "${root}"
commit=$(git commit-tree "${tree}" -m "Results page for ${head:0:8}")
git push --force origin "${commit}:refs/heads/gh-pages"
echo "pushed gh-pages at ${commit:0:8} (page for ${head:0:8})"

if ((deploy)); then
  gh workflow run pages.yml --ref main
  echo "started the pages workflow; follow it with: gh run list -w pages -L1"
fi
