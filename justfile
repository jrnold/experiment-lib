# ExperimentLib task runner.
# Lint baseline recipes delegate to .pre-commit-config.yaml; Lean recipes use lake-locked.sh.

# List available tasks
default:
    @just --list

# --- Lint baseline ---

# Install the git hooks (pre-commit and pre-push)
[group('lint')]
setup:
    prek install

# Every check, including the slow pre-push ones
[group('lint')]
lint:
    prek run --all-files
    prek run --all-files --hook-stage pre-push

# Apply fixes: formatters, then ruff's and typos' safe fixes
[group('lint')]
fix:
    -prek run --all-files
    -ruff check --fix .
    -typos --write-changes

# Run one hook on every file, e.g. `just hook typos`
[group('lint')]
hook id:
    prek run {{ id }} --all-files

# --- Lean ---

# Build the library, or specific Lean targets, under the lake lock
[group('lean')]
build *targets:
    scripts/lake-locked.sh build {{ targets }}

# Build one paper's Paper.lean, e.g. `just build-paper Wald1945`
[group('lean')]
build-paper folder:
    scripts/lake-locked.sh build ExperimentLib.Papers.{{ folder }}.Paper

# Check axioms of tagged aliases (pass paper folder names, or omit for all)
[group('lean')]
axcheck *folders:
    scripts/axcheck.sh {{ if folders == "" { "--all" } else { folders } }}

# Run PaperLib's linter and module-system check on a built module
[group('lean')]
paper-lint module:
    scripts/lake-locked.sh exe runLinter --no-build {{ module }}
    scripts/lake-locked.sh exe module-system {{ module }}

# Seed this worktree's .lake/ from another checkout (APFS copy-on-write)
[group('lean')]
seed from:
    scripts/seed-lake.sh {{ from }}

# Search upstream Lean libraries (Mathlib, PaperLib, Causalean, Statlib, LML)
[group('lean')]
find-upstream *args:
    scripts/find-upstream.py {{ args }}

# --- Results index and GitHub Pages ---

# Build the library and regenerate docs/papers.json and .lake/build/results_index.json
[group('pages')]
index: build
    scripts/lake-locked.sh exe results_index

# Regenerate the results index reusing unchanged modules from cache (still rederives axioms)
[group('pages')]
index-fast: build
    RESULTS_INDEX_CACHE=1 scripts/lake-locked.sh exe results_index

# Update per-paper README.md, formalization.yaml, and headers (pass --only Key or --check)
[group('pages')]
package *args:
    python3 tools/papers/package.py {{ args }}

# Render the static results site locally into .lake/build/results-page/
[group('pages')]
render-pages out=".lake/build/results-page":
    uv run -q --with pyyaml python3 tools/index/render_page.py --out {{ out }}

# Render and preview the results page locally
[group('pages')]
serve-pages port="8000": render-pages
    python3 -m http.server {{ port }} --directory .lake/build/results-page

# Render the site, force-push gh-pages, and trigger the GitHub Pages deploy workflow
[group('pages')]
publish-pages *args:
    scripts/publish-pages.sh {{ args }}

# Build, regenerate the results index, and publish the GitHub Pages site
[group('pages')]
deploy-pages: index publish-pages

# --- Tests and proof-check notes ---

# Run Python exact-arithmetic mirror and script tests (pass paths or pytest args)
[group('test')]
test *args="tests":
    uv run -q --with pytest --with scipy --with numpy --with mpmath --with pyyaml \
        pytest {{ args }} -q

# Run outline, coverage, grades, and sketches checks on a paper (--require)
[group('test')]
check-paper folder note:
    uv run -q --with pyyaml python3 scripts/check-note-outline.py --require {{ note }}
    uv run -q --with pyyaml python3 scripts/check-outline-coverage.py \
        --require --folder ExperimentLib/Papers/{{ folder }} {{ note }}
    uv run -q --with pyyaml python3 scripts/check-grades.py \
        --require --folder ExperimentLib/Papers/{{ folder }} {{ note }}
    uv run -q --with pyyaml python3 scripts/check-sketches.py \
        --require --folder ExperimentLib/Papers/{{ folder }} {{ note }}
