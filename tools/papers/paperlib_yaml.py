# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Builds and writes `formalization.yaml` (v0.4) files, used by package.py.

Copied from PaperLib's `scripts/formalization_yaml.py` at v4.36.0
(https://github.com/google-deepmind/formal-papers), keeping only `build_formalization_record`,
`dump_formalization_yaml` and what they use. PaperLib removed both functions in v4.37.0. The
only change is that the schema is read from the PaperLib package, which still ships it.
"""

from __future__ import annotations

from collections.abc import Collection, Mapping, Sequence
import datetime
import functools
import html
import json
from pathlib import Path
import re
from typing import Any
import unicodedata
import urllib.parse

SCHEMA_VERSION = "v0.4"


UPSTREAM_DISPATCHER_SCHEMA_URL = (
    "https://raw.githubusercontent.com/mathlib-initiative/"
    "formalization.yaml/main/schema/formalization.schema.json"
)


VENDORED_SCHEMA_PATH = (
    Path(__file__).resolve().parents[2]
    / ".lake/packages/PaperLib/scripts/schema/formalization.v0.4.schema.json"
)


# Exact 17-value canonical source license allowlist for Formal Papers `v0.4`.
CANONICAL_SOURCE_LICENSES: tuple[str, ...] = (
    "CC-BY-4.0", "CC-BY-3.0", "CC0-1.0", "CC-PDDC", "CC-PDM-1.0",
    "Apache-2.0", "MIT", "LicenseRef-PublicDomain",
    "CC-BY-SA-4.0", "CC-BY-SA-3.0", "CC-BY-NC-4.0", "CC-BY-NC-SA-4.0",
    "CC-BY-NC-ND-4.0", "CC-BY-ND-4.0",
    "LicenseRef-arXiv-nonexclusive-distrib-1.0",
    "LicenseRef-arXiv-assumed-1991-2003",
    "LicenseRef-AllRightsReserved",
)


# Extended legacy/permissive SPDX identifiers (older CC 2.5/2.0/1.0 and BSD variants).
EXTENDED_CANONICAL_SOURCE_LICENSES: tuple[str, ...] = (
    "CC-BY-2.5", "CC-BY-2.0", "CC-BY-1.0", "CC-BY-SA-2.5", "CC-BY-SA-2.0",
    "CC-BY-NC-3.0", "CC-BY-NC-2.5", "CC-BY-NC-2.0",
    "CC-BY-NC-SA-3.0", "CC-BY-NC-SA-2.5", "CC-BY-NC-SA-2.0",
    "CC-BY-NC-ND-3.0", "CC-BY-NC-ND-2.5", "CC-BY-NC-ND-2.0",
    "CC-BY-ND-3.0", "CC-BY-ND-2.5", "CC-BY-ND-2.0",
    "BSD-2-Clause", "BSD-3-Clause", "0BSD",
)


CANONICAL_KNOWN_LICENSES: frozenset[str] = frozenset(
    (*CANONICAL_SOURCE_LICENSES, *EXTENDED_CANONICAL_SOURCE_LICENSES)
)


APACHE2_EXPORT_ELIGIBLE_LICENSES: frozenset[str] = frozenset({
    "CC-BY-4.0", "CC-BY-3.0", "CC-BY-2.5", "CC-BY-2.0", "CC-BY-1.0",
    "CC0-1.0", "CC-PDDC", "CC-PDM-1.0", "Apache-2.0", "MIT",
    "BSD-2-Clause", "BSD-3-Clause", "0BSD", "LicenseRef-PublicDomain",
})


# Conservative US copyright cutoff (`1930` inclusive): strictly pre-1931 only.
PRE_1931_PUBLIC_DOMAIN_MAX_YEAR = 1930


CC_ATTRIBUTION_LICENSES: frozenset[str] = frozenset(
    lic for lic in CANONICAL_KNOWN_LICENSES if lic.startswith("CC-BY-")
)


CC_SHARE_ALIKE_LICENSES: frozenset[str] = frozenset(
    lic for lic in CC_ATTRIBUTION_LICENSES if "-SA-" in lic
)


ALLOWED_INTAKE_LICENSES: frozenset[str] = (
    APACHE2_EXPORT_ELIGIBLE_LICENSES
    | CC_SHARE_ALIKE_LICENSES
    | frozenset(lic for lic in CC_ATTRIBUTION_LICENSES if lic.startswith("CC-BY-ND-"))
    | frozenset({
        "LicenseRef-arXiv-nonexclusive-distrib-1.0",
        "LicenseRef-arXiv-assumed-1991-2003",
    })
)


_CC_KIND_VERSIONS: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("BY", ("4.0", "3.0", "2.5", "2.0", "1.0")),
    ("BY-SA", ("4.0", "3.0", "2.5", "2.0")),
    ("BY-NC", ("4.0", "3.0", "2.5", "2.0")),
    ("BY-NC-SA", ("4.0", "3.0", "2.5", "2.0")),
    ("BY-NC-ND", ("4.0", "3.0", "2.5", "2.0")),
    ("BY-ND", ("4.0", "3.0", "2.5", "2.0")),
)


CANONICAL_LICENSE_URLS: dict[str, str] = {
    **{
        f"CC-{kind}-{ver}": f"https://creativecommons.org/licenses/{kind.lower()}/{ver}/"
        for kind, vers in _CC_KIND_VERSIONS
        for ver in vers
    },
    "CC0-1.0": "https://creativecommons.org/publicdomain/zero/1.0/",
    "CC-PDDC": "https://creativecommons.org/licenses/publicdomain/",
    "CC-PDM-1.0": "https://creativecommons.org/publicdomain/mark/1.0/",
    "Apache-2.0": "https://www.apache.org/licenses/LICENSE-2.0",
    "MIT": "https://opensource.org/licenses/MIT",
    "BSD-2-Clause": "https://opensource.org/licenses/BSD-2-Clause",
    "BSD-3-Clause": "https://opensource.org/licenses/BSD-3-Clause",
    "0BSD": "https://opensource.org/license/0bsd",
    "LicenseRef-arXiv-nonexclusive-distrib-1.0": (
        "https://arxiv.org/licenses/nonexclusive-distrib/1.0/"
    ),
    "LicenseRef-arXiv-assumed-1991-2003": "https://arxiv.org/licenses/assumed-1991-2003/",
}


CANONICAL_SOURCE_TYPES: tuple[str, ...] = ("article", "book", "other")


CANONICAL_SOURCE_CATEGORIES: tuple[str, ...] = ("arxiv", "journals", "books", "other")


CANONICAL_SOURCE_RELATIONSHIPS: tuple[str, ...] = (
    "formalizes", "adapts", "independently-proves", "background", "other",
)


CANONICAL_AUTHOR_ENDORSEMENTS: tuple[str, ...] = (
    "participated", "endorsed", "no-response", "not-contacted", "declined", "n/a", "other",
)


CANONICAL_RELATED_RELATIONSHIPS: tuple[str, ...] = (
    "builds-on", "adapts", "independent", "supersedes", "other",
)


CANONICAL_AUTOMATION_METHODS: tuple[str, ...] = (
    "manual", "copilot", "agent", "autonomous", "other",
)


CANONICAL_REVIEW_STATUSES: tuple[str, ...] = (
    "unchecked", "agent-reviewed", "self-assessed", "peer-reviewed", "author-verified", "other",
)


CANONICAL_REPOSITORY_ROLES: tuple[str, ...] = ("substantive-development", "thin-wrapper")


DEFAULT_PROJECT_AUTHORS: tuple[str, ...] = ("Google DeepMind",)


DEFAULT_PROJECT_LICENSE = "Apache-2.0"


DEFAULT_AUTOMATION_MODELS: tuple[str, ...] = ("Gemini 4",)


DEFAULT_RELATED_FORMALIZATIONS: tuple[dict[str, str], ...] = (
    {"id": "https://github.com/google-deepmind/formal-papers", "relationship": "builds-on"},
    {"id": "https://github.com/leanprover-community/mathlib4", "relationship": "builds-on"},
    {"id": "https://github.com/TauCetiProject/TauCeti", "relationship": "builds-on"},
)


MIN_SOURCE_YEAR = -4000  # Negative integers denote BCE years (0 is disallowed).


MIN_ISO_DATE_YEAR = 1500


MAX_SOURCE_YEAR = 2100


ASSUMED_PRE_2004_CUTOFF = "2004-02-01"


FORBIDDEN_INTERNAL_KEYS: frozenset[str] = frozenset({
    "main_tex", "apache2_release_eligible", "license_notes", "canonical_year_note",
    "override_reason", "exclude_reason", "paper_license_override",
    "paper_license_override_spdx", "paper_license_override_raw", "triage_bucket",
    "quarantined", "withdrawn", "held_pending_clarification", "protected_from_prune",
    "unit_id", "tarball_path", "staged_version", "latest_version", "latest_size",
    "latest_source_type", "staged_tex_language", "license_redistribution",
    "license_attribution", "lean_attribution_header", "readme_attribution_markdown",
    "tex_files", "intake_files", "prior_dir", "source_dir", "lean_dir", "paper_meta_dir",
})


FORBIDDEN_INTERNAL_KEY_PREFIXES: tuple[str, ...] = (
    "internal_", "cns_", "borg_", "worker_", "s3_", "gcs_",
)


# Closed key allowlists (in canonical serialization order) for Formal Papers `v0.4`.
_PATH_KEY_ORDERS: dict[tuple[str, ...], tuple[str, ...]] = {
    (): (
        "version", "project", "repository", "sources", "classification",
        "related_formalizations", "automation", "status", "fidelity",
        "review", "alignment", "acknowledgements",
    ),
    ("project",): (
        "name", "description", "authors", "responsible_maintainers",
        "license", "url", "lean_toolchain",
    ),
    ("repository",): ("role", "substantive_formalization"),
    ("repository", "substantive_formalization"): ("id", "revision"),
    ("sources", "[]"): (
        "title", "authors", "contributors", "id", "type", "relationship",
        "license", "license_url", "author_endorsement", "year", "url",
        "source_category", "arxiv", "arxiv_version", "submitted_date",
        "updated_date", "doi", "isbn", "venue", "language", "location", "note",
    ),
    ("sources", "[]", "contributors", "[]"): ("name", "role"),
    ("classification",): ("arxiv", "msc2020"),
    ("related_formalizations", "[]"): ("id", "name", "relationship", "url", "note"),
    ("automation",): ("methods", "spend_usd", "notes"),
    ("automation", "methods", "[]"): (
        "method", "models", "framework", "tool_setup", "cost", "prompting_notes",
    ),
    ("automation", "methods", "[]", "cost"): ("wall_time", "spend_usd", "hardware"),
    ("status",): ("scope", "axioms", "sorry_count", "sorry_in_definitions", "main_results"),
    ("status", "main_results", "[]"): (
        "declaration", "file", "sorry_count", "comparator_config", "literature_dependencies",
    ),
    ("status", "main_results", "[]", "literature_dependencies", "[]"): ("statement", "source"),
    ("fidelity",): ("divergences",),
    ("review",): ("status", "reviewers", "notes"),
}


_HTTP_URL_RE = re.compile(r"^https?://[^\s<>\"'`]+$")


_ARXIV_ID_RE = re.compile(r"^(?:\d{4}\.\d{4,5}|[a-z-]+(?:\.[A-Z]{2})?/\d{7})$")


_ARXIV_VERSION_RE = re.compile(r"^v[1-9]\d*$")


_ISO_DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")


_DOI_RE = re.compile(r"^10\.\d{4,9}/[^\s<>\"',;]+(?:[\s,;]+10\.\d{4,9}/[^\s<>\"',;]+)*$")


_ISBN_RE = re.compile(r"^(?:97[89][- ]?)?[0-9][- 0-9]{7,15}[0-9Xx]$")


_LANGUAGE_RE = re.compile(r"^[a-z]{2,3}(?:-[A-Za-z0-9]{2,8})*$")


_ARXIV_CATEGORY_RE = re.compile(r"^[a-z]{1,12}(?:-[a-z]{1,12})?(?:\.[A-Za-z-]{2,16})?$")


_MSC2020_RE = re.compile(r"^\d{2}(?:-\d{2}|[A-Z](?:\d{2}|xx|XX))?$")


_PLACEHOLDER_AUTHOR_RE = re.compile(
    r"^(?:unknown(?:\s+authors?)?|tbd|tba|todo|n/?a|none|anonymous|arxiv(?:\.org)?|"
    r"the\s+authors?|author(?:\(s\)|s)?|\?+|-+)$",
    re.IGNORECASE,
)


_FORBIDDEN_CTRL_RE = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f]")


# UTF-8-as-Latin-1 / cp1252 / cp1251 mojibake patterns.
_CONT_CLASS = (
    "[\x80-\xbf\u0152\u0153\u0160\u0161\u0178\u017d\u017e\u0192\u02c6\u02dc"
    "\u2013\u2014\u2018\u2019\u201a\u201c\u201d\u201e\u2020\u2021"
    "\u2022\u2026\u2030\u2039\u203a\u20ac\u2122]"
)


_MOJIBAKE_LATIN1_RE = re.compile(
    rf"(?:[\xc2\xc3\xc4\xc5\xc6\xce\xcf\xd0\xd1]{_CONT_CLASS}"
    rf"|\xe2[\u20ac\u02c6\u2030\u0160\u2020\u2021\x80-\x9f]{_CONT_CLASS}"
    rf"|[\xe3-\xe9]{_CONT_CLASS}{_CONT_CLASS})"
)


_MOJIBAKE_CP1251_RE = re.compile(
    r"(?:\u0420[\u0400-\u043f\u0450-\u045f\u0090-\u00bf\u2018-\u203a\u2116]"
    r"|\u0421[\u0400-\u040f\u0440-\u045f\u0080-\u008f\u2018-\u203a]){3,}"
)


class FormalizationYamlError(ValueError):
  """Raised when YAML parsing, normalization, or schema validation fails."""


def _collapse_ws(val: str) -> str:
  return re.sub(r"\s+", " ", (val or "").strip())


def _is_nonempty_str(val: Any) -> bool:
  return isinstance(val, str) and bool(val.strip())


def _is_strict_int(val: Any) -> bool:
  return isinstance(val, int) and not isinstance(val, bool)


def _is_strict_number(val: Any) -> bool:
  return isinstance(val, (int, float)) and not isinstance(val, bool)


def _is_forbidden_internal_key(key: str) -> bool:
  kl = key.strip().lower()
  return kl in FORBIDDEN_INTERNAL_KEYS or kl.startswith(FORBIDDEN_INTERNAL_KEY_PREFIXES)


def _find_mojibake(text: str) -> str | None:
  if "\ufffd" in text:
    return "U+FFFD replacement character"
  if m := _FORBIDDEN_CTRL_RE.search(text):
    return f"control character U+{ord(m.group(0)):04X}"
  if m := _MOJIBAKE_LATIN1_RE.search(text):
    return f"UTF-8/Latin-1-cp1252 mojibake {m.group(0)!r}"
  if m := _MOJIBAKE_CP1251_RE.search(text):
    return f"UTF-8/cp1251 double-encoded Cyrillic mojibake {m.group(0)!r}"
  return None


_LICENSE_CANONICAL_LOWER: dict[str, str] = {
    lic.lower(): lic for lic in sorted(CANONICAL_KNOWN_LICENSES)
}


_LICENSE_ALIAS_MAP: dict[str, str] = {
    **_LICENSE_CANONICAL_LOWER,
    **{
        alias: f"CC-{kind}-{ver}"
        for kind, vers in _CC_KIND_VERSIONS
        for ver in vers
        for alias in (
            f"cc {kind.lower()} {ver}",
            f"cc {kind.lower().replace('-', ' ')} {ver}",
            f"cc-{kind.lower()} {ver}",
        )
    },
    "cc0": "CC0-1.0", "cc0 1.0": "CC0-1.0", "cc-0": "CC0-1.0", "cc-0-1.0": "CC0-1.0",
    "cc-pd": "CC-PDDC", "cc pd": "CC-PDDC", "cc pddc": "CC-PDDC",
    "cc public domain": "CC-PDDC", "publicdomain": "CC-PDDC",
    "cc-pdm": "CC-PDM-1.0", "cc pdm 1.0": "CC-PDM-1.0", "pdm-1.0": "CC-PDM-1.0",
    "apache 2.0": "Apache-2.0", "apache-2": "Apache-2.0", "apache license 2.0": "Apache-2.0",
    "mit license": "MIT",
    "pd": "LicenseRef-PublicDomain", "public-domain": "LicenseRef-PublicDomain",
    "public domain": "LicenseRef-PublicDomain",
    "arxiv-1.0": "LicenseRef-arXiv-nonexclusive-distrib-1.0",
    "arxiv 1.0": "LicenseRef-arXiv-nonexclusive-distrib-1.0",
    "arxiv-nonexclusive-distrib-1.0": "LicenseRef-arXiv-nonexclusive-distrib-1.0",
    "nonexclusive-distrib-1.0": "LicenseRef-arXiv-nonexclusive-distrib-1.0",
    "arxiv nonexclusive-distrib 1.0": "LicenseRef-arXiv-nonexclusive-distrib-1.0",
    "arxiv-assumed-1991-2003": "LicenseRef-arXiv-assumed-1991-2003",
    "assumed-1991-2003": "LicenseRef-arXiv-assumed-1991-2003",
    "arxiv assumed 1991-2003": "LicenseRef-arXiv-assumed-1991-2003",
    "arr": "LicenseRef-AllRightsReserved",
    "all-rights-reserved": "LicenseRef-AllRightsReserved",
    "all rights reserved": "LicenseRef-AllRightsReserved",
    "proprietary": "LicenseRef-AllRightsReserved",
    "unknown-unverified": "LicenseRef-AllRightsReserved",
}


def _normalize_url_host_path(raw: str) -> str:
  if not (cleaned := raw.strip()):
    return ""
  parsed = urllib.parse.urlparse(cleaned)
  if parsed.scheme in ("http", "https") and parsed.netloc:
    host, path = parsed.netloc.lower(), parsed.path
  else:
    host, _, path = re.sub(r"^https?://", "", cleaned, flags=re.IGNORECASE).partition("/")
    host = host.lower()
  host = host.removeprefix("www.")
  norm_path = re.sub(r"/{2,}", "/", path.strip("/")).lower()
  if host == "creativecommons.org":
    norm_path = re.sub(r"/(?:legalcode|deed)(?:\.[a-z0-9_-]+)?$", "", norm_path)
  elif host == "spdx.org":
    norm_path = norm_path.removesuffix(".html")
  return f"{host}/{norm_path}" if norm_path else host


_LICENSE_URL_PATH_MAP: dict[str, str] = {
    **{_normalize_url_host_path(url): spdx for spdx, url in CANONICAL_LICENSE_URLS.items()},
    "opensource.org/license/bsd-2-clause": "BSD-2-Clause",
    "opensource.org/license/bsd-3-clause": "BSD-3-Clause",
    "opensource.org/licenses/0bsd": "0BSD",
    "creativecommons.org/publicdomain/certification/1.0": "CC-PDDC",
    "creativecommons.org/publicdomain/certification": "CC-PDDC",
    "apache.org/licenses/license-2.0.html": "Apache-2.0",
    "apache.org/licenses/license-2.0.txt": "Apache-2.0",
    "opensource.org/licenses/apache-2.0": "Apache-2.0",
    "opensource.org/license/apache-2-0": "Apache-2.0",
    "opensource.org/license/mit": "MIT",
    "mit-license.org": "MIT",
}


def _match_single_license_token(raw: str) -> str | None:
  if not (cleaned := _collapse_ws(raw)):
    return None
  if hit := _LICENSE_ALIAS_MAP.get(cleaned.lower()):
    return hit
  hp = _normalize_url_host_path(cleaned)
  if hit := _LICENSE_URL_PATH_MAP.get(hp):
    return hit
  if hp.startswith("spdx.org/licenses/"):
    return _LICENSE_CANONICAL_LOWER.get(hp.removeprefix("spdx.org/licenses/"))
  return None


def normalize_license_to_v04(
    raw_license: str = "",
    license_url: str = "",
    submitted_date: str = "",
    year: int | None = None,
) -> str:
  """Maps a license URL, SPDX ID, or legacy label to a canonical `v0.4` value."""
  lic_raw, url_raw = (raw_license or "").strip(), (license_url or "").strip()
  from_lic = _match_single_license_token(lic_raw) if lic_raw else None
  from_url = _match_single_license_token(url_raw) if url_raw else None
  if from_lic and from_url and from_lic != from_url:
    raise FormalizationYamlError(
        f"Conflicting license {lic_raw!r} ({from_lic}) and license_url {url_raw!r} ({from_url})."
    )
  if resolved := (from_lic or from_url):
    return resolved
  if not lic_raw and not url_raw:
    sd = (submitted_date or "").strip()
    if (_ISO_DATE_RE.match(sd) and "1991-01-01" <= sd < ASSUMED_PRE_2004_CUTOFF) or (
        _is_strict_int(year) and year is not None and 1991 <= year <= 2003
    ):
      return "LicenseRef-arXiv-assumed-1991-2003"
    raise FormalizationYamlError(
        "Missing source license (provide a canonical v0.4 license or license_url)."
    )
  raise FormalizationYamlError(
      f"Unrecognized or non-canonical source license: raw_license={lic_raw!r}, "
      f"license_url={url_raw!r}. Allowed values: {', '.join(CANONICAL_SOURCE_LICENSES)}."
  )


def canonical_license_url_for_v04(spdx: str, raw_license_url: str = "") -> str:
  """Returns canonical `https://` license URL for `spdx` (or `''` when none exists)."""
  if url := CANONICAL_LICENSE_URLS.get(spdx):
    return url
  cleaned = (raw_license_url or "").strip()
  return cleaned if _HTTP_URL_RE.match(cleaned) else ""


def is_allowed_source_license(spdx: str) -> bool:
  """Returns True iff `spdx` is allowed by Formal Papers intake policy."""
  return spdx in ALLOWED_INTAKE_LICENSES


def requires_cc_attribution(spdx: str) -> bool:
  """Returns True iff `spdx` is a Creative Commons `CC-BY*` license."""
  return spdx in CC_ATTRIBUTION_LICENSES


def validate_public_domain_source_entry(
    src: Mapping[str, Any],
    *,
    field_prefix: str = "$.sources[0]",
    slug: str = "",
    index: int = 0,
) -> list[str]:
  """Validates `LicenseRef-PublicDomain`: non-arXiv source with integer `year <= 1930`."""
  if src.get("license") != "LicenseRef-PublicDomain":
    return []
  out: list[str] = []
  is_arxiv = (
      str(src.get("source_category") or "").strip().lower() == "arxiv"
      or "arxiv" in src
      or "arxiv_version" in src
      or str(src.get("id") or "").strip().lower().startswith("arxiv:")
      or "arxiv.org/" in str(src.get("url") or "").strip().lower()
      or (index == 0 and slug.strip().lower().startswith("arxiv-"))
  )
  if is_arxiv:
    out.append(
        f"{field_prefix}.license: `LicenseRef-PublicDomain` is invalid for arXiv "
        "sources (requires `source_category != 'arxiv'` and no `arxiv` field; "
        "use `CC0-1.0` for arXiv publicdomain/zero/1.0 works)."
    )
  yr = src.get("year")
  if (
      "year" not in src
      or not _is_strict_int(yr)
      or yr == 0
      or yr < MIN_SOURCE_YEAR
      or yr > PRE_1931_PUBLIC_DOMAIN_MAX_YEAR
  ):
    out.append(
        f"{field_prefix}.license: `LicenseRef-PublicDomain` requires an explicit "
        f"non-zero pre-1931 integer `year <= {PRE_1931_PUBLIC_DOMAIN_MAX_YEAR}`, got {yr!r}."
    )
  return out


_TEX_COMBINING_ACCENTS: dict[str, str] = {
    "'": "\u0301", "`": "\u0300", "^": "\u0302", '"': "\u0308", "~": "\u0303",
    "=": "\u0304", ".": "\u0307", "u": "\u0306", "v": "\u030c", "H": "\u030b",
    "c": "\u0327", "k": "\u0328", "r": "\u030a", "d": "\u0323", "b": "\u0331",
}


_TEX_NAMED_SYMBOLS: dict[str, str] = {
    "l": "ł", "L": "Ł", "o": "ø", "O": "Ø", "aa": "å", "AA": "Å",
    "ae": "æ", "AE": "Æ", "oe": "œ", "OE": "Œ", "ss": "ß", "SS": "ẞ",
    "dj": "đ", "DJ": "Đ", "dh": "ð", "DH": "Ð", "ng": "ŋ", "NG": "Ŋ",
    "th": "þ", "TH": "Þ", "i": "ı", "j": "ȷ",
}


_TEX_ACCENT_PATTERNS: tuple[re.Pattern[str], ...] = tuple(
    re.compile(p)
    for p in (
        r"\{\\(['`^\"~=.]|[uvHckrdb])\s*\{\s*\\?([A-Za-z])\s*\}\}",
        r"\{\\(['`^\"~=.])\\?([A-Za-z])\}",
        r"\{\\([uvHckrdb])\s+\\?([A-Za-z])\}",
        r"\\(['`^\"~=.]|[uvHckrdb])\s*\{\s*\\?([A-Za-z])\s*\}",
        r"\\(['`^\"~=.])\\?([A-Za-z])",
        r"\\([uvHckrdb])\s+\\?([A-Za-z])",
    )
)


_TEX_SYM_ALT = "aa|AA|ae|AE|oe|OE|ss|SS|dj|DJ|dh|DH|ng|NG|th|TH|[lLoOij]"


_TEX_BRACED_SYM_RE = re.compile(rf"\{{\\({_TEX_SYM_ALT})\s*\}}")


_TEX_EMPTY_ARG_SYM_RE = re.compile(rf"\\({_TEX_SYM_ALT})(?:\{{\}}|(?=\s|[^A-Za-z]))")


def _replace_tex_accent(m: re.Match[str]) -> str:
  raw, cmd, ch = m.group(0), m.group(1), m.group(2)
  if f"\\{ch}" in raw and ch not in ("i", "j"):
    return raw
  return unicodedata.normalize("NFC", ch + _TEX_COMBINING_ACCENTS[cmd])


def decode_tex_accents(text: str, *, strip_protective_braces: bool = True) -> str:
  """Decodes LaTeX diacritic/letter macros into clean NFC UTF-8."""
  if not text:
    return ""
  s = text
  for pat in _TEX_ACCENT_PATTERNS:
    s = pat.sub(_replace_tex_accent, s)
  s = _TEX_BRACED_SYM_RE.sub(lambda m: _TEX_NAMED_SYMBOLS[m.group(1)], s)
  if "$" not in s:
    s = _TEX_EMPTY_ARG_SYM_RE.sub(lambda m: _TEX_NAMED_SYMBOLS[m.group(1)], s)
    s = s.replace("\\&", "&")
    if strip_protective_braces:
      s = re.sub(r"\{([^{}\\]+)\}", r"\1", s)
    if "http" not in s:
      s = s.replace("~", " ")
  return unicodedata.normalize("NFC", _collapse_ws(s))


_ATOM_AUTHOR_NAME_RE = re.compile(
    r"<(?:[a-zA-Z0-9_]+:)?author\b[^>]*>[\s\S]*?"
    r"<(?:[a-zA-Z0-9_]+:)?name\b[^>]*>([\s\S]*?)</(?:[a-zA-Z0-9_]+:)?name>"
    r"[\s\S]*?</(?:[a-zA-Z0-9_]+:)?author>",
    re.IGNORECASE,
)


_NAME_SUFFIX_RE = re.compile(
    r"^(?:Jr\.?|Sr\.?|II|III|IV|V|Ph\.?D\.?|M\.?D\.?|FRS)$", re.IGNORECASE
)


_COLLAB_COLON_RE = re.compile(
    r"^[^:]{2,80}\b(?:collaboration|consortium|group|team)\s*:\s*(.+)$", re.IGNORECASE
)


def _split_top_level(text: str, sep: str) -> list[str]:
  """Splits `text` on `sep` only outside balanced `(...)` and `{...}`."""
  out: list[str] = []
  paren = brace = start = i = 0
  n, m = len(text), len(sep)
  while i < n:
    ch = text[i]
    if ch == "(":
      paren += 1
    elif ch == ")" and paren:
      paren -= 1
    elif ch == "{":
      brace += 1
    elif ch == "}" and brace:
      brace -= 1
    elif not paren and not brace and text.startswith(sep, i):
      out.append(text[start:i])
      i += m
      start = i
      continue
    i += 1
  out.append(text[start:])
  return out


def _normalize_double_comma_suffix(name: str) -> str:
  if name.count(",") == 2:
    p0, p1, p2 = (p.strip() for p in name.split(","))
    if p0 and p1 and p2 and _NAME_SUFFIX_RE.match(p1):
      return f"{p2} {p0}, {p1}"
  return name


def _clean_single_author_name(raw: str) -> str:
  s = re.sub(r"\\thanks\{[^{}]*\}|\\footnotemark(?:\[[^\]]*\])?|\$\s*\^\{?[^{}$]*\}?\s*\$", "", raw.strip())
  while (m := re.search(r"\s*\([^()]*\)\s*$", s)) and (prefix := s[: m.start()].strip()):
    s = prefix
  s = _normalize_double_comma_suffix(decode_tex_accents(s, strip_protective_braces=True))
  if s.count(",") == 1:
    left, right = (p.strip() for p in s.split(",", 1))
    if left and right and not _NAME_SUFFIX_RE.match(right):
      s = f"{right} {left}"
  s = re.sub(r"^(?:and|&)\s+|\s+(?:and|&)$", "", s, flags=re.IGNORECASE)
  return _collapse_ws(s).strip(";, ")


def split_authors_to_list(raw_authors: str | Sequence[str]) -> list[str]:
  """Parses sequence, Atom XML, BibTeX, LaTeX `\\and`, or comma author lists."""
  if isinstance(raw_authors, (list, tuple)):
    out: list[str] = []
    for item in raw_authors:
      if not isinstance(item, str):
        raise FormalizationYamlError(f"Author entry must be a string, got {type(item).__name__}.")
      if c := _normalize_double_comma_suffix(decode_tex_accents(item, strip_protective_braces=True)):
        out.append(c)
    return out
  if not isinstance(raw_authors, str):
    raise FormalizationYamlError(f"Unsupported authors input type: {type(raw_authors).__name__}.")
  if not (text := raw_authors.strip()):
    return []

  if atom_hits := _ATOM_AUTHOR_NAME_RE.findall(text):
    return [
        nm
        for h in atom_hits
        if (nm := _clean_single_author_name(html.unescape(re.sub(r"<[^>]+>", "", h))))
    ]

  if (m_col := _COLLAB_COLON_RE.match(text)) and m_col.group(1).strip():
    text = m_col.group(1).strip()
  text = _collapse_ws(re.sub(r"\\and\b", " and ", text))

  if len(semi := [p.strip() for p in _split_top_level(text, ";") if p.strip()]) >= 2:
    return [c for p in semi if (c := _clean_single_author_name(p))]

  and_parts = [p.strip() for p in _split_top_level(text, " and ") if p.strip()]
  if len(and_parts) >= 2 and not any(p.endswith(",") for p in and_parts[:-1]):
    splits = [_split_top_level(p, ",") for p in and_parts]
    looks_bibtex = all(
        len(cs) <= 2 or (len(cs) == 3 and bool(_NAME_SUFFIX_RE.match(cs[1].strip())))
        for cs in splits
    )
    if (
        looks_bibtex
        and len(splits[0]) == 2
        and "," not in and_parts[-1]
        and len(splits[0][0].split()) >= 2
        and len(splits[0][1].split()) >= 2
        and not _NAME_SUFFIX_RE.match(splits[0][1].strip())
    ):
      looks_bibtex = False
    if looks_bibtex:
      return [c for p in and_parts if (c := _clean_single_author_name(p))]

  chunks: list[str] = []
  for raw_seg in _split_top_level(text, ","):
    if not (seg := raw_seg.strip()):
      continue
    for idx, sa in enumerate(s.strip() for s in _split_top_level(seg, " and ") if s.strip()):
      if idx == 0 and chunks and _NAME_SUFFIX_RE.match(sa):
        chunks[-1] = f"{chunks[-1]}, {sa}"
      else:
        chunks.append(sa)
  return [
      c
      for chunk in chunks
      if (c := _clean_single_author_name(chunk))
      and not re.match(r"^et\.?\s+al\.?$", c, re.IGNORECASE)
  ]


_YAML_SAFE_KEY_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_-]*$")


_YAML_RESERVED_KEYS: frozenset[str] = frozenset({"true", "false", "null", "yes", "no", "on", "off"})


_YAML_OUT_ESCAPES: dict[str, str] = {
    "\\": "\\\\", '"': '\\"', "\n": "\\n", "\r": "\\r", "\t": "\\t",
}


def _quote_yaml_str(value: str) -> str:
  parts = ['"']
  for ch in value:
    if esc := _YAML_OUT_ESCAPES.get(ch):
      parts.append(esc)
    elif (c := ord(ch)) < 0x20 or 0x7F <= c <= 0x9F or c in (0x2028, 0x2029, 0xFEFF):
      parts.append(f"\\x{c:02x}" if c <= 0xFF else f"\\u{c:04x}")
    else:
      parts.append(ch)
  parts.append('"')
  return "".join(parts)


def _format_yaml_key(key: str) -> str:
  if _YAML_SAFE_KEY_RE.match(key) and key.lower() not in _YAML_RESERVED_KEYS:
    return key
  return _quote_yaml_str(key)


def _ordered_keys(mapping: Mapping[str, Any], preferred: Sequence[str]) -> list[str]:
  pref_set = set(preferred)
  return [k for k in preferred if k in mapping] + sorted(k for k in mapping if k not in pref_set)


def _format_yaml_scalar(value: Any) -> str:
  if value is None:
    return "null"
  if isinstance(value, bool):
    return "true" if value else "false"
  if isinstance(value, int):
    return str(value)
  if isinstance(value, float):
    if value != value or value in (float("inf"), float("-inf")):
      raise FormalizationYamlError(f"Non-finite float {value!r} not supported.")
    return repr(value)
  if isinstance(value, str):
    return _quote_yaml_str(value)
  raise FormalizationYamlError(f"Unsupported YAML value type {type(value).__name__}.")


def _emit_kv(
    prefix: str, key: Any, val: Any, child_indent: int, path: tuple[str, ...], out: list[str]
) -> None:
  if not isinstance(key, str):
    raise FormalizationYamlError(f"YAML mapping keys must be strings, got {type(key).__name__}.")
  fk = _format_yaml_key(key)
  if isinstance(val, Mapping):
    out.append(f"{prefix}{fk}:" + ("" if val else " {}"))
    if val:
      _emit_yaml(val, child_indent, path, out)
  elif isinstance(val, (list, tuple)):
    out.append(f"{prefix}{fk}:" + ("" if val else " []"))
    if val:
      _emit_yaml(list(val), child_indent, path, out)
  else:
    out.append(f"{prefix}{fk}: {_format_yaml_scalar(val)}")


def _emit_yaml(node: Any, indent: int, path: tuple[str, ...], out: list[str]) -> None:
  pad = " " * indent
  if isinstance(node, Mapping):
    if not (keys := _ordered_keys(node, _PATH_KEY_ORDERS.get(path, ()))) :
      out.append(f"{pad}{{}}")
      return
    for idx, k in enumerate(keys):
      if not path and idx:
        out.append("")
      _emit_kv(pad, k, node[k], indent + 2, (*path, k), out)
  elif isinstance(node, (list, tuple)):
    if not node:
      out.append(f"{pad}[]")
      return
    item_path = (*path, "[]")
    for item in node:
      if isinstance(item, Mapping):
        if not (keys := _ordered_keys(item, _PATH_KEY_ORDERS.get(item_path, ()))) :
          out.append(f"{pad}- {{}}")
        for idx, k in enumerate(keys):
          _emit_kv(f"{pad}{'- ' if idx == 0 else '  '}", k, item[k], indent + 4, (*item_path, k), out)
      elif isinstance(item, (list, tuple)):
        out.append(f"{pad}-" + ("" if item else " []"))
        if item:
          _emit_yaml(list(item), indent + 2, item_path, out)
      else:
        out.append(f"{pad}- {_format_yaml_scalar(item)}")
  else:
    out.append(f"{pad}{_format_yaml_scalar(node)}")


def dump_formalization_yaml(
    data: Mapping[str, Any],
    *,
    validate: bool = True,
    require_landed_clean: bool = False,
) -> str:
  """Serializes `data` into canonical deterministic UTF-8 `formalization.yaml`."""
  if not isinstance(data, Mapping):
    raise FormalizationYamlError("formalization.yaml root must be a mapping.")
  if validate and (
      errs := validate_formalization_yaml(data, require_landed_clean=require_landed_clean)
  ):
    raise FormalizationYamlError(
        "Refusing to emit invalid formalization.yaml:\n  - " + "\n  - ".join(errs)
    )
  lines = [f"# yaml-language-server: $schema={UPSTREAM_DISPATCHER_SCHEMA_URL}", ""]
  _emit_yaml(data, 0, (), lines)
  return "\n".join(lines) + "\n"


@functools.lru_cache(maxsize=1)
def load_official_v04_schema() -> dict[str, Any]:
  """Loads the vendored `mathlib-initiative/formalization.yaml` `v0.4` schema."""
  schema = json.loads(VENDORED_SCHEMA_PATH.read_text(encoding="utf-8"))
  if not isinstance(schema, dict):
    raise RuntimeError(f"Invalid schema JSON at {VENDORED_SCHEMA_PATH}")
  return schema


def _json_type_matches(val: Any, expected: str) -> bool:
  return (
      (expected == "object" and isinstance(val, Mapping))
      or (expected == "array" and isinstance(val, list))
      or (expected == "string" and isinstance(val, str))
      or (expected == "integer" and _is_strict_int(val))
      or (expected == "number" and _is_strict_number(val))
      or (expected == "boolean" and isinstance(val, bool))
      or (expected == "null" and val is None)
  )


def _json_equal(a: Any, b: Any) -> bool:
  if isinstance(a, bool) or isinstance(b, bool):
    return type(a) is type(b) and a == b
  return bool(a == b)


def _eval_draft7_schema(instance: Any, schema: Mapping[str, Any], path: str) -> list[str]:
  """Evaluates JSON Schema Draft-07 keywords used by `formalization.v0.4.schema.json`."""
  if "type" in schema:
    t_spec = schema["type"]
    allowed = [t_spec] if isinstance(t_spec, str) else list(t_spec)
    if not any(_json_type_matches(instance, t) for t in allowed):
      actual = "boolean" if isinstance(instance, bool) else type(instance).__name__
      return [f"{path}: expected JSON type `{'|'.join(allowed)}`, got `{actual}`."]

  errs: list[str] = []
  if "const" in schema and not _json_equal(instance, schema["const"]):
    errs.append(f"{path}: expected constant {schema['const']!r}, got {instance!r}.")
  if "enum" in schema and not any(_json_equal(instance, ev) for ev in schema["enum"]):
    errs.append(f"{path}: value {instance!r} not in allowed enum {schema['enum']!r}.")

  if isinstance(instance, str):
    if "minLength" in schema and len(instance) < int(schema["minLength"]):
      errs.append(f"{path}: string length {len(instance)} < minLength {schema['minLength']}.")
  elif _is_strict_number(instance):
    if "minimum" in schema and instance < schema["minimum"]:
      errs.append(f"{path}: value {instance} < minimum {schema['minimum']}.")
  elif isinstance(instance, list):
    if "minItems" in schema and len(instance) < int(schema["minItems"]):
      errs.append(
          f"{path}: array has {len(instance)} item(s), requires at least {schema['minItems']}."
      )
    if isinstance(item_schema := schema.get("items"), Mapping):
      for idx, elem in enumerate(instance):
        errs.extend(_eval_draft7_schema(elem, item_schema, f"{path}[{idx}]"))
  elif isinstance(instance, Mapping):
    errs.extend(f"{path}: missing required key `{k}`." for k in schema.get("required", ()) if k not in instance)
    if isinstance(props := schema.get("properties"), Mapping):
      for k, v in instance.items():
        if isinstance(sub := props.get(k), Mapping):
          errs.extend(_eval_draft7_schema(v, sub, f"{path}.{k}"))

  if isinstance(not_s := schema.get("not"), Mapping) and not _eval_draft7_schema(instance, not_s, path):
    errs.append(f"{path}: violates `not` schema constraint ({not_s}).")
  if (
      isinstance(if_s := schema.get("if"), Mapping)
      and isinstance(then_s := schema.get("then"), Mapping)
      and not _eval_draft7_schema(instance, if_s, path)
  ):
    errs.extend(_eval_draft7_schema(instance, then_s, path))
  for sub in schema.get("allOf", ()):
    if isinstance(sub, Mapping):
      errs.extend(_eval_draft7_schema(instance, sub, path))
  return errs


def validate_against_official_v04_schema(data: Any) -> list[str]:
  """Validates `data` against official `scripts/schema/formalization.v0.4.schema.json`."""
  return _eval_draft7_schema(data, load_official_v04_schema(), "$")


def _is_valid_iso_date(val: str) -> bool:
  if not _ISO_DATE_RE.match(val):
    return False
  try:
    dt = datetime.date.fromisoformat(val)
  except ValueError:
    return False
  return MIN_ISO_DATE_YEAR <= dt.year <= MAX_SOURCE_YEAR


def _is_valid_http_url(val: str) -> bool:
  if not _HTTP_URL_RE.match(val):
    return False
  p = urllib.parse.urlparse(val)
  return p.scheme in ("http", "https") and "." in p.netloc and not p.netloc.startswith(".")


def _check_closed_keys(
    obj: Mapping[str, Any], allowed: Collection[str], path: str, errs: list[str]
) -> None:
  allowed_set = set(allowed)
  for k in obj:
    if not isinstance(k, str):
      errs.append(f"{path}: non-string key {k!r} is forbidden.")
    elif _is_forbidden_internal_key(k):
      errs.append(
          f"{path}.{k}: FORBIDDEN_INTERNAL_FIELD: internal field `{k}` must never "
          "appear in `formalization.yaml`."
      )
    elif k not in allowed_set:
      errs.append(
          f"{path}.{k}: UNKNOWN_FIELD: unexpected key `{k}` (allowed: {', '.join(allowed)})."
      )


_YAML_PROMPT_LEAK_RULES: tuple[tuple[re.Pattern[str], str], ...] = (
    (re.compile(r"(?i)\berrata\.md\b"), "dangling retired `ERRATA.md` reference (cite `README.md#formalization-notes`)"),
    (
        re.compile(r"(?i)\bCase[- ]?[12]\s+(?:discrepanc(?:y|ies)|source|refutation|errat(?:a|um)|disproof|repair)\b"),
        "internal workflow label (`Case-1`/`Case-2`); write standalone mathematical prose",
    ),
)


def _scan_hygiene(node: Any, path: str, errs: list[str], *, check_keys: bool = True) -> None:
  if isinstance(node, str):
    if hit := _find_mojibake(node):
      errs.append(f"{path}: MOJIBAKE_OR_BAD_ENCODING: detected {hit}.")
    for pat, msg in _YAML_PROMPT_LEAK_RULES:
      if m_lk := pat.search(node):
        errs.append(f"{path}: LEGACY_OR_INTERNAL_PROSE: {msg} (matched `{m_lk.group(0)[:60]}`).")
  elif isinstance(node, list):
    for idx, item in enumerate(node):
      _scan_hygiene(item, f"{path}[{idx}]", errs, check_keys=check_keys)
  elif isinstance(node, Mapping):
    for k, v in node.items():
      if isinstance(k, str):
        if check_keys and _is_forbidden_internal_key(k):
          errs.append(
              f"{path}.{k}: FORBIDDEN_INTERNAL_FIELD: internal field `{k}` must "
              "never appear in `formalization.yaml`."
          )
        if khit := _find_mojibake(k):
          errs.append(f"{path}.{k}: MOJIBAKE_OR_BAD_ENCODING in key: {khit}.")
      _scan_hygiene(v, f"{path}.{k}", errs, check_keys=check_keys)


def _check_str_list(val: Any, path: str, errs: list[str], *, min_items: int = 0) -> list[str]:
  if isinstance(val, str):
    errs.append(f"{path}: must be a YAML array of strings, not a single string ({val[:60]!r}).")
    return []
  if not isinstance(val, list):
    errs.append(f"{path}: must be a YAML array of strings, got `{type(val).__name__}`.")
    return []
  if len(val) < min_items:
    errs.append(f"{path}: must contain at least {min_items} item(s), got {len(val)}.")
  out: list[str] = []
  for idx, elem in enumerate(val):
    if not isinstance(elem, str):
      errs.append(f"{path}[{idx}]: must be a string, got `{type(elem).__name__}`.")
    elif not elem.strip():
      errs.append(f"{path}[{idx}]: must be a non-empty string.")
    elif elem != elem.strip():
      errs.append(f"{path}[{idx}]: must not have leading/trailing whitespace ({elem!r}).")
    else:
      out.append(elem)
  return out


STANDARD_LEAN_AXIOMS: tuple[str, ...] = ("propext", "Classical.choice", "Quot.sound")


_FORBIDDEN_STATUS_AXIOMS: frozenset[str] = frozenset({
    "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler",
})


_LEAN_AXIOM_SEG = r"(?:«[^»\r\n]+»|[^\W\d][\w'!?]*)"


_LEAN_AXIOM_IDENT_RE = re.compile(rf"^{_LEAN_AXIOM_SEG}(?:\.{_LEAN_AXIOM_SEG})+$")


def validate_status_axioms(val: Any, path: str, errs: list[str]) -> None:
  """Validates paper-level `status.axioms` (standard Lean axioms + resolved PaperLib megatheorems)."""
  if not isinstance(val, list):
    errs.append(f"{path}: expected list of strings, got `{type(val).__name__}`.")
    return
  seen: set[str] = set()
  for i, item in enumerate(val):
    if not _is_nonempty_str(item) or item != item.strip():
      errs.append(f"{path}[{i}]: must be a trimmed non-empty string, got {item!r}.")
      continue
    if item in seen:
      errs.append(f"{path}[{i}]: duplicate axiom {item!r}.")
      continue
    seen.add(item)
    if item in STANDARD_LEAN_AXIOMS:
      continue
    if (
        item in _FORBIDDEN_STATUS_AXIOMS
        or item.startswith(("_private.", "_root_.", "Papers.", "PaperLib.Meta."))
        or item.endswith(".megatheoremAx")
        or not _LEAN_AXIOM_IDENT_RE.fullmatch(item)
    ):
      errs.append(
          f"{path}[{i}]: invalid axiom {item!r} (expected standard Lean axiom or resolved PaperLib megatheorem name)."
      )


def validate_formalization_yaml(
    data: Any,
    *,
    require_landed_clean: bool = True,
    require_intake_license: bool = False,
    is_root: bool = False,
) -> list[str]:
  """Validates parsed `data` against official `v0.4.schema.json` + Formal Papers `v0.4` profile."""
  if not isinstance(data, Mapping):
    return [f"$: formalization.yaml root must be a YAML mapping, got `{type(data).__name__}`."]

  errs: list[str] = []

  def closed(obj: Mapping[str, Any], key_path: tuple[str, ...], path: str) -> None:
    _check_closed_keys(obj, _PATH_KEY_ORDERS[key_path], path, errs)

  def req_str(obj: Mapping[str, Any], key: str, path: str) -> None:
    if not _is_nonempty_str(obj.get(key)):
      errs.append(f"{path}.{key}: must be a non-empty string.")

  def opt_str(obj: Mapping[str, Any], key: str, path: str) -> None:
    if key in obj and not _is_nonempty_str(obj[key]):
      errs.append(f"{path}.{key}: must be a non-empty string.")

  def opt_url(obj: Mapping[str, Any], key: str, path: str) -> bool:
    if key not in obj:
      return False
    ok = isinstance(obj[key], str) and _is_valid_http_url(obj[key])
    if not ok:
      errs.append(f"{path}.{key}: must be a valid http(s) URL, got {obj[key]!r}.")
    return ok

  def check_enum(
      obj: Mapping[str, Any], key: str, allowed: tuple[str, ...], path: str, *, required: bool = False
  ) -> None:
    if (required or key in obj) and obj.get(key) not in allowed:
      errs.append(f"{path}.{key}: must be one of {allowed}, got {obj.get(key)!r}.")

  closed(data, (), "$")
  _scan_hygiene(data, "$", errs, check_keys=False)
  errs.extend(f"SCHEMA_V04: {se}" for se in validate_against_official_v04_schema(data))

  if not isinstance(ver := data.get("version"), str) or ver != SCHEMA_VERSION:
    errs.append(f"$.version: must be exact string {SCHEMA_VERSION!r}, got {ver!r}.")

  if isinstance(proj := data.get("project"), Mapping):
    closed(proj, ("project",), "$.project")
    req_str(proj, "name", "$.project")
    req_str(proj, "description", "$.project")
    if "authors" in proj:
      _check_str_list(proj["authors"], "$.project.authors", errs, min_items=1)
    if "responsible_maintainers" in proj:
      _check_str_list(proj["responsible_maintainers"], "$.project.responsible_maintainers", errs)
    if not _is_nonempty_str(proj_lic := proj.get("license")):
      errs.append("$.project.license: must be a non-empty string.")
    elif proj_lic != DEFAULT_PROJECT_LICENSE:
      errs.append(f"$.project.license: must be {DEFAULT_PROJECT_LICENSE!r}, got {proj_lic!r}.")
    opt_url(proj, "url", "$.project")
    opt_str(proj, "lean_toolchain", "$.project")

  if isinstance(repo_obj := data.get("repository"), Mapping):
    closed(repo_obj, ("repository",), "$.repository")
    check_enum(repo_obj, "role", CANONICAL_REPOSITORY_ROLES, "$.repository")
    if isinstance(sf := repo_obj.get("substantive_formalization"), Mapping):
      closed(sf, ("repository", "substantive_formalization"), "$.repository.substantive_formalization")
      req_str(sf, "id", "$.repository.substantive_formalization")
      opt_str(sf, "revision", "$.repository.substantive_formalization")

  sources = data.get("sources") if isinstance(data.get("sources"), list) else ()
  for idx, src in enumerate(sources):
    if not isinstance(src, Mapping):
      continue
    sp = f"$.sources[{idx}]"
    closed(src, ("sources", "[]"), sp)
    if is_root:
      if idx == 0 and src.get("type") != "literature":
        errs.append(
            f"{sp}.type: repo-root manifest must use `'literature'`, got {src.get('type')!r}."
        )
      continue
    for req_k in (
        "title", "authors", "id", "type", "relationship",
        "license", "author_endorsement", "year", "source_category",
    ):
      if req_k not in src:
        errs.append(f"{sp}: missing required key `{req_k}`.")
    lic = src.get("license")
    if (
        src.get("source_category") in ("arxiv", "journals")
        or "arxiv" in src
        or "doi" in src
        or (isinstance(lic, str) and requires_cc_attribution(lic))
    ) and "url" not in src:
      errs.append(f"{sp}: missing required key `url`.")

    opt_str(src, "title", sp)
    opt_str(src, "id", sp)
    authors_list = (
        _check_str_list(src["authors"], f"{sp}.authors", errs, min_items=1)
        if "authors" in src
        else []
    )
    if "contributors" in src:
      if not isinstance(contribs := src["contributors"], list):
        errs.append(f"{sp}.contributors: must be a YAML array.")
      else:
        for c_idx, c_item in enumerate(contribs):
          if isinstance(c_item, Mapping):
            cp = f"{sp}.contributors[{c_idx}]"
            closed(c_item, ("sources", "[]", "contributors", "[]"), cp)
            req_str(c_item, "name", cp)
            req_str(c_item, "role", cp)

    for ek, allowed in (
        ("type", CANONICAL_SOURCE_TYPES),
        ("source_category", CANONICAL_SOURCE_CATEGORIES),
        ("relationship", CANONICAL_SOURCE_RELATIONSHIPS),
        ("author_endorsement", CANONICAL_AUTHOR_ENDORSEMENTS),
    ):
      check_enum(src, ek, allowed, sp)

    valid_lic = isinstance(lic, str) and lic in CANONICAL_KNOWN_LICENSES
    if "license" in src and not valid_lic:
      errs.append(
          f"{sp}.license: invalid license {lic!r}; must be a canonical SPDX/"
          f"LicenseRef identifier ({', '.join(CANONICAL_SOURCE_LICENSES)})."
      )
    elif valid_lic and require_intake_license and not is_allowed_source_license(lic):
      errs.append(f"{sp}.license: license `{lic}` is disallowed by Formal Papers source policy.")

    if "year" in src:
      yr = src["year"]
      if not _is_strict_int(yr):
        errs.append(
            f"{sp}.year: must be an integer ({MIN_SOURCE_YEAR}..{MAX_SOURCE_YEAR}), "
            f"got `{type(yr).__name__}` ({yr!r})."
        )
      elif yr == 0 or not (MIN_SOURCE_YEAR <= yr <= MAX_SOURCE_YEAR):
        errs.append(
            f"{sp}.year: {yr} out of valid range [{MIN_SOURCE_YEAR}, {MAX_SOURCE_YEAR}] (non-zero; negative for BCE)."
        )

    opt_url(src, "url", sp)
    if opt_url(src, "license_url", sp) and valid_lic:
      if (mapped := _match_single_license_token(src["license_url"])) and mapped != lic:
        errs.append(
            f"{sp}.license_url: URL {src['license_url']!r} maps to `{mapped}`, "
            f"conflicting with license `{lic}`."
        )

    for fk, pat, desc in (
        ("arxiv", _ARXIV_ID_RE, "a canonical arXiv ID without `arXiv:` prefix or `vN` suffix"),
        ("arxiv_version", _ARXIV_VERSION_RE, "matching `v<N>` (e.g. 'v2')"),
        ("doi", _DOI_RE, "a canonical DOI starting with `10.` (no URL prefix)"),
        ("isbn", _ISBN_RE, "a valid ISBN-10/ISBN-13 string"),
        ("language", _LANGUAGE_RE, "a canonical ISO/BCP-47 language code (e.g. 'en', 'fr')"),
    ):
      if fk in src and (not isinstance(src[fk], str) or not pat.match(src[fk])):
        errs.append(f"{sp}.{fk}: must be {desc}, got {src[fk]!r}.")

    for df in ("submitted_date", "updated_date"):
      if df in src and (not isinstance(src[df], str) or not _is_valid_iso_date(src[df])):
        errs.append(f"{sp}.{df}: must be a valid ISO date `YYYY-MM-DD`, got {src[df]!r}.")

    for opt_k in ("venue", "location", "note"):
      opt_str(src, opt_k, sp)

    if valid_lic and lic == "LicenseRef-PublicDomain":
      errs.extend(validate_public_domain_source_entry(src, field_prefix=sp, index=idx))
    elif valid_lic and requires_cc_attribution(lic):
      if isinstance(t := src.get("title"), str) and _PLACEHOLDER_AUTHOR_RE.match(t.strip()):
        errs.append(
            f"{sp}.title: CC_BY_ATTRIBUTION_INCOMPLETE: `{lic}` requires a "
            f"real source title, not placeholder {t!r}."
        )
      for a_idx, au in enumerate(authors_list):
        if _PLACEHOLDER_AUTHOR_RE.match(au.strip()):
          errs.append(
              f"{sp}.authors[{a_idx}]: CC_BY_ATTRIBUTION_INCOMPLETE: `{lic}` "
              f"requires real author attribution, not placeholder {au!r}."
          )

  if isinstance(cls_obj := data.get("classification"), Mapping):
    closed(cls_obj, ("classification",), "$.classification")
    for ck, pat, label in (
        ("arxiv", _ARXIV_CATEGORY_RE, "arXiv category"),
        ("msc2020", _MSC2020_RE, "MSC2020 code"),
    ):
      if ck in cls_obj:
        for c_idx, val in enumerate(_check_str_list(cls_obj[ck], f"$.classification.{ck}", errs)):
          if not pat.match(val):
            errs.append(f"$.classification.{ck}[{c_idx}]: invalid {label} {val!r}.")

  for r_idx, rel in enumerate(
      data.get("related_formalizations")
      if isinstance(data.get("related_formalizations"), list)
      else ()
  ):
    if isinstance(rel, Mapping):
      rp = f"$.related_formalizations[{r_idx}]"
      closed(rel, ("related_formalizations", "[]"), rp)
      req_str(rel, "id", rp)
      opt_str(rel, "name", rp)
      check_enum(rel, "relationship", CANONICAL_RELATED_RELATIONSHIPS, rp, required=True)
      opt_url(rel, "url", rp)
      opt_str(rel, "note", rp)

  if isinstance(auto := data.get("automation"), Mapping):
    closed(auto, ("automation",), "$.automation")
    for m_idx, m_obj in enumerate(
        auto.get("methods") if isinstance(auto.get("methods"), list) else ()
    ):
      if isinstance(m_obj, Mapping):
        mp = f"$.automation.methods[{m_idx}]"
        closed(m_obj, ("automation", "methods", "[]"), mp)
        check_enum(m_obj, "method", CANONICAL_AUTOMATION_METHODS, mp, required=True)
        if "models" in m_obj:
          _check_str_list(m_obj["models"], f"{mp}.models", errs)
        for sk in ("framework", "tool_setup", "prompting_notes"):
          opt_str(m_obj, sk, mp)
        if isinstance(cost := m_obj.get("cost"), Mapping):
          closed(cost, ("automation", "methods", "[]", "cost"), f"{mp}.cost")
          for ck in _PATH_KEY_ORDERS[("automation", "methods", "[]", "cost")]:
            if ck in cost and not (_is_nonempty_str(cost[ck]) or _is_strict_number(cost[ck])):
              errs.append(f"{mp}.cost.{ck}: must be a non-empty string or number.")
    if "spend_usd" in auto and not (
        _is_nonempty_str(auto["spend_usd"]) or _is_strict_number(auto["spend_usd"])
    ):
      errs.append("$.automation.spend_usd: must be a non-empty string or number.")
    opt_str(auto, "notes", "$.automation")

  if "status" not in data:
    if require_landed_clean:
      errs.append("$.status: missing required `status` section.")
  elif isinstance(st := data["status"], Mapping):
    closed(st, ("status",), "$.status")
    opt_str(st, "scope", "$.status")
    if "axioms" in st:
      if is_root:
        errs.append("$.status.axioms: repo-root PaperLib manifest must omit `status.axioms`.")
      else:
        validate_status_axioms(st["axioms"], "$.status.axioms", errs)
    for sf in ("sorry_count", "sorry_in_definitions"):
      if sf not in st:
        if require_landed_clean:
          errs.append(f"$.status.{sf}: missing required integer field `{sf}`.")
      elif not _is_strict_int(st[sf]) or st[sf] < 0:
        errs.append(f"$.status.{sf}: must be a non-negative integer, got {st[sf]!r}.")
      elif require_landed_clean and st[sf] != 0:
        errs.append(f"$.status.{sf}: landed formalization must have `{sf}: 0`, got {st[sf]}.")
    for mr_idx, mr in enumerate(
        st.get("main_results") if isinstance(st.get("main_results"), list) else ()
    ):
      if isinstance(mr, Mapping):
        mrp = f"$.status.main_results[{mr_idx}]"
        closed(mr, ("status", "main_results", "[]"), mrp)
        if require_landed_clean and _is_strict_int(mr.get("sorry_count")) and mr["sorry_count"]:
          errs.append(
              f"{mrp}.sorry_count: landed result must have `sorry_count: 0`, got {mr['sorry_count']}."
          )
        for ld_idx, ld in enumerate(
            mr.get("literature_dependencies")
            if isinstance(mr.get("literature_dependencies"), list)
            else ()
        ):
          if isinstance(ld, Mapping):
            closed(
                ld,
                ("status", "main_results", "[]", "literature_dependencies", "[]"),
                f"{mrp}.literature_dependencies[{ld_idx}]",
            )

  if isinstance(fid := data.get("fidelity"), Mapping):
    closed(fid, ("fidelity",), "$.fidelity")
    opt_str(fid, "divergences", "$.fidelity")

  if isinstance(rev := data.get("review"), Mapping):
    closed(rev, ("review",), "$.review")
    check_enum(rev, "status", CANONICAL_REVIEW_STATUSES, "$.review", required=True)
    if "reviewers" in rev:
      _check_str_list(rev["reviewers"], "$.review.reviewers", errs)
    opt_str(rev, "notes", "$.review")

  if "alignment" in data:
    _scan_hygiene(data["alignment"], "$.alignment", errs, check_keys=True)
  opt_str(data, "acknowledgements", "$")
  return errs


def _infer_year(
    *,
    year: int | None = None,
    submitted_date: str = "",
    updated_date: str = "",
    arxiv_id: str = "",
) -> int | None:
  if _is_strict_int(year) and year is not None and year != 0 and MIN_SOURCE_YEAR <= year <= MAX_SOURCE_YEAR:
    return year
  for dt_str in (submitted_date, updated_date):
    if (m := re.match(r"^(\d{4})\b", (dt_str or "").strip())) and (
        MIN_ISO_DATE_YEAR <= (yr := int(m.group(1))) <= MAX_SOURCE_YEAR
    ):
      return yr
  aid = re.sub(r"v\d+$", "", (arxiv_id or "").strip(), flags=re.IGNORECASE)
  if (m := re.match(r"^(\d{2})(\d{2})\.\d{4,5}$", aid)) and 1 <= int(m.group(2)) <= 12:
    yy = int(m.group(1))
    return 2000 + yy if yy < 90 else 1900 + yy
  if (m := re.match(r"^[a-z-]+(?:\.[A-Za-z]{2})?/(\d{2})(\d{2})\d{3}$", aid)) and (
      1 <= int(m.group(2)) <= 12
  ):
    yy = int(m.group(1))
    return 1900 + yy if yy >= 91 else 2000 + yy
  return None


def _default_project_description(title: str, source_id: str) -> str:
  return f'Lean 4 formalization of "{_collapse_ws(title)}" ({source_id}).'


def build_formalization_record(
    *,
    slug: str, title: str, authors: str | Sequence[str],
    raw_license: str = "", license_url: str = "",
    source_category: str = "", source_type: str = "", source_id: str = "", url: str = "",
    year: int | None = None, arxiv_id: str = "", arxiv_version: str = "",
    submitted_date: str = "", updated_date: str = "",
    doi: str = "", venue: str = "", language: str = "",
    arxiv_categories: Sequence[str] = (), msc2020_codes: Sequence[str] = (),
    project_name: str = "",
    related_formalizations: Sequence[Mapping[str, Any]] | None = None,
) -> dict[str, Any]:
  """Constructs and validates a canonical `formalization.yaml` (`v0.4`) dict."""
  clean_arxiv = re.sub(r"^arXiv:", "", (arxiv_id or "").strip(), flags=re.IGNORECASE)
  ver_from_id = ""
  if m_ver := re.search(r"(v[1-9]\d*)$", clean_arxiv, flags=re.IGNORECASE):
    ver_from_id, clean_arxiv = m_ver.group(1).lower(), clean_arxiv[: m_ver.start()]
  eff_ver = (arxiv_version or ver_from_id).strip().lower()
  clean_doi = re.sub(
      r"^(?:https?://(?:dx\.)?doi\.org/|doi:)", "", (doi or "").strip(), flags=re.IGNORECASE
  ).strip()

  eff_category = (source_category or "").strip().lower() or (
      "arxiv" if clean_arxiv else "journals" if clean_doi else "other"
  )
  eff_type = (source_type or "").strip().lower() or (
      "book" if eff_category == "books"
      else "article" if eff_category in ("arxiv", "journals")
      else "other"
  )
  eff_id = (source_id or "").strip() or (
      f"arxiv:{clean_arxiv}" if clean_arxiv
      else f"doi:{clean_doi}" if clean_doi
      else slug.strip()
  )
  eff_url = (url or "").strip() or (
      f"https://arxiv.org/abs/{clean_arxiv}" if clean_arxiv
      else f"https://doi.org/{re.split(r'[\\s,;]+', clean_doi)[0]}" if clean_doi
      else ""
  )

  sd_clean = s if (s := (submitted_date or "").strip()) and _is_valid_iso_date(s) else ""
  ud_clean = s if (s := (updated_date or "").strip()) and _is_valid_iso_date(s) else ""
  eff_year = _infer_year(
      year=year, submitted_date=sd_clean, updated_date=ud_clean, arxiv_id=clean_arxiv
  )
  if eff_year is None:
    raise FormalizationYamlError(
        f"Cannot determine valid publication/submission year ({MIN_SOURCE_YEAR}.."
        f"{MAX_SOURCE_YEAR}) for slug {slug!r}; supply --year or submitted_date."
    )

  spdx = normalize_license_to_v04(
      raw_license,
      license_url=license_url,
      submitted_date=sd_clean if clean_arxiv else "",
      year=eff_year if clean_arxiv else None,
  )
  if not (clean_title := decode_tex_accents(_collapse_ws(title), strip_protective_braces=False)):
    raise FormalizationYamlError(f"Missing non-empty source title for {slug!r}.")
  if not (authors_list := split_authors_to_list(authors)):
    raise FormalizationYamlError(f"Missing non-empty source authors list for {slug!r}.")

  src_entry: dict[str, Any] = {
      "title": clean_title,
      "authors": authors_list,
      "id": eff_id,
      "type": eff_type,
      "source_category": eff_category,
      "relationship": "formalizes",
      "author_endorsement": "not-contacted",
      "license": spdx,
      "year": eff_year,
      **{
          k: v
          for k, v in (
              ("license_url", canonical_license_url_for_v04(spdx, raw_license_url=license_url)),
              ("url", eff_url),
              ("arxiv", clean_arxiv),
              ("arxiv_version", eff_ver if _ARXIV_VERSION_RE.match(eff_ver) else ""),
              ("submitted_date", sd_clean),
              ("updated_date", ud_clean),
              ("doi", clean_doi),
              ("venue", decode_tex_accents(_collapse_ws(venue), strip_protective_braces=True)),
              ("language", (language or "").strip()),
          )
          if v
      },
  }

  raw_rels = DEFAULT_RELATED_FORMALIZATIONS if related_formalizations is None else related_formalizations
  rel_list: list[dict[str, Any]] = []
  for r in raw_rels:
    rd = dict(r)
    if "id" not in rd:
      fb = next((str(rd[k]).strip() for k in ("url", "name") if _is_nonempty_str(rd.get(k))), "")
      if fb:
        rd["id"] = fb
    rel_list.append(rd)

  models = [s for m in DEFAULT_AUTOMATION_MODELS if (s := str(m).strip())]
  cls_dict = {
      k: vals
      for k, seq in (("arxiv", arxiv_categories), ("msc2020", msc2020_codes))
      if (vals := [c.strip() for c in seq if c.strip()])
  }
  record: dict[str, Any] = {
      "version": SCHEMA_VERSION,
      "project": {
          "name": (project_name or f"Papers.{slug.strip()}").strip(),
          "description": _default_project_description(clean_title, eff_id),
          "authors": list(DEFAULT_PROJECT_AUTHORS),
          "license": DEFAULT_PROJECT_LICENSE,
      },
      "sources": [src_entry],
      **({"classification": cls_dict} if cls_dict else {}),
      "related_formalizations": rel_list,
      "automation": {"methods": [{"method": "autonomous", **({"models": models} if models else {})}]},
      "status": {"sorry_count": 0, "sorry_in_definitions": 0},
      "review": {"status": "agent-reviewed"},
  }
  if errs := validate_formalization_yaml(record, require_landed_clean=True):
    raise FormalizationYamlError(
        "Constructed formalization.yaml failed v0.4 validation:\n  - " + "\n  - ".join(errs)
    )
  return record
