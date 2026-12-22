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

"""License attribution text for paper folders, used by package.py.

Copied from PaperLib's `scripts/prepare_source.py` at v4.36.0
(https://github.com/google-deepmind/formal-papers), keeping only the attribution functions and
what they use; the code is unchanged. PaperLib removed the script in v4.37.0.
"""

from __future__ import annotations

from collections.abc import Sequence
import re
import textwrap
import urllib.parse

LICENSE_SHORTHAND_URLS: dict[str, str] = {
    **{
        k: f"https://creativecommons.org/licenses/by/{v}/"
        for v in ("4.0", "3.0", "2.5", "2.0", "1.0")
        for k in (f"cc-by-{v}", f"cc by {v}")
    },
    **{
        k: f"https://creativecommons.org/licenses/by-{m}/{v}/"
        for m, vs in (("sa", ("4.0", "3.0")), ("nc", ("4.0",)), ("nc-sa", ("4.0",)), ("nc-nd", ("4.0",)), ("nd", ("4.0",)))
        for v in vs
        for k in (f"cc-by-{m}-{v}", f"cc by-{m} {v}")
    },
    **dict.fromkeys(("cc0-1.0", "cc0 1.0", "cc0"), "https://creativecommons.org/publicdomain/zero/1.0/"),
    **dict.fromkeys(("cc-pd", "cc-pddc", "publicdomain"), "https://creativecommons.org/licenses/publicdomain/"),
    "cc-pdm-1.0": "https://creativecommons.org/publicdomain/mark/1.0/",
    **dict.fromkeys(("apache-2.0", "apache 2.0"), "https://www.apache.org/licenses/LICENSE-2.0"),
    "mit": "https://opensource.org/licenses/MIT",
    "bsd-2-clause": "https://opensource.org/licenses/BSD-2-Clause",
    "bsd-3-clause": "https://opensource.org/licenses/BSD-3-Clause",
    "0bsd": "https://opensource.org/license/0bsd",
    **dict.fromkeys(("licenseref-publicdomain", "public-domain", "public domain", "pd"), "licenseref-publicdomain"),
    **dict.fromkeys(("licenseref-allrightsreserved", "all-rights-reserved", "all rights reserved", "arr"), "licenseref-allrightsreserved"),
    "licenseref-unverified": "licenseref-unverified",
    **dict.fromkeys(
        ("arxiv-1.0", "licenseref-arxiv-nonexclusive-distrib-1.0", "arxiv-nonexclusive-distrib-1.0", "nonexclusive-distrib-1.0"),
        "https://arxiv.org/licenses/nonexclusive-distrib/1.0/",
    ),
    **dict.fromkeys(
        ("licenseref-arxiv-assumed-1991-2003", "arxiv-assumed-1991-2003", "assumed-1991-2003"),
        "https://arxiv.org/licenses/assumed-1991-2003/",
    ),
}


LICENSE_ATTRIBUTION_SPECS: dict[str, dict[str, object]] = {
    key: {
        "spdx": spdx, "label": label, "full_name": full_name,
        "canonical_url": url, "legalcode_url": f"{url}legalcode" if legalcode else url,
        "requires_attribution": req_attr, "requires_share_alike": req_sa,
        "allows_apache_derivatives": apache_ok,
    }
    for key, spdx, label, full_name, url, legalcode, req_attr, req_sa, apache_ok in (
        ("creativecommons.org/licenses/by/4.0", "CC-BY-4.0", "CC BY 4.0", "Creative Commons Attribution 4.0 International (CC BY 4.0)", "https://creativecommons.org/licenses/by/4.0/", True, True, False, True),
        ("creativecommons.org/licenses/by/3.0", "CC-BY-3.0", "CC BY 3.0", "Creative Commons Attribution 3.0 Unported (CC BY 3.0)", "https://creativecommons.org/licenses/by/3.0/", True, True, False, True),
        ("creativecommons.org/licenses/by/2.5", "CC-BY-2.5", "CC BY 2.5", "Creative Commons Attribution 2.5 Generic (CC BY 2.5)", "https://creativecommons.org/licenses/by/2.5/", True, True, False, True),
        ("creativecommons.org/licenses/by/2.0", "CC-BY-2.0", "CC BY 2.0", "Creative Commons Attribution 2.0 Generic (CC BY 2.0)", "https://creativecommons.org/licenses/by/2.0/", True, True, False, True),
        ("creativecommons.org/licenses/by/1.0", "CC-BY-1.0", "CC BY 1.0", "Creative Commons Attribution 1.0 Generic (CC BY 1.0)", "https://creativecommons.org/licenses/by/1.0/", True, True, False, True),
        ("creativecommons.org/licenses/by-sa/4.0", "CC-BY-SA-4.0", "CC BY-SA 4.0", "Creative Commons Attribution-ShareAlike 4.0 International (CC BY-SA 4.0)", "https://creativecommons.org/licenses/by-sa/4.0/", True, True, True, False),
        ("creativecommons.org/licenses/by-sa/3.0", "CC-BY-SA-3.0", "CC BY-SA 3.0", "Creative Commons Attribution-ShareAlike 3.0 Unported (CC BY-SA 3.0)", "https://creativecommons.org/licenses/by-sa/3.0/", True, True, True, False),
        ("creativecommons.org/licenses/by-nd/4.0", "CC-BY-ND-4.0", "CC BY-ND 4.0", "Creative Commons Attribution-NoDerivatives 4.0 International (CC BY-ND 4.0)", "https://creativecommons.org/licenses/by-nd/4.0/", True, True, False, False),
        ("creativecommons.org/licenses/by-nd/3.0", "CC-BY-ND-3.0", "CC BY-ND 3.0", "Creative Commons Attribution-NoDerivatives 3.0 Unported (CC BY-ND 3.0)", "https://creativecommons.org/licenses/by-nd/3.0/", True, True, False, False),
        ("creativecommons.org/publicdomain/zero/1.0", "CC0-1.0", "CC0 1.0", "CC0 1.0 Universal (CC0 1.0) Public Domain Dedication", "https://creativecommons.org/publicdomain/zero/1.0/", True, False, False, True),
        ("creativecommons.org/licenses/publicdomain", "CC-PDDC", "CC Public Domain", "Creative Commons Public Domain Dedication and Certification", "https://creativecommons.org/licenses/publicdomain/", False, False, False, True),
        ("creativecommons.org/publicdomain/mark/1.0", "CC-PDM-1.0", "CC PDM 1.0", "Creative Commons Public Domain Mark 1.0", "https://creativecommons.org/publicdomain/mark/1.0/", False, False, False, True),
        ("arxiv.org/licenses/nonexclusive-distrib/1.0", "LicenseRef-arXiv-nonexclusive-distrib-1.0", "arXiv-1.0", "arXiv.org perpetual, non-exclusive license 1.0", "https://arxiv.org/licenses/nonexclusive-distrib/1.0/", False, False, False, False),
        ("arxiv.org/licenses/assumed-1991-2003", "LicenseRef-arXiv-assumed-1991-2003", "arXiv-assumed-1991-2003", "arXiv.org assumed 1991-2003 distribution license", "https://arxiv.org/licenses/assumed-1991-2003/", False, False, False, False),
        ("apache.org/licenses/license-2.0", "Apache-2.0", "Apache-2.0", "Apache License, Version 2.0 (Apache-2.0)", "https://www.apache.org/licenses/LICENSE-2.0", False, False, False, True),
        ("opensource.org/licenses/mit", "MIT", "MIT", "MIT License (MIT)", "https://opensource.org/licenses/MIT", False, False, False, True),
        ("licenseref-publicdomain", "LicenseRef-PublicDomain", "Public Domain", "Public Domain (LicenseRef-PublicDomain)", "", False, False, False, True),
        ("licenseref-allrightsreserved", "LicenseRef-AllRightsReserved", "All Rights Reserved", "All Rights Reserved (LicenseRef-AllRightsReserved)", "", False, False, False, False),
    )
}


def normalize_license_url(raw_url: str) -> str:
  """Normalizes a license URL or SPDX shorthand to lowercase `host/path`."""
  if not (cleaned := raw_url.strip()):
    return ""
  cleaned = LICENSE_SHORTHAND_URLS.get(" ".join(cleaned.split()).lower(), cleaned)
  parsed = urllib.parse.urlparse(cleaned)
  if parsed.scheme and parsed.netloc:
    host = parsed.netloc.lower().removeprefix("www.")
    path = re.sub(r"/{2,}", "/", parsed.path.strip("/")).lower()
    return f"{host}/{path}" if path else host
  return re.sub(r"^https?://(?:www\.)?", "", cleaned, flags=re.IGNORECASE).strip("/").lower()


def describe_license_attribution(license_url: str) -> dict[str, object] | None:
  """Returns structured attribution and derivative-work rules for `license_url`."""
  if not (norm := normalize_license_url(license_url)):
    return None
  if (spec := LICENSE_ATTRIBUTION_SPECS.get(norm)) is not None:
    return dict(spec)
  raw = license_url.strip()
  return {
      "spdx": None, "label": norm, "full_name": raw, "canonical_url": raw, "legalcode_url": raw,
      "requires_attribution": bool(re.search(r"creativecommons\.org/licenses/by(?:-|/|$)", norm)),
      "requires_share_alike": bool(re.search(r"creativecommons\.org/licenses/by-sa(?:-|/|$)", norm)),
      "allows_apache_derivatives": False,
  }


def strip_arxiv_version(fetch_id: str) -> str:
  return re.sub(r"v\d+$", "", fetch_id.strip(), flags=re.IGNORECASE)


def _infer_copyright_year(submitted_date: str, updated_date: str, arxiv_id: str) -> str:
  for d in (submitted_date, updated_date):
    if m := re.match(r"^(\d{4})\b", d.strip()):
      return m.group(1)
  base = strip_arxiv_version(arxiv_id)
  m = re.match(r"^(?:[a-z-]+(?:\.[a-z]{2})?/)?(\d{2})(\d{2})(?:\.\d{4,5}|\d{3})$", base, re.I)
  if m and 1 <= int(m.group(2)) <= 12:
    yy = int(m.group(1))
    return f"{1900 + yy if yy >= 91 else 2000 + yy:04d}"
  return ""


def _wrap_lean_comment_lines(sentences: Sequence[str], width: int = 96) -> str:
  """Formats a `/- Source paper attribution (adapted work): ... -/` block <= 100 cols."""
  wrapped = textwrap.wrap(
      " ".join(s.strip() for s in sentences if s.strip()),
      width=width, initial_indent="   ", subsequent_indent="   ",
      break_long_words=False, break_on_hyphens=False,
  )
  return "\n".join(["/- Source paper attribution (adapted work):", *wrapped, "-/"])


def build_attribution_templates(
    *,
    slug: str,
    arxiv_id: str,
    staged_version: str,
    title: str,
    authors: str,
    license_attr: dict[str, object] | None,
    supplied_copyright: str | None,
    submitted_date: str = "",
    updated_date: str = "",
    doi: str = "",
    journal_ref: str = "",
    readme_rel: str = "",
) -> tuple[str | None, str | None]:
  """Builds ready-to-paste `(lean_attribution_header, readme_attribution_markdown)`."""
  if not license_attr:
    return None, None
  spdx = str(license_attr.get("spdx") or "")
  req_attr = bool(license_attr.get("requires_attribution"))
  is_pd = spdx in ("CC0-1.0", "CC-PDDC", "CC-PDM-1.0")
  if not req_attr and not is_pd:
    return None, None

  label = str(license_attr.get("label") or "")
  full_name = str(license_attr.get("full_name") or label)
  canonical_url = str(license_attr.get("canonical_url") or "")
  legalcode_url = str(license_attr.get("legalcode_url") or canonical_url)
  req_sa = bool(license_attr.get("requires_share_alike"))

  _clean = lambda s: " ".join(s.split()).replace("-/", "- /").strip()
  c_title = _clean(title or slug)
  c_authors = _clean(authors or "the author(s)")
  c_supplied = _clean(supplied_copyright) if supplied_copyright else ""
  ver = staged_version.strip()
  abs_url = f"https://arxiv.org/abs/{arxiv_id}" if arxiv_id else ""
  id_ver = f"arXiv:{arxiv_id}{ver}" if arxiv_id else slug
  id_paren = f"arXiv:{arxiv_id} ({ver})" if (arxiv_id and ver) else id_ver
  yr = f"{y} " if (y := _infer_copyright_year(submitted_date, updated_date, arxiv_id)) else ""

  if is_pd:
    copyright_md = f"Dedicated to the public domain under {full_name}{f' ({c_supplied})' if c_supplied else ''}."
    copyright_lean = f"Public domain dedication under {label} ({canonical_url})"
  else:
    copyright_lean = f"Original paper copyright (c) {yr}the author(s)"
    copyright_md = (
        (c_supplied if re.search(r"copyright|©|\(c\)", c_supplied, re.I) else f"Copyright © {c_supplied}")
        if c_supplied else f"Copyright © {yr}{c_authors} (retained under {label})."
    )

  sec_ref = (
      f"Section 5 of {label}; " if spdx in ("CC-BY-4.0", "CC-BY-SA-4.0")
      else f"Sections 5–6 of {label}; " if spdx in ("CC-BY-3.0", "CC-BY-2.5", "CC-BY-2.0", "CC-BY-1.0", "CC-BY-SA-3.0")
      else "Section 4(b) of CC0 1.0; " if spdx == "CC0-1.0"
      else ""
  )
  sa_note = (
      f" ShareAlike notice: as an adaptation of a {label} work, ShareAlike "
      f"obligations under {label} ({canonical_url}) apply."
      if req_sa else ""
  )
  src_bits = [
      f"{abs_url} (`{id_ver}`)" if abs_url else f"`{id_ver}`",
      *([f"DOI: https://doi.org/{doi}"] if doi else []),
      *([journal_ref] if journal_ref else []),
  ]
  has_legal = bool(legalcode_url and legalcode_url != canonical_url)
  lic_urls = f"{canonical_url}, legal code: {legalcode_url}" if has_legal else canonical_url
  readme_md = "\n".join([
      "## Source & Attribution",
      "",
      f"- **Title**: *{c_title}*",
      f"- **Author(s)**: {c_authors}",
      f"- **Copyright**: {copyright_md}",
      f"- **Source**: {'; '.join(src_bits)}",
      f"- **Source Paper License**: {full_name} ({lic_urls})",
      f"- **Disclaimer of Warranties**: Provided as-is without warranties of any kind ({sec_ref}see {legalcode_url}).",
      (
          "- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an "
          f"AI-generated mathematical formalization adapted from the source preprint.{sa_note} "
          "No endorsement by or affiliation with the original authors or copyright holders is implied."
      ),
  ])

  src_ref = f"{id_paren}, {abs_url}" if abs_url else id_paren
  doi_ref = f", DOI: https://doi.org/{doi}" if doi else ""
  legal_part = f" (see {legalcode_url})" if has_legal else ""
  target = readme_rel or f"Papers/{slug}/README.md"
  lead = f'Adapted (AI-generated Lean 4 formalization) from: {c_authors}, "{c_title}", {src_ref}{doi_ref}.'
  if req_attr:
    lic_lbl = f"{label} (ShareAlike)" if req_sa else label
    sa_cl = f" (ShareAlike terms of {label} apply)" if req_sa else ""
    sentences = [
        lead,
        f"{copyright_lean}, licensed under {lic_lbl} ({canonical_url}), provided without warranties{legal_part}.",
        f"Modifications: mathematical statements and proofs translated and formalized in Lean 4{sa_cl}; "
        f"no endorsement by the original authors is implied. See {target}.",
    ]
  else:
    sentences = [
        lead,
        f"{copyright_lean}, provided without warranties{legal_part}. Modifications: formalized in Lean 4; "
        f"no endorsement by the original authors is implied. See {target}.",
    ]
  return _wrap_lean_comment_lines(sentences), readme_md
