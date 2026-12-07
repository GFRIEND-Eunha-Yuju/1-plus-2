# Section 4 — historical accepted partial Lean sources

**This is not a completed proof of Section 4.** This is a source-only archival snapshot of partial components accepted before the paused proof task. No Lean execution, proof replay, or new acceptance was performed while making this archive.

## Snapshot

- Date: 2026-12-07 (Asia/Shanghai).
- 1405 unique per-package Lean files; 1401 distinct source SHA256 values.
- Source bytes collected for 62/151 accepted component entries. A package count is not a count of completed mathematical cells.
- Every included Lean file was compared byte-for-byte by SHA256 with an existing source pin.
- Accepted checkpoint SHA256: `02d8064400f2a9ef0c2f7bedf6369d9cd575ae9dd18e43787fadd809a30dd3c1`.
- Missing routes and excluded drafts/failures are listed in `MISSING-SOURCES.json`. **The complete import closure has not been assembled or independently built.**

## Recorded mathematical coverage

- Ordinary lower-bound cells: **896 / 2019**.
- Endpoint cells: **2019 / 2019**.
- Triple upper-bound cells: **2 / 2019**.
- Two-sided cells: **2**; unified/additive cells: **1**.
- Continuous finite prefix: **564394714112**. The remaining global finite gap is **OPEN**.
- Final gate: **NOT_RUN**. Section 4 remains incomplete.

## Layout and semantics

`packages/<component>/sources/<hash-prefix>/<original-name>.lean` preserves each file's original bytes and separates conflicting historical variants. `ARCHIVE-MANIFEST.json` records original logical paths, hashes, package scope and provenance. Hash-based directories are archival storage, **not a ready-to-build Lean import layout**.

`ACCEPTANCE-SCOPE.json` in each package distinguishes ordinary cell results, auxiliary lemmas, numerical leaves, conditional consumers, source bridges and historical exceptions. The status is copied from prior evidence; it is not a fresh audit. Some components retain assumptions and historical axiom exceptions. Static axiom/unsafe/native_decide indicators are reported in the manifest, without presenting a lexical scan as an axiom audit.

Shared snapshots were restricted to their corresponding accepted component prefixes. Explicit failure/candidate/history paths, diagnostic probes and proof admission tokens were excluded pending review. Manifest membership alone does not establish theorem acceptance; existing evidence and its limitations remain authoritative. Generated metadata minimizes host-specific paths; source bytes are not rewritten.

## Integrity

From this folder, `shasum -a 256 -c SHA256SUMS` checks the delivered files. This command checks transport integrity only; it does not run Lean.

The original root ZIP in this repository is preserved unchanged. Toolchains, `.olean` files, private credentials and large raw runtime logs are not included.
