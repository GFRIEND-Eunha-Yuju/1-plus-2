# Section 4 — historical accepted partial Lean sources

**This is not a completed proof of Section 4.** This is a source-only archival snapshot of partial components accepted before the paused proof task. No Lean execution, proof replay, or new acceptance was performed while making this archive.

## Snapshot

- Date: 2026-12-07 (Asia/Shanghai).
- 1548 unique per-package Lean files; 1544 distinct source SHA256 values.
- Source bytes collected for 79/151 accepted component entries. A package count is not a count of completed mathematical cells.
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

## Additional baseline and evidence

`baseline-numeric-project/` exposes the 16 Lean files and three project configuration files already contained in the original root ZIP, each verified against its original SHA256 manifest. This is a numeric-table baseline, not an additional completed Section 4 theorem.

`packages/*/evidence/` contains path-minimized copies of historical acceptance JSON. Each copy identifies the hash of the original record; that original hash is **not** claimed to be the hash of the transformed copy. Published file hashes are in `SHA256SUMS`.

`verify_archive.py` checks the delivered file hashes without running Lean. `SOURCE-IMPORT-INDEX.json` is a text-level navigation aid, not an import-closure or build certificate.

## Archive selection correction (2026-12-07)

The first upload included 10 historical failed, exploratory or superseded source variants from mixed component snapshots. They have been removed from the current archive using exact receipt-bound source allowlists; prior Git commits are not rewritten. This correction does not change the accepted mathematical checkpoint or any original source bytes. `ARCHIVE-CORRECTIONS.json` records the removed hashes and selection evidence.

The supplement adds 153 distinct per-component source files from 157 exact routes. Duplicate content is stored once per component. It also recovers 29 previously unavailable local routes via matching remote bytes and adds the previously omitted `first_source` supplemental receipt. There are still 72 component entries without collected sources, and dependency closure remains incomplete. Zero unavailable routes among the selected pins is **not** a claim that all completed work has been collected.
