# Existing numeric-table baseline (source extraction)

These 16 Lean files and their three project configuration files were extracted without changes from the ZIP already present at the repository root. Every file was checked against that ZIP's `SHA256SUMS`.

The baseline verifies the frozen numeric table and its interval/printed-margin statements. It does **not** establish that all printed bounds bound the actual ordinary sieve and triple sums; it does not complete Section 4. See the original ZIP README for the historical acceptance scope.

`lean/` retains the original source layout and the Lean 4.30.0 / pinned mathlib configuration. Dependencies, compiled caches, numerical certificates, scripts and logs are not duplicated here; obtain the full original bundle from the root ZIP. No build or proof replay was run during extraction.
