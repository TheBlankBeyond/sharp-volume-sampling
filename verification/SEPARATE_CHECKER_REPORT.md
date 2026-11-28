# Separate-implementation proof checker

**PASS.** Nanoda 0.4.32, a Rust implementation separate from the Lean kernel, accepted all 286 requested public project declarations and their full proof dependency closure. The final message is `Checked 41260 declarations with no errors`; exit code **0**. Runtime: 21.543 seconds; reported maximum child resident memory: 352,668 KiB.

## Exact inputs and versions

- Lean 4.30.0, commit d024af099ca4bf2c86f649261ebf59565dc8c622.
- Mathlib c5ea00351c28e24afc9f0f84379aa41082b1188f; transitive versions in the supplied Lake lockfile.
- lean4export v4.30.0, commit a3e35a584f59b390667db7269cd37fca8575e4bf; NDJSON format 3.1.0.
- nanoda_lib 0.4.32, commit 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929.
- rustc 1.100.1 (20ddd0171 2026-11-25); locked public Cargo dependencies, optimized release build, Ubuntu 24.04 Linux x86_64.
- Export: 312,108,919 bytes; SHA-256 `1a843664f82c1597170b17e61e57be3bb3b1bcf277975da1ad8bb43efc324392`. The compressed copy and both digests are in verification/export/.

The roots are listed explicitly in PUBLIC_THEOREM_DECLARATIONS.csv and the machine receipt. All 286 were found in the export. The priority targets were sharpMatrixComparison, sharp_constant_isGLB, sharp_constant_sInf, spectral_sharpness_iff, original_spectral_escape, original_fraction_gap_signed_orbit_rigidity, boundary_game_maximum, maximizing_frame_signed_orbit_iff, volume_mean_classical and twoLevel_ratio_limit, each in the PriceOfChoosingTwo namespace.

The exporter recursively visits constants in declaration types and values, and complete mutual-inductive groups. The independent checker reads that closure, rather than assuming project supporting lemmas. The reported declaration total is the checker's actual count. The separate lightweight catalog locates all 286 requested roots; its named-record count is a diagnostic inventory and is not equated to the checker's declaration count. The checker printed the ten central target statements and the admitted axioms after checking. Pretty-printed proof bodies are suppressed; the full proof terms are in the checked export.

## Foundations and trust

Only propext, Classical.choice and Quot.sound were permitted. `unpermitted_axiom_hard_error` was true. No sorryAx, Lean.trustCompiler, compiler-trust or custom mathematical axiom was allowed. Nat and String reduction extensions were enabled explicitly. This trusts the separately implemented checker, its Rust compiler/runtime, the export pathway, those standard axioms and the stated kernel rules; it is not a formal proof of checker soundness. It does not automatically establish that the formal statements match the intended mathematics or that the result is original.

Claude's earlier normal and fresh leanchecker replays were successful same-kernel checks. They remain distinct from this Rust check. 

## Commands and reproduction

Clone leanprover/lean4export at v4.30.0 and build with the pinned Lean toolchain (`lake build`). Clone ammkrn/nanoda_lib at the commit above and run `cargo build --release --locked`; Rust 1.100.1 is the recorded compiler. Then use the repository's scripts/recheck_nanoda.py with both executable paths. Its exact root list and hard-error axiom configuration are supplied in source. The export command is `lake env EXPORTER PriceOfChoosingTwo -- ROOT_1 ... ROOT_286`, with fully qualified names from the index. The checker command is `nanoda_bin CONFIG.json`. The supplied executable script fixes the root list and checker settings. Public receipts omit machine-specific runtime locations.

An offline proof-term recheck is also possible using `--existing-export verification/export/choosing-two.ndjson.gz --checker PATH`. This requires only the checker binary (or its public source and build prerequisites) and the supplied export.

The documented public script was also executed with the bundled compressed export: exit 0, 27.841 seconds, all 286 requested roots and the identical raw export digest. The same raw export digest identifies the checked proof terms.
