# Verification evidence

The supplement contains Lean proof sources, the declaration index and dependency map, exact computational certificates, figure data and scoped verification records.

Anthropic Claude independently rebuilt Lean and Mathlib from source, audited all 286 indexed declarations and replayed the dependency closure using the Lean kernel. Nanoda 0.4.32 subsequently checked 41,260 declarations covering all 286 roots using a separate implementation. Its permitted axioms were `propext`, `Classical.choice` and `Quot.sound`; Nat and String extensions were enabled. The exact compressed export is supplied with its checksum. `SOURCE_IDENTITY.json` records the proof-source hashes.

The Python suite checks coefficient identities, boundary faces and finite matrix controls. Mutation checks document both detected errors and their inability to audit arbitrary prose. These computational checks do not replace the mathematical proofs. The figure data have a separate complementary-inverse recomputation.

See `FORMAL_SCOPE.md` for the distinction between formal central theorems and conventionally proved ancillary facts, and the repository's limitations document for AI involvement, the absence of human academic peer review and source-access limitations. Formal verification does not establish scholarly originality.
