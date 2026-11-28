# The Price of Choosing Two

**Mathematics · Original research · The Blank Beyond**

For each ordered positive spectrum of a real 4 × 4 Gram matrix, maximize the best two-column approximation error over real orthogonal orientations. If this maximum is $x_2$ and ordinary size-two volume sampling has mean error $y_2$, then

$$
x_2(\lambda)>\frac{3+\sqrt5}{6}y_2(\lambda),\qquad
\inf_{\lambda>0}\frac{x_2(\lambda)}{y_2(\lambda)}=\frac{3+\sqrt5}{6}.
$$

The infimum is never attained by a positive spectrum. Sharp sequences have $\lambda_3/\lambda_2\to0$ and $\lambda_4/\lambda_3\to1$. The auxiliary real frame problem has maximum $3+\sqrt5$ and a 48-element projector equality orbit; the result includes normalized tail-plane rigidity. See [exact statements](THEOREM_STATEMENTS.md) and the [manuscript](manuscript/main.pdf).

The quantifier order is **spectrum → worst orientation → best pair**. This is not a per-matrix guarantee, an exact fixed-spectrum formula, a new selection algorithm, a speedup, or a resolution of the general Simons Workshop Problem 4.7.

Verify the downloaded files with `python scripts/verify_package.py`. The supplied checksums cover the repository files. Generated build and cache outputs are ignored by Git.

## Read and inspect

- [Public feature](FEATURE.md)
- [Academic source and bibliography](manuscript/main.tex)
- [Formal scope and foundations](verification/FORMAL_SCOPE.md)
- [All 286 public proof declarations](verification/PUBLIC_THEOREM_DECLARATIONS.csv)
- [Separate-checker report](verification/SEPARATE_CHECKER_REPORT.md)
- [Scalar explanation of the quantitative escape bound](proofs/quantitative_escape.md)
- [Academic figure](figures/academic_figure.pdf), [discovery graphic](figures/public_discovery_graphic.svg), [social image](figures/social_1600x1000.png)
- [Limitations, attribution and AI disclosures](LIMITATIONS_AND_AI_DISCLOSURES.md)

## Repository guide

| Directory | Contents |
|---|---|
| `manuscript/` | Academic paper, complete TeX source and build instructions |
| `lean/` | Lean proofs and pinned dependencies |
| `proofs/` | Statement index and supporting mathematical exposition |
| `verification/` | Declaration index, proof export, checker evidence and foundations |
| `scripts/` and `data/` | Reproducible exact checks, certificates and finite controls |
| `figures/` | Scientific graphics and underlying mathematical data |
| `licenses/` and `vendor/` | Third-party notices and small offline Python dependencies |

## Exact and finite computational reproduction

Use Python 3.12 or a compatible Python 3 version:

```text
python -m venv .venv
# Activate the environment using your operating system's normal command.
python -m pip install --no-index --find-links vendor/python --require-hashes -r requirements-offline-hashed.txt
python verify.py
python scripts/check_denominators.py
python scripts/check_sun_family.py
python scripts/check_ancillary_orbit.py
python scripts/check_fixed_plane_curve.py
python scripts/audit_final_figures.py
```

The first command suite runs eight exact and finite checks, including coefficient, boundary and negative controls. The targeted scripts reproduce the denominator identities, Sun-family calculation, ancillary exact orbit facts and fixed-plane plot identities without numerical searches. The last uses 120-digit complementary-inverse arithmetic to check the supplied 100-digit primal figure data. These computations support reproducibility; they do not replace a universal proof. No optimizer package or numerical search is required for these jobs.

## Lean build

Lean **4.30.0**, commit `d024af099ca4bf2c86f649261ebf59565dc8c622`, is pinned by `lean/lean-toolchain`. Mathlib is pinned to `c5ea00351c28e24afc9f0f84379aa41082b1188f`; all transitive revisions are in `lean/lake-manifest.json`.

```text
cd lean
lake exe cache get
lake build
lake env lean PriceOfChoosingTwo/Audit.lean
```

The cache command is optional. A source-only build can instead use `lake build` after obtaining the pinned public dependencies. The independently reviewed from-source build completed 2,686 jobs; job counts vary by platform and build configuration. No private research directory is required. Lean, Git, public dependency downloads or a compatible local cache are external requirements. Use a short physical checkout path on Windows.

All 286 audited public proofs report only `propext`, `Classical.choice` and `Quot.sound`. The boundary theorem is formalized over orthonormal frames; the conventional abstract-projector representation, complement-orbit identity and exact count of 48 are separately scoped ancillary facts. No exact optimized finite-spectrum formula is claimed.

## Separate implementation check

Nanoda **0.4.32**, source commit `0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929`, accepted the export of all 286 roots and their full proof dependency closure: **41,260 declarations**, exit **0**. Only the three axioms above were permitted; Nat and String extensions were enabled. The export uses lean4export tag **v4.30.0**, commit `a3e35a584f59b390667db7269cd37fca8575e4bf`.

Build those public tools at the pinned commits, then run from this repository:

```text
python scripts/recheck_nanoda.py --exporter /path/to/lean4export --checker /path/to/nanoda_bin
```

Alternatively, recheck the supplied compressed export without re-exporting:

```text
python scripts/recheck_nanoda.py --existing-export verification/export/choosing-two.ndjson.gz --checker /path/to/nanoda_bin
```

Rust and its locked public crate dependencies are needed to build nanoda. The checker is a distinct implementation from Lean's kernel; Claude's earlier successful `leanchecker` replays used the same Lean kernel. See the report for versions, hashes, scope, trust assumptions and actual results. A checker does not verify that the mathematical statement was encoded faithfully or establish originality.

## Figures and manuscript

```text
python -m pip install -r requirements-plot-lock.txt -r requirements-docs.txt
python scripts/build_visualization.py
python scripts/audit_final_figures.py
cd manuscript
tectonic --keep-logs main.tex
cd ..
python scripts/sanitize_document_metadata.py
```

Plot dependencies are separate from the small offline core. A TeX runtime and normal public TeX packages are external. `main.tex` uses the supplied `../figures/academic_figure.pdf` and `checker-status.tex`. The data describe one fixed limiting-extremal plane, not a claimed finite-spectrum optimizer. The logarithmic plot resolves strict nonattainment.

## Attribution and research status

The volume-sampling identities, inverse-submatrix formulation and limiting mechanism are established prior work. The displayed extremal frame is in Sun's three-block family, equations (8), (11), with block sizes (1,1,2); no originality is claimed for the construction. The proposed contribution is the matching global bound, equality classification, universal strict spectral comparison and the two rigidity results. Bibliographic metadata, precise locations and the bounded source-access limitation are documented in the manuscript and limitations file. Scholarly priority is not asserted definitively.

This research was conducted through AI systems under human editorial direction at The Blank Beyond. OpenAI Codex performed research, proof development, computation, formalization and writing. Anthropic Claude conducted independent cross-model blind and comprehensive reviews and rebuilt the Lean/Mathlib environment from source. No independent human academic peer review has taken place. The Blank Beyond is the anonymous editorial publication brand, not an invented named mathematician.

Licensing is documented in [LICENSE](LICENSE) and [CONTENT_LICENSE.md](CONTENT_LICENSE.md). Third-party dependencies retain their own licenses.

*Discovery is far from over.*
