# Exact ordinary-GH contraction for finite ultrametrics

This self-contained Lean 4 project formalizes an exact finite-ultrametric
counterexample to preservation of the ordinary Gromov--Hausdorff distance by
the nonempty Hausdorff hyperspace operation. The production declaration is
`Theorem41.exact_ordinary_gh_contraction` in `Theorem41/Solution.lean`.

The mathematical construction is publicly documented in Yoshito Ishiki,
*AI-Assisted Research Report: Finite Hausdorff Hyperspaces and
Gromov--Hausdorff Geometry*, version 1.0, Zenodo (2026),
<https://doi.org/10.5281/zenodo.21913552>. The corresponding repository source
is `paper/sections/appendix.tex`, under the label
`thm:ordinary-ultrametric-contraction`. In the published PDF this is Theorem
5.1, “Exact ordinary-GH contraction,” on page 12. The Lean statement does not
import or otherwise depend on the report or its source files.

## Citation

Yoshito Ishiki, “AI-Assisted Research Report: Finite Hausdorff Hyperspaces and
Gromov--Hausdorff Geometry,” version 1.0, Zenodo, 13 August 2026.
<https://doi.org/10.5281/zenodo.21913552>.

```bibtex
@report{Ishiki2026AIReport,
  author      = {Ishiki, Yoshito},
  title       = {AI-Assisted Research Report: Finite Hausdorff
                 Hyperspaces and Gromov--Hausdorff Geometry},
  institution = {Zenodo},
  type        = {AI-Assisted Research Report},
  version     = {1.0},
  date        = {2026-08-13},
  doi         = {10.5281/zenodo.21913552},
  url         = {https://doi.org/10.5281/zenodo.21913552},
  urldate     = {2026-08-13}
}
```

The two finite hyperspaces are encoded by their nonempty-subset bitmasks.
Their Hausdorff metrics are expressed by the support-block formulas from the
paper: equal masks have distance zero, distinct masks in one support block
have distance two (source) or three (target), and distinct support blocks have
distance ten.

Run:

```text
lake build
lake env lean Theorem41/Solution.lean
```

The project root contains the Palomar submission surface:

- `Challenge.lean` independently defines the concrete statement and contains
  one intentional theorem `sorry`;
- `Solution.lean` imports the placeholder-free production proof;
- `comparator.json` compares
  `Theorem41.exact_ordinary_gh_contraction` and enables NanoDa replay;
- `formalization.yaml` records the source, scope, authorship, AI assistance,
  review status, fidelity boundary, and classifications.

The repository root is the selected Palomar project directory. The root MIT
`LICENSE` applies to the submitted snapshot.

Palomar status: prepared for submission. Publication on GitHub does not by
itself submit or register the result with Palomar.
