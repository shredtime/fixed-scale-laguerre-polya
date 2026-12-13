# Third-party software and typesetting

The proof uses Lean 4.36.0 and Mathlib. The pinned toolchain is specified in `lean-toolchain`. The exact Git revisions and upstream locations of the nine Lake packages are in `lake-manifest.json`.

| Component | Role | Upstream license |
|---|---|---|
| Lean, including Lake | Compiler, kernel and build tools | Apache-2.0 for Lean, with additional component notices in the binary distribution |
| Mathlib | Direct library dependency | Apache-2.0 |
| aesop, batteries, importGraph, LeanSearchClient, plausible, proofwidgets, Qq | Inherited Lake packages | Apache-2.0 |
| Cli | Inherited Lake package | MIT |

The archive omits the toolchain, package trees, build caches and compiled proof objects. Each package carries its own `LICENSE`. The Lean distribution includes `LICENSE` and `LICENSES`. Retain the relevant upstream terms and notices if redistributing those components. These license identifiers describe external software only.

The PDF uses embedded subsets of Microsoft Cambria, Cambria Math, Calibri and Consolas, with the fonts' own notices preserved. The subsets are for document rendering. No standalone font files are supplied. The LaTeX source uses separately installed packages and can produce different typography.
