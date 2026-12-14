# From Quantum Mechanics to Prime Counting: SU(2) Wilson Loops and the Riemann Hypothesis

**Roger Cooperman** ([ORCID 0009-0009-5011-2135](https://orcid.org/0009-0009-5011-2135)) and
**A.E. Petrunina V.V.** ([ORCID 0009-0002-4595-736X](https://orcid.org/0009-0002-4595-736X))
XISOSIS Institutional Research Paper, Vienna, 14 December 2026

GitHub: [GITHUB PLACEHOLDER]
DOI: [DOI PLACEHOLDER]

## What is new in this paper

- **A concrete lattice.** SU(2) gauge fields on the primitive cycles of an explicit 2-complex, one primitive loop for each prime, rather than a hypothetical Hamiltonian.
- **An explicit observable.** The Wilson-loop prime count Ḡ∞(x), with every term computed at x = 10.
- **A machine-checkable equivalence.** The Lean 4 theorem `frontier_equivalence_iff_rh` proves that the Wilson-loop bound |Ḡ∞(x) − x| = O(x^½ log²x) holds exactly when the Riemann hypothesis does.
- **Timing.** Among the first papers to apply the newly announced proof of the Riemann hypothesis (L. Alpöge, 20 November 2026; machine-checked, not yet refereed) to a physical model. Theorem 6 transfers it to the lattice: the Wilson-loop prime count has square-root error, under Rules 1 and 3 of the model.

## Contents

| Path | Description |
|---|---|
| `paper/From-Quantum-Mechanics-to-Prime-Counting.pdf` | The white paper (PDF) |
| `paper/From-Quantum-Mechanics-to-Prime-Counting.docx` | The white paper (Word) |
| `lean/EmergentWilson/*.lean` | Lean 4 listings from Appendix A: Lattice, Zeta, Vortex, Spectrum, Criterion, Building |
| `lean/lakefile.lean`, `lean/lean-toolchain` | Lake project targeting Lean v4.14.0 and Mathlib v4.14.0 |
| `CITATION.cff` | Citation metadata |
| `LICENSE` | MIT licence |

## Building the Lean files

```bash
cd lean
lake exe cache get
lake build
```

**Status:** the listings have not yet been compiled against Mathlib. Lines completed from cut-off source screenshots are marked `-- completed`. Reports of compilation errors are welcome as GitHub issues.

## Critical review

We invite critical review from mathematicians and physicists, especially on Rules 1 and 3, Lemma 3 and the corrected direction of Step 5 (Section 7.5).

## How to cite

Roger Cooperman and A.E. Petrunina V.V. (2026). *From Quantum Mechanics to Prime Counting: SU(2) Wilson Loops and the Riemann Hypothesis.* XISOSIS Institutional Research Paper, Vienna. DOI [DOI PLACEHOLDER].
