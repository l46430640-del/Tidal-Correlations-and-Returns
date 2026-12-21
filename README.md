# Tidal correlations and returns

[![Verify Lean proofs](https://github.com/l46430640-del/Tidal-Correlations-and-Returns/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/l46430640-del/Tidal-Correlations-and-Returns/actions/workflows/verify.yml)

Two freely falling observers who cannot exchange signals can record the same infinite sequence of tidal events. In a family of inhomogeneous vacuum cosmologies, a small local change in the initial expansion typically makes the records statistically independent. Each extra decimal digit of precision in the expansion buys about **0.97 more eras of agreement**.

## Preprints and Lean proofs

Both preprints were revised on **21 December 2026**. The guides give the printed page, mathematical content and links to the corresponding Lean declarations.

| Preprint | Theorem guide |
| --- | --- |
| [Tidal returns and the instability of oscillatory singularities in vacuum cosmology](preprints/tidal-returns.pdf) · 136 pages | [24 numbered results](formal/RETURNS.md) · [218 equations and Figure 1](formal/RETURNS.md#equations-and-figure) |
| [How Long Tidal Histories Agree near a Vacuum Singularity](preprints/tidal-correlations.pdf) · 7 pages | [28 equations and Figure 1](formal/README.md#from-the-letter-to-lean), including the End Matter · [Optimal prediction](formal/README.md#exact-prediction-at-any-tolerance) |

### What can an observer infer?

- **From a single event.** Fix the initial area, period, twist, additive shear and initial connections in the radial family. A tidal matrix in the marked normal frame at a known spatial label determines the area of the event and the whole solution. [Theorem 1](formal/RETURNS.md#theorem-1) also gives the rate of transitions in the observer's remaining proper time.
- **From a finite history.** Arbitrarily close initial data can end the oscillations on most of the circle or start them near a homogeneous Kasner solution. [Theorems 2 and 3](formal/RETURNS.md#theorem-2) give the spatial prescriptions. [Proposition 23](formal/RETURNS.md#proposition-23) gives the local construction.
- **From two records.** One observer can measure the minimum failure rate for predicting when the bits and the era lengths first disagree, at a prescribed lead and precision. Two current readings and the round number attain that minimum. [Theorem 21](formal/RETURNS.md#theorem-21) and [Eq. (19) of the Letter](formal/README.md#exact-prediction-at-any-tolerance) include the critical tolerances.

Both figures show analytic results. The papers use no external dataset.

## Verification

Both papers cite [the same Lean 4.33.1 sources](https://github.com/l46430640-del/Tidal-Correlations-and-Returns/tree/a036b65ba897ccaee034a803cf6795bb14e1100e/formal). [GitHub Actions run #2](https://github.com/l46430640-del/Tidal-Correlations-and-Returns/actions/runs/50716263156) verified that proof tree on a fresh Linux runner. The [verification record](verification/README.md) links the revisions, [kernel replay](verification/lean-4.33.1.txt#L5703) and [checksums](verification/SHA256SUMS).

To check the source inventory, dependency pins and both theorem guides in a Git checkout, use Python 3.11 or later from the repository root.

```sh
python -B formal/scripts/check_sources.py
```

This check requires no Lean build. To compile, audit the axioms and replay the proofs, follow the [first build instructions](formal/README.md#first-build). The download script requests the part of the mathlib cache used by the imports.

## Rights and citation

The formalization and documentation are available under the [MIT License](formal/LICENSE). The author reserves all rights in the PDF preprints. See the [licensing details](LICENSE.md).

Please cite the relevant preprint using the information in the PDF. To identify the proofs, include [revision `a036b65`](https://github.com/l46430640-del/Tidal-Correlations-and-Returns/tree/a036b65ba897ccaee034a803cf6795bb14e1100e/formal).
