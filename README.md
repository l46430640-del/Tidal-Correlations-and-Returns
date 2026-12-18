# Tidal correlations and returns

[![Verify Lean proofs](https://github.com/l46430640-del/Tidal-Correlations-and-Returns/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/l46430640-del/Tidal-Correlations-and-Returns/actions/workflows/verify.yml)

How long can two freely falling observers agree on the sequence of tidal events if no signal can pass between them? In a family of inhomogeneous vacuum cosmologies, the two records can agree forever. For typical small changes in the initial expansion, each additional decimal digit of precision buys about **0.97 more eras of agreement**.

## Preprints

Both manuscripts are dated 18 December 2026.

- [How Long Tidal Histories Agree near a Vacuum Singularity](preprints/tidal-correlations.pdf) · 7 pages. The Letter describes the transition from agreement to statistical independence and the precision needed to predict the first unequal bit and the first unequal era length.
- [Tidal returns and the instability of oscillatory singularities in vacuum cosmology](preprints/tidal-returns.pdf) · 105 pages. The longer paper develops the geometric and statistical arguments and studies how changes in the initial data can determine where oscillations persist and where they end. The contents on page 2 link to the individual sections.

The Lean library covers the mathematics of the Letter, including its End Matter, and the corresponding results in Sections 2–6 of the longer paper. The spatial prescriptions in Theorems 2 and 3 of the longer paper are outside this formalization.

## Lean proofs

The [verification record](verification/README.md) links the proof revision cited in both papers to the GitHub Actions run, the local Lean transcript and checksums for the preprints.

The [proof guide](formal/README.md) connects the equations and the figure in *How Long Tidal Histories Agree near a Vacuum Singularity* to Lean declarations. Start with the [existence theorem](formal/Tidal/Assembly/Main.lean#L147) for the common family of observations, the [limits for the disagreement fraction](formal/Tidal/Science/Quantitative.lean#L18), or the [strict warning threshold at one percent failure](formal/Tidal/Assembly/Steps.lean#L98).

With Git, Python 3.11 or later and [elan](https://github.com/leanprover/elan) installed, run the following commands from the repository root.

```sh
cd formal
python -B scripts/check_formal.py
```

See the [first build instructions](formal/README.md#first-build) to download only the required part of the mathlib cache. The check builds the library, audits the axioms and replays the proofs with the Lean kernel.

The figures in both papers show analytic results. No observational or simulation data are needed.

## Rights and citation

The formalization and its documentation are available under the [MIT License](formal/LICENSE). The author reserves all rights in the PDF preprints. See [licensing details](LICENSE.md).

Please cite the relevant preprint using the information in the PDF. To identify the proofs, include the [version cited by both manuscripts](https://github.com/l46430640-del/Tidal-Correlations-and-Returns/tree/2dd773ef04e4ae047fc5f60e07befc735feeea78/formal).
