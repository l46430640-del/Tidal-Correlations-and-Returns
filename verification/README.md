# Lean verification for the 18 December 2026 preprints

**[GitHub Actions run #1](https://github.com/l46430640-del/Tidal-Correlations-and-Returns/actions/runs/50250746042) passed on 18 December 2026** in 21 min 45 s. The [workflow](../.github/workflows/verify.yml) used a fresh Linux runner with the required mathlib cache. It built the research libraries from source, checked theorem statements, audited axiom dependencies and replayed the proofs with the Lean kernel.

Both preprints cite [the Lean sources at `2dd773e`](https://github.com/l46430640-del/Tidal-Correlations-and-Returns/tree/2dd773ef04e4ae047fc5f60e07befc735feeea78/formal). The [preprint release](https://github.com/l46430640-del/Tidal-Correlations-and-Returns/tree/7e6ec57f380714a3c15c8757569b36ff7ab7b5d8/preprints) and the [revision checked by GitHub Actions](https://github.com/l46430640-del/Tidal-Correlations-and-Returns/tree/c8659faba1f3069ed62a77ff670eaae066b01efc/formal) share the same `formal/` Git tree, `b55a1b631194304d7c2afe68793e594140f6edb1`.

## What passed locally

The [transcript](lean-4.33.1.txt) records the source check, build, axiom audit and kernel replay on 18 December 2026 with Lean 4.33.1. This run reused a build cache. Before and after the run, all 1,322 Lean and Lake inputs matched the published files byte for byte, and the ten dependencies matched the revisions in the [manifest](../formal/lake-manifest.json).

| Check | Result |
| --- | --- |
| [Source inventory](../formal/scripts/check_sources.py) | 1,316 proof modules. The [guide](../formal/README.md#from-the-letter-to-lean) links the 28 equations and Fig. 1 to 165 distinct theorems. |
| Build | Lake built `Tidal` with warnings treated as errors. |
| [Axiom audit](../formal/Audit.lean) | Lean checked the principal theorem statements and examined 20,154 declarations in `Tidal` and 706 in the imported `BianchiIX` modules. The only axioms allowed were `propext`, `Classical.choice` and `Quot.sound`. |
| [Kernel replay](../formal/Replay.lean) | Lean replayed 1,360 modules with 20,899 safe entries, including 15,208 theorems. These counts include generated declarations. |

The transcript lists 2,713 individual axiom reports. See the reports for [vacuum solutions](lean-4.33.1.txt#L944), [one perturbation curve](lean-4.33.1.txt#L848) and [the common family of observations](lean-4.33.1.txt#L1439).

The checks apply to the Lean statements and their proofs. The [proof guide](../formal/README.md) explains their connection to the Letter. The spatial prescriptions in Theorems 2 and 3 of the longer preprint lie outside this formalization.

## Reproduce the checks

To reproduce the proof check, follow the [first build instructions](../formal/README.md#first-build). To verify the files, run these commands from the root of the checkout containing this record. The tree ID should match the one above, and the SHA-256 checks should pass for both PDFs and the transcript.

```sh
git rev-parse HEAD:formal
sha256sum -c verification/SHA256SUMS
```
