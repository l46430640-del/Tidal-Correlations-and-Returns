# Lean verification for the 21 December 2026 preprints

Both manuscripts cite [the proof sources at `a036b65`](https://github.com/l46430640-del/Tidal-Correlations-and-Returns/tree/a036b65ba897ccaee034a803cf6795bb14e1100e/formal). The Git tree of `formal/` is `1f26a4ac3c5abd8d905a5fe6d1f35517491b2fe1`. The [long paper index](../formal/RETURNS.md) and the [Letter guide](../formal/README.md#from-the-letter-to-lean) use the same revision.

**[GitHub Actions run #2](https://github.com/l46430640-del/Tidal-Correlations-and-Returns/actions/runs/50716263156) passed on 21 December 2026** in 1 h 3 min 49 s. The [verification job](https://github.com/l46430640-del/Tidal-Correlations-and-Returns/actions/runs/50716263156/job/156498025703) ran on a fresh Ubuntu 24.04 runner. It checked both guides, fetched the locked dependencies and the required mathlib cache, built the proof libraries with warnings treated as errors, audited the axioms and replayed the proofs with the Lean kernel.

The [revision checked by the workflow](https://github.com/l46430640-del/Tidal-Correlations-and-Returns/tree/5c16a66171f1bb0741bff7168dc33f796898955c) contains the [two preprints](https://github.com/l46430640-del/Tidal-Correlations-and-Returns/tree/5c16a66171f1bb0741bff7168dc33f796898955c/preprints) and exactly the same `formal/` tree as the version cited in both papers. See the [workflow at that revision](https://github.com/l46430640-del/Tidal-Correlations-and-Returns/blob/5c16a66171f1bb0741bff7168dc33f796898955c/.github/workflows/verify.yml).

## Local verification

The [Lean 4.33.1 transcript](lean-4.33.1.txt) combines the source check, build status, axiom reports and kernel replay on 21 December 2026. The build check reused compiled modules. Before and after the Lean checks, all 2,889 Lean and Lake inputs matched the published files byte for byte. The ten dependencies matched their locked revisions in the [manifest](../formal/lake-manifest.json).

| Check | Result |
| --- | --- |
| [Sources and guides](../formal/scripts/check_sources.py) | 2,883 proof modules in 2,898 tracked files. The long paper index links to 689 distinct theorems, the Letter guide to 185, with 822 distinct theorems across the two. |
| [Build](lean-4.33.1.txt#L5) | Lake reported all targets up to date with warnings treated as errors and building disabled (`lake --wfail --no-build build Tidal`). |
| [Statements and axioms](../formal/Audit.lean) | Lean checked 57 statement examples. The recursive audit covered 37,901 declarations in `Tidal` and 706 in its `BianchiIX` imports, allowing only `propext`, `Classical.choice` and `Quot.sound`. |
| [Kernel replay](../formal/Replay.lean) | Lean replayed 2,927 modules with 38,757 safe entries, including 28,343 theorems. The counts include generated declarations. All 5,665 explicitly audited theorem names were present in the replayed environment. |

## Selected axiom reports

Each entry below opens an individual report in the transcript. The guides describe the mathematical connection between the printed statements and the Lean theorems.

- [Recovery from one tidal matrix](lean-4.33.1.txt#L5462) and [the distribution of tidal returns](lean-4.33.1.txt#L5467)
- [Ending oscillations](lean-4.33.1.txt#L4636), [starting oscillations](lean-4.33.1.txt#L4638) and [a single sequence for the spatial prescriptions](lean-4.33.1.txt#L5559)
- [Terminal momentum](lean-4.33.1.txt#L5672) and [the two families of records](lean-4.33.1.txt#L1440)
- [The exact forecast law](lean-4.33.1.txt#L2777), [critical tolerances](lean-4.33.1.txt#L2779), [the lower bound](lean-4.33.1.txt#L2793) and [attainment](lean-4.33.1.txt#L2800)

## Reproducing the checks

For a fresh build, follow the [Lean instructions](../formal/README.md#first-build). To compare this checkout with the proof tree and verify both PDFs and the transcript, run the following from the repository root.

```sh
git rev-parse HEAD:formal
sha256sum -c verification/SHA256SUMS
```

The first command should print the tree ID above. The second should report `OK` for all three files. The [record for the 18 December preprints](https://github.com/l46430640-del/Tidal-Correlations-and-Returns/tree/434e05a899f4c94685901a310b667724984ad00f/verification) remains available with those versions.
