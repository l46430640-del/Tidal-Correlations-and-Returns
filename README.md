# Tidal correlations and returns

How long can two freely falling observers agree on the sequence of tidal events if no signal can pass between them? In a family of inhomogeneous vacuum cosmologies, the two records can agree forever. For typical small changes in the initial expansion, each additional decimal digit of precision buys about **0.97 more eras of agreement**.

## Lean proofs

The [proof guide](formal/README.md) connects the equations and the figure in *How Long Tidal Histories Agree near a Vacuum Singularity* to Lean declarations. Start with the [existence theorem](formal/Tidal/Assembly/Main.lean#L147) for the common family of observations, the [limits for the disagreement fraction](formal/Tidal/Science/Quantitative.lean#L18), or the [strict warning threshold at one percent failure](formal/Tidal/Assembly/Steps.lean#L98).

With Git, Python 3.11 or later and [elan](https://github.com/leanprover/elan) installed, run the following commands from the repository root.

```sh
cd formal
python -B scripts/check_formal.py
```

See the [first build instructions](formal/README.md#first-build) to download only the required part of the mathlib cache. The check builds the library, audits the axioms and replays the proofs with the Lean kernel.

## License

The formalization is available under the [MIT License](formal/LICENSE). See [licensing details](LICENSE.md) for third-party notices.
