# Proof guide

The main theorem is [`Letter.exists_assembled_letter`](Tidal/Assembly/Main.lean#L147). Fix a positive tolerance for the fraction of the circle left outside the two observing arcs. The theorem selects arbitrarily late initial slices with a set of expansion rates of positive measure. Each base rate has a set of positive changes of right density one at zero. The observer positions and velocities can be chosen **after** this set. The construction uses the same two families of records throughout.

For a single perturbation curve, start with [`Letter.exists_full_letter`](Tidal/Science/Main.lean#L52). The area coordinate existence theorem [`AreaWave.existence`](Tidal/AreaWave/Existence.lean#L81) supplies the underlying vacuum solutions. The [observable signals](Tidal/Science/Readings.lean) and [comparison laws](Tidal/Science/Quantitative.lean) specify which events the observers count and how the limits are taken.

## Checking the proofs

Use Git, Python 3.11 or later and [elan](https://github.com/leanprover/elan). Run the commands from this directory. The toolchain file selects Lean 4.33.1. The Lake manifest pins the dependencies, including [the Bianchi IX library](https://github.com/l46430640-del/ERA-STATISTICS-FORMAL/tree/d74c241819f896ab8d050b21ace80c8e90eabd9e).

### First build

On a fresh checkout the following commands fetch the dependencies and the part of the mathlib cache reached by the imports. In PowerShell, replace the first line with `$env:MATHLIB_NO_CACHE_ON_UPDATE = "1"`.

```sh
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake env lean --version
python -B scripts/fetch_mathlib_cache.py
python -B scripts/check_formal.py
```

### Subsequent checks

Run `python -B scripts/check_formal.py`. Add `--archive` when working from an extracted source archive without Git. The script checks the source inventory, theorem links and dependency pins, builds `Tidal` with warnings treated as errors, then runs [Audit.lean](Audit.lean) and [Replay.lean](Replay.lean).

The audit checks the types of the principal results. For all declarations in the imported `Tidal` and `BianchiIX` modules it allows only `propext`, `Classical.choice` and `Quot.sound`. Replay starts with the external dependencies and checks both libraries in import order using the Lean kernel. The source checks run separately with `python -B scripts/check_sources.py`.

## From the Letter to Lean

Numbers refer to *How Long Tidal Histories Agree near a Vacuum Singularity*. Each link opens a theorem declaration. Add the namespace `Tidal.` to the names shown. In Lean, bit `i` corresponds to bit `i + 1` in the paper. A length belongs to its starting bit. The two common prefix lengths count completed agreements before the first differences.

| Item | Mathematical content | Selected theorems |
|---|---|---|
| (1) | Measured Weyl tensor and changes of frame | [`Frame.coordinate_weyl`](Tidal/Frame/Coframe.lean#L198), [`Gauge.observer`](Tidal/Gauge/Invariants.lean#L59), [`Letter.Actual.oriented`](Tidal/Science/Axes.lean#L91) |
| (2) | Crossings, transversality and the two bit labels | [`Letter.Actual.encounters`](Tidal/Science/Signal.lean#L34), [`Letter.Actual.transversality`](Tidal/Science/Signal.lean#L86), [`Letter.Actual.labels`](Tidal/Science/Display.lean#L61), [`Letter.Actual.anticipate`](Tidal/Advance/Precursor.lean#L35) |
| (3) | Frequency matrices before and after the change | [`Letter.Law.statistics`](Tidal/Science/Records.lean#L79), [`diagonal_matrix`](Tidal/Statistics/Records.lean#L69), [`product_matrix`](Tidal/Statistics/Records.lean#L105) |
| (4) | Finite prefixes and the two orders of limits | [`Letter.Family.finite_slabs`](Tidal/Science/Stability.lean#L30), [`Letter.Family.prefixes`](Tidal/Science/Prefix.lean#L15), [`Letter.Law.orders`](Tidal/Science/Horizon.lean#L54) |
| (5) | Entropy, lifetime and decimal precision | [`Entropy.mean`](Tidal/Entropy/Mean.lean#L105), [`Letter.Law.lifetime`](Tidal/Science/Horizon.lean#L66), [`Letter.Law.decimal`](Tidal/Science/Horizon.lean#L71), [`Letter.per_digit`](Tidal/Science/Decimals.lean#L13) |
| (6) | Uniform crossover and the first fresh window | [`Letter.Law.uniform`](Tidal/Science/Horizon.lean#L60), [`Letter.Law.quarter`](Tidal/Science/Profile.lean#L63), [`Letter.Law.fresh_limit`](Tidal/Science/Profile.lean#L30) |
| Fig. 1 | Cumulative and interval disagreement curves | [`Letter.Law.window`](Tidal/Science/Profile.lean#L18), [`Letter.Law.quantitative`](Tidal/Science/Quantitative.lean#L62) |
| (7) | Kasner parameter from either crossing | [`Taub.classify`](Tidal/Taub/Classification.lean#L12), [`Taub.Transition.values`](Tidal/Taub/Events.lean#L63), [`Letter.Actual.calibration`](Tidal/Science/Display.lean#L84) |
| (8) | Reconstruction of the metric and independent curvature invariants | [`Dual.once`](Tidal/Dual/Circle.lean#L41), [`Dual.reconstruct`](Tidal/Dual/Exchange.lean#L42), [`Letter.Family.spacetime_rank`](Tidal/Science/Invariant.lean#L71) |
| (9) | Weyl spectrum in the Taub limit | [`Taub.peak`](Tidal/Taub/Label.lean#L86), [`Taub.Profile.diagonal`](Tidal/Taub/Tide.lean#L43), [`Zoom.taub_passage`](Tidal/Near/Peak.lean#L88) |
| (10) | Shapes in an era and measured lengths | [`Shadow.Regular.era`](Tidal/Phase/Eras.lean#L100), [`Timing.Chain.members`](Tidal/Timing/Events.lean#L119), [`Letter.Logbook.digits`](Tidal/Science/Logbook.lean#L62) |
| (11) | Gauss law and ranks | [`Generic.radial`](Tidal/Generic/Survey.lean#L83), [`Generic.Excerpt.blocks`](Tidal/Generic/Law.lean#L35), [`Ranks.uniform`](Tidal/Ranks/Uniform.lean#L34) |
| (12) | Frequency of two consecutive ones | [`Ranks.ones_probability`](Tidal/Ranks/Branches.lean#L156), [`Letter.memory_decimal`](Tidal/Science/Decimals.lean#L44), [`Letter.PairData.memory`](Tidal/Science/Ranks.lean#L70) |
| (13) | Proper lifetime and the double logarithmic clock | [`Letter.Logbook.finite_lifetime`](Tidal/Science/Ages.lean#L66), [`Duration.Schedule.watch_close`](Tidal/Duration/Schedule.lean#L74), [`Letter.PairData.marginal`](Tidal/Science/Marginal.lean#L66) |
| (14) | Proper time left on both sides at the first unequal bit | [`Letter.Law.clocks`](Tidal/Science/Clock.lean#L92), [`Letter.Law.runout`](Tidal/Science/Remaining.lean#L63) |
| (15) | Spectral projectors, choice of branch and the two clocks | [`Principal.fractions`](Tidal/Principal/Norm.lean#L58), [`Optics.branch`](Tidal/Optics/Star.lean#L70), [`Letter.Actual.both_clocks`](Tidal/Science/Chronometer.lean#L48), [`Rest.quadrature`](Tidal/Rest/Integral.lean#L21) |
| (16) | Passage counts at a common curvature threshold | [`Cutoff.two`](Tidal/Cutoff/Counts.lean#L80), [`Trim.Law.minimum`](Tidal/Trim/Scale.lean#L106), [`Trim.Law.ratios`](Tidal/Trim/Scale.lean#L180), [`Trim.Law.one_era`](Tidal/Trim/Scale.lean#L212) |
| (17) | Cylinder probabilities, entropy and mutual information | [`Entropy.Point.surprise`](Tidal/Entropy/Shannon.lean#L82), [`Entropy.shannon`](Tidal/Entropy/Shannon.lean#L95), [`Entropy.information_rate`](Tidal/Entropy/Shannon.lean#L143) |
| (18) | Denominators from the observed counts | [`Letter.Logbook.Q_eq`](Tidal/Science/Horizon.lean#L24), [`Letter.Law.earliest`](Tidal/Science/Horizon.lean#L81), [`Letter.Law.prediction`](Tidal/Science/Horizon.lean#L89) |
| (19) | Precision cost, the strict one percent threshold and frequency bands | [`Letter.Assembly.Steps.cost_range`](Tidal/Assembly/PriceWindow.lean#L60), [`Letter.Assembly.Steps.percent`](Tidal/Assembly/Steps.lean#L98), [`Letter.Assembly.Steps.measured`](Tidal/Assembly/Frequencies.lean#L58), [`Letter.Assembly.Allowance.from_pair`](Tidal/Assembly/Allowance.lean#L78) |
| (20) | Fixed initial metric and variation of scalar curvature | [`Letter.Family.geometry`](Tidal/Science/Spacetime.lean#L46), [`Data.Setup.initial_data`](Tidal/Data/Shield.lean#L111), [`Letter.Family.scalar_variation`](Tidal/Science/Cauchy.lean#L34) |
| (21) | Smooth perturbation, twist and launch derivative | [`Data.smooth`](Tidal/Data/Slice.lean#L100), [`Data.amplitude`](Tidal/Data/Geometry.lean#L80), [`Data.fixed_twist`](Tidal/Data/Geometry.lean#L47), [`Letter.Observed.generator`](Tidal/Science/Geometry.lean#L86) |
| (22) | Second fundamental form and vacuum constraints | [`Data.matrix`](Tidal/Data/Slice.lean#L86), [`Intrinsic.hamiltonian`](Tidal/Intrinsic/Scalar.lean#L46), [`Intrinsic.codazzi`](Tidal/Intrinsic/Momentum.lean#L55), [`Letter.Family.constraints`](Tidal/Science/Cauchy.lean#L25) |
| (23) | Horizon and local agreement of the metrics | [`Causal.horizon_bound`](Tidal/Causal/Radius.lean#L80), [`Domain.agreement`](Tidal/Domain/Areal.lean#L107), [`Letter.Family.shield`](Tidal/Science/Protection.lean#L38), [`Letter.Family.identical`](Tidal/Science/Protection.lean#L86) |
| (24) | Radial equations and invariant volume | [`Areal.equations`](Tidal/Areal/Equations.lean#L51), [`Areal.divergence`](Tidal/Areal/Trace.lean#L46), [`Areal.preserves`](Tidal/Areal/Forward.lean#L106) |
| (25) | Section derivative and crossing flux | [`Flux.dreading`](Tidal/Flux/Twist.lean#L119), [`Flux.contrast_tanh`](Tidal/Flux/Twist.lean#L143), [`Areal.crossing_flux`](Tidal/Areal/Flux.lean#L22) |
| (26) | Estimates on the entire tail | [`Flux.rough_ae`](Tidal/Flux/Tail.lean#L162), [`Flux.deep_ae`](Tidal/Flux/Twist.lean#L95), [`Section.typical`](Tidal/Section/Regular.lean#L56) |
| (27) | Transverse Lipschitz estimate and the two branches | [`Section.Late.lip`](Tidal/Section/Late.lean#L36), [`Section.Late.isometry`](Tidal/Section/Phase.lean#L28), [`Section.transverse`](Tidal/Section/Regular.lean#L37) |
| (28) | Locating the first different length within three positions | [`Scale.integer_test`](Tidal/Scale/Width.lean#L18), [`Scale.Calibrated.gap`](Tidal/Scale/Width.lean#L67), [`Scale.Calibrated.localize`](Tidal/Scale/Width.lean#L77), [`Scale.Local.timely`](Tidal/Scale/Width.lean#L111) |

## Further results and proof steps

| Topic | Selected theorems |
|---|---|
| Realization of two rates and causal isolation on the torus | [`Letter.Assembly.Aligned.copies`](Tidal/Assembly/Copies.lean#L64), [`Letter.Assembly.Aligned.pairing`](Tidal/Assembly/Pairing.lean#L35), [`Letter.Family.compact_isolation`](Tidal/Science/Torus.lean#L41) |
| Contractions in the observer frame and counting in proper time | [`Contractions.measured`](Tidal/Science/Contractions.lean#L76), [`Letter.Readings.marked`](Tidal/Scan/Printed.lean#L17), [`Letter.exists_signal_jump`](Tidal/Scan/Jump.lean#L14) |
| Spacelike crossing surfaces and polar geodesics | [`Letter.Family.surfaces`](Tidal/Science/Surfaces.lean#L23), [`Letter.Family.polar`](Tidal/Science/Poles.lean#L52), [`Letter.Family.polar_varies`](Tidal/Science/Poles.lean#L65) |
| Launch measure, fixed Killing momenta and uniqueness of the limiting state | [`Letter.Population.fibre`](Tidal/Science/Population.lean#L134), [`Letter.Population.background`](Tidal/Science/Population.lean#L142), [`Uniqueness.Terminal.torus`](Tidal/Uniqueness/Torus.lean#L68) |
| Rank recovery with and without cut labels | [`Letter.Assembly.Aligned.percentiles`](Tidal/Percentile/Assembly.lean#L25), [`Percentile.Blind.error`](Tidal/Percentile/Blind.lean#L92), [`Percentile.Blind.fine`](Tidal/Percentile/Blind.lean#L101), [`Letter.Assembly.Aligned.distribution`](Tidal/Percentile/Distribution.lean#L30) |
| Optimal alignment after deletions | [`Letter.Law.best`](Tidal/Science/Realign.lean#L36), [`Letter.Law.removal_curve`](Tidal/Science/Removals.lean#L55), [`Subsequence.cancellation`](Tidal/Subsequence/Path.lean#L125) |
| Power thresholds for accidental matches | [`Letter.PairData.threshold`](Tidal/Science/JointTest.lean#L75), [`Tube.Reliable.logarithmic`](Tidal/Tube/Critical.lean#L38), [`Tube.coefficient_decimal`](Tidal/Tube/Constant.lean#L35) |
| Heights on the two cuts and joint tails | [`Letter.PairData.excursions`](Tidal/Science/Ranks.lean#L53), [`Ranks.one_third`](Tidal/Ranks/Calibration.lean#L143), [`Ranks.two_thirds`](Tidal/Ranks/Calibration.lean#L156) |
| Stopping the two clocks | [`Letter.Actual.exact_level`](Tidal/Science/Detector.lean#L56), [`Letter.Law.crossover`](Tidal/Science/Threshold.lean#L85), [`Letter.Law.critical`](Tidal/Science/Profile.lean#L74) |
| Distance to the singular denominator and exceptional launches | [`Precision.Cost.exponent`](Tidal/Precision/Cost.lean#L63), [`Letter.Actual.guard_digit`](Tidal/Science/Guard.lean#L60), [`Letter.Assembly.Aligned.exceptions`](Tidal/Assembly/Slow.lean#L18) |
| Joint frequency of possible large errors | [`Letter.Risk.bracket`](Tidal/Science/Amplification.lean#L88), [`Letter.Risk.transfer`](Tidal/Science/Risk.lean#L48), [`Letter.Assembly.Risks.relative`](Tidal/Assembly/Risk.lean#L27) |
| Overlapping blocks and robustness of empirical information | [`Letter.Assembly.Aligned.information`](Tidal/Sampling/Assembly.lean#L98), [`Letter.Assembly.Aligned.at_stop`](Tidal/Sampling/Assembly.lean#L72), [`Sampling.necessary`](Tidal/Sampling/Tags.lean#L127) |
| Single observation and the sampling interval | [`Letter.Logbook.horizons`](Tidal/Advance/Depth.lean#L30), [`Letter.Actual.trigger`](Tidal/Window/Trigger.lean#L61), [`Letter.Five.observed`](Tidal/Dial/Five.lean#L64) |
| Launch speed, target readings and indistinguishability | [`Letter.Assembly.Aligned.readout`](Tidal/Assembly/Reading.lean#L24), [`Letter.Assembly.Aligned.exposed`](Tidal/Assembly/Exposure.lean#L18), [`Letter.Assembly.Aligned.ambiguity`](Tidal/Assembly/Ambiguity.lean#L110) |
| The two early samples and protection of both tests | [`Letter.Assembly.Aligned.one_pair`](Tidal/Assembly/Prediction.lean#L55), [`Alert.full_window`](Tidal/Alert/Window.lean#L86), [`Alert.Window.both`](Tidal/Alert/Window.lean#L49) |
| Timing of later samples | [`Letter.Assembly.Aligned.frontier`](Tidal/Assembly/Frontier.lean#L44), [`Letter.Assembly.Aligned.threshold`](Tidal/Assembly/Threshold.lean#L66), [`Budget.sparse`](Tidal/Budget/Probes.lean#L91) |
| Precision bands and archive equivalence | [`Letter.Assembly.Aligned.measured`](Tidal/Assembly/Frequencies.lean#L72), [`Letter.Assembly.Steps.frequency`](Tidal/Assembly/Frequencies.lean#L44), [`Letter.Assembly.Aligned.equivalent`](Tidal/Assembly/Equivalent.lean#L22) |
| Lower bounds on prediction, including fixed launches | [`Letter.Assembly.Aligned.memory`](Tidal/Assembly/Memory.lean#L23), [`Letter.Assembly.Aligned.targets`](Tidal/Assembly/Exposure.lean#L38), [`Letter.Assembly.Aligned.fixedLoss`](Tidal/Assembly/FixedLoss.lean#L24), [`Letter.Assembly.Aligned.tripleLoss`](Tidal/Assembly/Third.lean#L25) |
| A local stopping rule and reconstruction of the perturbation | [`Solo.hard`](Tidal/Solo/Hard.lean#L24), [`Scale.half`](Tidal/Scale/Value.lean#L84), [`Scale.ambiguous`](Tidal/Scale/Omission.lean#L45) |
| Alternating runs and exceptional records | [`Letter.Assembly.Aligned.slips`](Tidal/Assembly/Slips.lean#L27), [`Echo.outcomes`](Tidal/Echo/Outcomes.lean#L33), [`Echo.Outcomes.nearby`](Tidal/Echo/Experiments.lean#L83) |
| The return map, shadowing and the error exponent | [`Turn.one_turn`](Tidal/Return/Radial.lean#L100), [`Shadow.Train.Late.shadow`](Tidal/Phase/Train.lean#L206), [`Sharp.endpoint`](Tidal/Sharp/Endpoint.lean#L33) |
| Exponential moment bound and choice of a common section | [`Fluctuation.Sensitive.centered_bound`](Tidal/Fluctuation/Concentration.lean#L27), [`Crossover.joint`](Tidal/Crossover/Joint.lean#L68), [`Letter.exists_full_letter_for`](Tidal/Science/Main.lean#L36) |

For a fixed height threshold the empirical exceedance frequency converges. The statement for possible measurement errors allows the budgets to vary at every mark. For each relative tolerance, take the error threshold sufficiently large and then the record sufficiently long for that threshold. See the definition of [the relative estimate](Tidal/Science/Risk.lean).

## License

The [MIT license](LICENSE) covers this directory. [Upstream notices](UPSTREAM-LICENSE.txt) apply to the adapted verification tools. Dependencies retain their own licenses.
