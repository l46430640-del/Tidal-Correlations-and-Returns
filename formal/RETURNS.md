# Tidal returns and the instability of oscillatory singularities in vacuum cosmology

This index follows the 21 December 2026 revision. Page numbers refer to the long paper. The named theorem links open declarations in the Lean 4 library. Prefix the displayed theorem names with **Tidal.** when looking them up in Lean. Several statements in the paper combine results proved separately.

- [Tidal returns](#theorem-1) · [Ending oscillations](#theorem-2) · [Starting oscillations](#theorem-3)
- [Radial dynamics](#lemma-4) · [Crossing statistics](#lemma-6) · [Accidental agreement](#proposition-8)
- [Free fall](#corollary-9) · [Geodesic data at zero area](#proposition-10) · [Passage counts](#corollary-11)
- [Instantaneous clocks](#corollary-13) · [Measurement errors](#proposition-14) · [Sampling](#corollary-16)
- [Two early readings](#theorem-17) · [Lead time](#proposition-19) · [Optimal prediction](#theorem-21)
- [Horizons](#lemma-22) · [Spatial derivatives](#proposition-23) · [Backward evolution](#lemma-24)
- [All 218 numbered equations and Figure 1](#equations-and-figure) · [Guide to the Letter](README.md#from-the-letter-to-lean) · [How to verify the proofs](README.md#checking-the-proofs)

## The spacetime and the observers

The marked metric has two commuting spacelike Killing fields. Their orbit area is $R=e^{-T}$, so the singular end is at increasing $T$. The formalization uses a periodic coordinate on the cover and descends the geodesic maps to the quotient. The unit time vector of the normal frame points toward decreasing area. The twist and the magnetic tide use the same orientation.

The area coordinate existence theorem and the curvature identities are [`AreaWave.existence`](Tidal/AreaWave/Existence.lean#L81), [`Hodge.oriented`](Tidal/Hodge/Twist.lean#L45), [`Hodge.quadratic`](Tidal/Hodge/Vacuum.lean#L49). The marked fields in the [metric model](Tidal/Geometry/Model.lean) fix the period, the positive twist and the initial connections.

### Theorem 1

**Tidal returns** · p. 5

Two functions of the marked tidal matrix give global coordinates on the quotient by the Killing fields. For every nontrivial radial solution the quadratic Weyl trace never vanishes and winds twice on each spatial circle. Its modulus diverges uniformly. The differentials of its real and imaginary parts can be dependent at no more than six points per slice. These statements concern the whole family.

- **One event.** Fix the initial slice, period, twist, additive shear and initial connections. The full tidal matrix in the marked normal frame at a known label determines the area of the event and the solution. The reconstruction also works at poles and turns. [`Radial.wellposed`](Tidal/Radial/Parameters.lean#L56), [`Radial.history`](Tidal/Radial/History.lean#L36), [`Radial.one_reading`](Tidal/Radial/History.lean#L53), [`Snapshot.invertible`](Tidal/Snapshot/Smooth.lean#L52), [`Snapshot.unique`](Tidal/Snapshot/Rigidity.lean#L56)
- **Every orbit.** The estimates for the two Kasner windows, the intervening maximum and the curvature bounds use no full-measure restriction. [`Returns.Initial.behavior`](Tidal/Returns/Main.lean#L58), [`Returns.Initial.winds`](Tidal/Returns/Global.lean#L46), [`SliceRank.physical`](Tidal/SliceRank/Physical.lean#L16), [`Radial.compact`](Tidal/Radial/Compact.lean#L38)
- **Almost every orbit.** The two parameter measures apply on a fixed area slice in $(s,p,n,\log\phi)$ and separately on the section $s=0$ in $(p,n,\log\phi)$. A crossing count on a bounded shape interval has density $6\,dq/(\pi^2 q)$ per unit $\log T$. Sampling once per era gives the Gauss probability law. [`Radial.population`](Tidal/Radial/Population.lean#L55), [`Radial.zeros`](Tidal/Radial/Population.lean#L60), [`Returns.Initial.statistics`](Tidal/Returns/Statistics.lean#L41), [`Chronicles.retained`](Tidal/Chronicles/Enumeration.lean#L54), [`Transits.optional_blocks`](Tidal/Transits/Optional.lean#L50)
- **Polar observers.** The magnetic tide vanishes on the two polar normals. Length crossings at either pole give half the usual rate. Their records interleave. [`Returns.Initial.poles`](Tidal/Returns/Poles.lean#L37), [`Returns.half`](Tidal/Returns/Levels.lean#L63), [`Returns.alternate`](Tidal/Returns/Merge.lean#L50), [`Returns.polar_law`](Tidal/Returns/Axes.lean#L33)

For the existence statement with a sequence of perturbations of any admissible radial datum, see [`Radial.existence`](Tidal/Radial/Population.lean#L17).

### Theorem 2

**Ending the oscillations** · p. 8

Every nontrivial radial initial datum is a smooth limit of data for which oscillations end on sets of initial proper length fraction tending to one. The limiting Kasner parameter can approach a prescribed measurable function $q_*\ge 1$ almost everywhere. In each spacetime first follow the observer to the singular end, then take the limit of the initial data.

For arbitrary radial data, use the limiting label of the corresponding typical reference solution. For typical data the reference can be the original solution. The free fall conclusion holds for almost every launch at **each fixed pair** of Killing momenta, with transverse area $dx\,d\pi$. For typical data the construction can also retain the radial geometry on a prescribed measurable region.

- Arbitrary and fixed references · [`Preserve.ending`](Tidal/Preserve/Selection.lean#L44), [`Preserve.original`](Tidal/Preserve/Selection.lean#L51), [`Prescription.original`](Tidal/Prescription/Result.lean#L70), [`Radial.laws`](Tidal/Radial/Population.lean#L40), [`Radial.existence`](Tidal/Radial/Population.lean#L17)
- Normal and geodesic outcomes · [`Preserve.normals`](Tidal/Preserve/Observers.lean#L25), [`Preserve.flights`](Tidal/Preserve/Observers.lean#L36), [`Preserve.outcome`](Tidal/Preserve/Observers.lean#L44)
- Stability of finite observations and of the initial geometry · [`Preserve.finite`](Tidal/Preserve/Slice.lean#L53), [`Preserve.rank_stable`](Tidal/Preserve/Curvature.lean#L30), [`Preserve.sobolev`](Tidal/Preserve/Sobolev.lean#L46)
- Finite lists of observers and recurrence of finite strings of outcomes · [`Universal.Selects.roster`](Tidal/Universal/Roster.lean#L42), [`Universal.Family.both`](Tidal/Universal/Both.lean#L27)

### Theorem 3

**Starting the oscillations** · p. 9

The homogeneous branch has constant orbit shear, distinct positive Kasner exponents and the first Killing field in the negative Kasner direction. A sequence of smooth data starts oscillations on a closed arc whose length fraction tends to one while retaining the Kasner geometry on a separate arc of positive length. The more general prescription selects a measurable region of oscillations and a terminal shape on its complement.

- Kasner coordinates on the universal cover and the growing arc · [`KasnerChart.complete`](Tidal/KasnerChart/Global.lean#L30), [`FreeFall.start`](Tidal/FreeFall/Start.lean#L32), [`SliceRank.patch`](Tidal/SliceRank/Arc.lean#L32)
- Spatial prescriptions for normals and geodesics · [`FreeFall.prescribe`](Tidal/FreeFall/Assign.lean#L27), [`Preserve.starting`](Tidal/Preserve/Selection.lean#L58)

**One sequence for all profiles (pp. 9–10 and Section 9).** Choose the approximating sequence before the targets. A subsequence can then realize the requests on closed pieces of continuity or for named observers. A second selection gives every finite list of outcomes, to arbitrary accuracy, on a dense $G_\delta$ of normal labels while retaining the almost everywhere prescriptions. Zero encodes continuing oscillations.

- Observer sets and selections · [`Universal.audience`](Tidal/Universal/Audience.lean#L61), [`Universal.Selects.roster`](Tidal/Universal/Roster.lean#L42), [`Universal.Selects.pieces`](Tidal/Universal/Roster.lean#L71), [`Universal.Family.both`](Tidal/Universal/Both.lean#L27), [`Universal.Family.residual_set`](Tidal/Universal/Residual.lean#L46)
- The absolute clock error includes every boost and the total lifetime. Comparison of tidal matrices at equal elapsed proper time uses compact launch sets and finite regular intervals. [`ClockLimit.all_launches`](Tidal/ClockLimit/Infinity.lean#L57), [`ClockLimit.observation`](Tidal/ClockLimit/Observer.lean#L48), [`ClockLimit.records`](Tidal/ClockLimit/Signal.lean#L18)

## Returns and their statistics

### Lemma 4

**Repeated zeros and the optimal kinetic fraction** · p. 18

The radial solution exists for every area time and has one turn between consecutive simple zeros. The sharp coefficient in **both** inequalities of (3.7) is the minimum, over $u>0$, of the average of $\cos^2 v$ on $[0,u]$. Larger constants fail even on arbitrarily short intervals at fixed initial area, frequency and marking.

[`Returns.entire_axis`](Tidal/Returns/AxisLaw.lean#L56), [`Turn.Orbit.returns`](Tidal/Return/Amplitude.lean#L48), [`Turn.Orbit.Crossing.turn`](Tidal/Return/Zeros.lean#L125), [`Returns.two_sided`](Tidal/Returns/Uniform.lean#L107), [`Returns.optimal_fraction`](Tidal/Returns/LocalGain.lean#L40)

### Proposition 5

**One complete turn** · p. 21

Two transported scalars control the energy loss, the outgoing speed and the error of a phase iteration. Either the crossing phase tends to $(\sqrt 5-1)/2$ or its upper limit is at least $1/\sqrt 2$.

[`Turn.one_turn`](Tidal/Return/Radial.lean#L100), [`Turn.Orbit.Crossing.bound`](Tidal/Return/Zeros.lean#L137), [`Surge.alternative`](Tidal/Surge/Gap.lean#L72)

### Lemma 6

**Flux through the zero section** · p. 33

The flux formula counts all preimages of a crossing. Integrating the number of crossings over dyadic intervals yields eventual bounds on density, twist and speed on a full-measure set.

[`BandFlux.countflux`](Tidal/BandFlux/Count.lean#L47), [`Flux.rough_ae`](Tidal/Flux/Tail.lean#L162)

### Proposition 7

**Transverse regularity** · p. 36

At fixed momentum and twist energy, the correction from the initial crossing phase to the exact phase has exponentially small Lipschitz constant along the selected log density fiber. On each side of $2n=H$ the logarithmic map approaches an isometry. This gives absolute continuity even with the spatial geometry fixed.

[`Section.transverse`](Tidal/Section/Regular.lean#L37), [`Section.Late.isometry`](Tidal/Section/Phase.lean#L28), [`Section.Late.fiber`](Tidal/Section/Borel.lean#L95)

### Proposition 8

**Accidental agreement** · p. 47

For almost every pair of phases, matches are finite for summable tolerances. With tolerance $1/a$ the count through era $N$ is asymptotic to $0.04922798\ldots\log N$. A common full-measure set works for any preassigned countable family of tolerance sequences and all choices of starting eras. The common-threshold law survives deletion of a vanishing fraction of entries on either side.

[`Tube.laws`](Tidal/Tube/Agreement.lean#L39), [`Tube.accidental`](Tidal/Tube/Agreement.lean#L49)

## Free fall and time measurements

### Corollary 9

**Passages seen by freely falling observers** · p. 49

On a closed arc away from the poles, launch sufficiently late on a solution satisfying the tail bounds. Every timelike launch then has a limiting label. A complete late sweep has a single moving length maximum, just before the passage. Its scalar reading gives the same two decisions as the power ratio on the limiting normal. The counting law uses the observer's own proper time.

[`Tetrad.fall`](Tidal/Tetrad/Fall.lean#L27), [`Tetrad.directions`](Tidal/Tetrad/Uniform.lean#L69), [`MotionPeak.Walk.single`](Tidal/MotionPeak/Summit.lean#L79), [`Records.flight`](Tidal/Records/Laws.lean#L54)

### Proposition 10

**Geodesic data at zero area** · p. 51

Three parts of this result have different hypotheses.

- **Every nontrivial radial solution.** The terminal mechanical momentum $r$ exists. At fixed Killing momenta its pushforward of launch area on one period is $P_0\,dr$. Hence $r$ is nonzero for almost every launch. The velocity then approaches a transverse light direction. At zero Killing momenta the exceptional launches ending at rest form an embedded torus in the full phase space. [`Impulses.cylinder_law`](Tidal/Impulses/Cylinder.lean#L33), [`Impulses.full`](Tidal/Impulses/Cylinder.lean#L42), [`Transport.Radial.axial`](Tidal/Transport/Axial.lean#L63), [`AtRest.torus`](Tidal/AtRest/Data.lean#L28), [`AtRest.characterize`](Tidal/AtRest/Data.lean#L45)
- **Changing the background and the launch.** The first harmonic of the connection tail satisfies $\phi E+P^2\le 4n^2H^2$. After subtracting the limiting connection at the current position, the momentum error is at most $RH\sqrt{1+4\mu_1^2}/K$. A second estimate uses only present fields and motion. Joint continuity of $r$ holds even at infinite transverse light travel. [`Scattering.coupled`](Tidal/Scattering/Impulse.lean#L43), [`Transport.Radial.estimate`](Tidal/Transport/Momentum.lean#L60), [`ImpulseLimit.current`](Tidal/ImpulseLimit/Observer.lean#L44), [`ImpulseLimit.approximation`](Tidal/ImpulseLimit/Joint.lean#L48), [`ImpulseLimit.stability`](Tidal/ImpulseLimit/Readout.lean#L42), [`ImpulseLimit.physical`](Tidal/ImpulseLimit/Readout.lean#L47)
- **Finite transverse light travel.** A limiting transverse position for one launch with $r\ne0$ characterizes this case. The limiting flow and its inverse preserve volume and are limits on compact sets. The map is smooth and symplectic where $r\ne0$. Light rays use the punctured cotangent bundle. [`Periods.position_iff`](Tidal/Periods/Winding.lean#L67), [`Periods.finiteTravel_iff`](Tidal/Periods/Criterion.lean#L27), [`Periods.geodesic_data`](Tidal/Periods/GeodesicData.lean#L21), [`Transport.Radial.diffeo`](Tidal/Transport/Smooth.lean#L83), [`Transport.Radial.jets`](Tidal/Transport/Jets.lean#L68), [`CausalMap.torus`](Tidal/CausalMap/Torus.lean#L45), [`CausalMap.terminal_null`](Tidal/CausalMap/Exact.lean#L38), [`CausalMap.Family.limits`](Tidal/CausalMap/Compact.lean#L42)

The uniform convergence criterion on momentum strips and the approach to equal electric and magnetic powers use [`Transport.Radial.sharp_strip`](Tidal/Transport/Sharp.lean#L64), [`Belt.growing`](Tidal/Belt/Width.lean#L33), [`Belt.simultaneous`](Tidal/Belt/Tracks.lean#L49).

### Corollary 11

**The clock from passage counts** · p. 59

The numbers of passages between successive retained events determine the continued fraction denominators. Their logarithms locate the observer in remaining proper time. The reverse estimate locates the era at a curvature threshold or a prescribed remaining time. The reference era can vary with the threshold.

[`Tally.common`](Tidal/Tally/Common.lean#L54), [`Tally.reverse`](Tidal/Tally/Hand.lean#L57), [`Tally.curvature`](Tidal/Tally/Instruments.lean#L29), [`Tally.time`](Tidal/Tally/Instruments.lean#L36)

### Corollary 12

**Counting every transition** · p. 62

Even part of one era can dominate the whole earlier count. Removing the longest visible era gives the limit $6/\pi^2$ after division by $A\log A$ on each of the three clocks in (6.26). The deletion criterion also covers removing a different era.

[`Tally.common`](Tidal/Tally/Common.lean#L54), [`Trim.Census.law`](Tidal/Trim/Record.lean#L44), [`Trim.Result.deletion`](Tidal/Trim/Record.lean#L54)

### Corollary 13

**An instantaneous clock** · p. 63

At either crossing a single tidal matrix estimates the remaining lifetime and the time to the next crossing of the same kind. The relative errors tend to zero. Spectral projectors account for the observer's velocity. The fast branch has an algebraic clock and the other branch uses a quadrature.

[`Tetrad.timer`](Tidal/Tetrad/Clock.lean#L50), [`Tetrad.normal`](Tidal/Tetrad/Stationary.lean#L62), [`Tetrad.full`](Tidal/Tetrad/Population.lean#L55), [`Principal.weights`](Tidal/Principal/Norm.lean#L24), [`Rest.quadrature`](Tidal/Rest/Integral.lean#L21)

### Proposition 14

**Precision in free fall** · p. 66

The relative distance to a vanishing quadratic trace controls the error in the speciality index throughout the closed sampling interval. The precision clock has rate $h$ on the fast branch. There are exceptional directions with rate zero. A single noisy matrix also yields a forecast of future entries.

[`Tetrad.pole`](Tidal/Tetrad/Pole.lean#L53), [`Tetrad.stability`](Tidal/Tetrad/Protection.lean#L67), [`Tetrad.snapshot`](Tidal/Tetrad/Snapshot.lean#L46), [`Tetrad.exceptional`](Tidal/Tetrad/Still.lean#L54), [`Tetrad.guard_digit`](Tidal/Tetrad/Logarithm.lean#L44)

### Proposition 15

**Critical amplification of tidal errors** · p. 69

Two limits occur here. At large speciality index the estimate is uniform in the fraction of the critical error radius used. At fixed matrix one lets that fraction tend to one. The general classification gives cubic or quadratic growth of the worst error. The late physical sampling interval is in the cubic case.

[`Tetrad.pole`](Tidal/Tetrad/Pole.lean#L53), [`Tangent.classification`](Tidal/Tangent/Dichotomy.lean#L20), [`Letter.Risk.bracket`](Tidal/Science/Amplification.lean#L88), [`Letter.Assembly.Risks.relative`](Tidal/Assembly/Risk.lean#L27)

### Corollary 16

**The sampling interval** · p. 72

A wait of $(q-1)\mathcal T_{\rm p}/4$ after the announcement places the sample between 10% and 80% of the way to the bit, even with a 25% timing error. Three squared root moduli and two squared matrix norms suffice for timing and prediction from one noisy sample in the interval.

[`Tetrad.noisy_trigger`](Tidal/Tetrad/Appointment.lean#L110), [`Tetrad.widths`](Tidal/Tetrad/Widths.lean#L42), [`Tetrad.noisy_shape`](Tidal/Tetrad/Shape.lean#L80), [`Tetrad.instrument_five`](Tidal/Tetrad/Instrument.lean#L79), [`Tetrad.tolerance_band`](Tidal/Tetrad/Fraction.lean#L52)

## Predicting the first disagreements

The common prefix lengths are $g$ for the bits and $n$ for the era lengths. The first differences have paper indices $g+1$ and $n+1$. Round $a$ observes bit $a+1$ after $a$ completed lengths. For a known change $\epsilon$ put $m=\log(1/\epsilon)$ and $h=\pi^2/(6\log 2)$. The [Letter guide](README.md#from-the-letter-to-lean) uses the same conventions.

### Theorem 17

**Two readings** · p. 77

At round $\lceil J\log m\rceil$ with $J$ sufficiently large, take one measurement at each site, each at any time in its own sampling interval. Iterating the two reported phases and testing the bit and digit separately gives the two integer dates exactly. The guarantee includes the matrix error (6.43) and rounding within $\epsilon$.

[`Letter.Assembly.Aligned.one_pair`](Tidal/Assembly/Prediction.lean#L55), [`Letter.Family.precision`](Tidal/Sensor/Forecast.lean#L44), [`Letter.Family.tolerance`](Tidal/Sensor/Decision.lean#L38)

### Proposition 18

**Cost of the launch boost** · p. 79

Fix a central bit event on either arc and a different value of the index. With initial Lorentz factor at most $L$, the infimum matrix error needed to produce that value is of order $L^{-2}$. The upper estimate allows a symmetric trace-free report preserving the quadratic trace.

[`Letter.Sensor.exposed`](Tidal/Sensor/Target.lean#L72), [`Letter.Assembly.Aligned.exposed`](Tidal/Assembly/Exposure.lean#L18)

### Proposition 19

**Lead time** · p. 80

The observed denominator clock $2\log Q_a$ gives a range of rounds in which the two dates become certifiable. For logarithmic precision $b$ with $b/\log m\to\infty$ and $b\le m$, the warning for either date is asymptotic to $b/h$ eras.

[`Letter.Assembly.budgets`](Tidal/Assembly/Adaptive.lean#L61), [`Alert.Band.search`](Tidal/Alert/Search.lean#L48), [`Alert.Lead.rate`](Tidal/Alert/Tradeoff.lean#L15)

### Theorem 20

**The precision exponent** · p. 81

For each fixed $p>2$, error $m^{-p}$ permits a bounded number of sample pairs separated by order $\log m$ rounds, with at least one such gap left before either split. At error $C/(m\log m)^2$ even bounded error in a date cannot be guaranteed in advance under the stated positive-measure and density restrictions.

[`Letter.Assembly.Aligned.frontier`](Tidal/Assembly/Frontier.lean#L44), [`Letter.Assembly.Aligned.threshold`](Tidal/Assembly/Threshold.lean#L66), [`Letter.Assembly.Aligned.strict`](Tidal/Assembly/Cost.lean#L112)

For the indistinguishable histories, the two experiments have the same change in expansion. The obstruction survives both rounding conventions at every coarser resolution. [`Letter.Assembly.Aligned.ambiguity`](Tidal/Assembly/Ambiguity.lean#L110), [`Rival.Pair.collision`](Tidal/Rival/Collision.lean#L38), [`Letter.Assembly.Aligned.minimax`](Tidal/Assembly/Minimax.lean#L64), [`Rival.Collision.total`](Tidal/Assembly/Digital.lean#L89), [`Letter.Scan.Transcript.digits`](Tidal/Assembly/Digital.lean#L79)

### Theorem 21

**The exact price of predicting both dates** · p. 82

At logarithmic precision $b=2\log m+c\log\log m+b_0$ the coefficient $c$ controls the forecast. Fix an integer lead $w\ge0$. The first answer must give $(g,n)$ by round $\min(g,n)-w$. Failures are measured by upper outer density as the change decreases to zero at almost every base.

Select eras of length at least $H$. Starting at the bit ending each selected era, score one for $11(01)^{j-1}$ and one more if the next bit is zero. First increase the record length, then let $H$ tend to infinity. Write $\alpha_j$ for the limiting mean. For $0<\alpha<1/2$ the two endpoint conventions are

$$
j_\alpha=\min\{j\ge1:\alpha_j\le\alpha\},\qquad c>2(w+j_\alpha).
$$

Equality in the measured tolerance is allowed. The price must exceed the stated boundary. At fixed $j\ge1$ the least failure density is $\alpha_j$ for $2(w+j)<c\le2(w+j+1)$, including the right endpoint.

- **Reading the thresholds at one site.** [`Letter.Assembly.Aligned.observedPrice`](Tidal/Assembly/Attainment.lean#L17), [`Letter.Assembly.Aligned.measuredMinimum`](Tidal/Assembly/Attainment.lean#L59)
- **The [deterministic rule](Tidal/Balance/Alarm.lean).** A round number and two current readings suffice with $m=a+4$. When three continuations share a history, the rule uses the second reading to allocate the two adjacent predictions. [`Balance.equalize`](Tidal/Balance/Equalizer.lean#L77), [`Balance.correct`](Tidal/Balance/Equalizer.lean#L98), [`Letter.Assembly.Lag.optimal`](Tidal/Assembly/Optimal.lean#L35), [`Letter.Assembly.Aligned.punctual`](Tidal/Assembly/Independent.lean#L31)
- **Necessity.** Even a full digital archive, the amplitude and a prescribed pair of launches obey the same lower bound. [`Letter.Assembly.Aligned.tripleLoss`](Tidal/Assembly/Third.lean#L25), [`Letter.Assembly.Aligned.sharpLoss`](Tidal/Assembly/ForecastLaw.lean#L101), [`Letter.Assembly.Aligned.equivalent`](Tidal/Assembly/Equivalent.lean#L22)
- **Attainment.** Counting changes that defeat every launch gives the same optimal upper density as counting those that defeat at least one. [`Letter.Assembly.Aligned.forecastLaw`](Tidal/Assembly/ForecastLaw.lean#L22), [`Letter.Assembly.ForecastLaw.least`](Tidal/Assembly/Attainment.lean#L42), [`Letter.Assembly.ForecastLaw.critical`](Tidal/Assembly/ForecastLaw.lean#L51), [`Letter.Assembly.Aligned.attainedDensity`](Tidal/Assembly/Attainment.lean#L122)
- **Consequences.** The one percent threshold is $c>2w+10$. The remainder in (6.49) lies in $[-1.21,1.41]$. For $w\ge1$, reducing the requested lead by one era more than halves the minimum on these bands. [`Letter.Assembly.ForecastLaw.percent`](Tidal/Assembly/PriceScale.lean#L62), [`Letter.Assembly.ForecastLaw.remainder`](Tidal/Assembly/PriceScale.lean#L56), [`Letter.Assembly.ForecastLaw.gain`](Tidal/Assembly/ForecastLaw.lean#L79)
- **Other information and schedules.** The proofs also treat the order of the splits, unbounded warning and lists of guesses with bounded precision surplus. [`Letter.Assembly.Aligned.identify`](Tidal/Assembly/Targets.lean#L51), [`Letter.Assembly.Aligned.automatic`](Tidal/Assembly/Automatic.lean#L37), [`Letter.Assembly.Aligned.memory`](Tidal/Assembly/Memory.lean#L23)

For the comparison of entire records, see the order-preserving alignment, rank statistics and exceptional changes that preserve every bit. The Letter has a [separate list of related results](README.md#further-results-and-proof-steps).

[`Letter.Law.best`](Tidal/Science/Realign.lean#L36), [`Letter.Assembly.Aligned.percentiles`](Tidal/Percentile/Assembly.lean#L25), [`Echo.outcomes`](Tidal/Echo/Outcomes.lean#L33), [`Letter.Assembly.Aligned.slips`](Tidal/Assembly/Slips.lean#L27)

## Local constructions and global initial data

### Lemma 22

**A comparison of transverse horizons** · p. 116

At positive wave number, the density is strictly lower after launch and the remaining transverse light travel is strictly larger than in the homogeneous comparison solution. The excess obeys a power bound outside a set of small volume in the initial data.

[`HorizonGap.Twin.longer`](Tidal/HorizonGap/Strict.lean#L62), [`HorizonGap.comparison`](Tidal/HorizonGap/Estimate.lean#L64), [`Ribbon.horizon`](Tidal/Ribbon/Result.lean#L71)

### Proposition 23

**Prescribing spatial derivatives on a late slice** · p. 119

For even $m\ge2$, prescribe the spatial derivatives through order $m-1$ of five fields and the value of $d$ at one point. The slopes in (8.2) must satisfy the stated nonvanishing and size conditions. The constant of the shear can be chosen freely.

The same local solution achieves the terminal accuracy of (8.3) and bounds the derivatives of all six fields on one interval. The bound for order $k$ is $k!\,C^{k+1}$ on an interval of radius $1/C$, with $C$ independent of $k$.

[`Realize.analytic_prescription`](Tidal/Realize/Radius.lean#L64), [`Realize.Solved.analytic_result`](Tidal/Realize/Radius.lean#L46), [`Realize.smooth_prescription`](Tidal/Realize/Smooth.lean#L60), [`Realize.prescription`](Tidal/Realize/Theorem.lean#L60), [`Takeoff.Ready.apply`](Tidal/Takeoff/Ready.lean#L56)

### Lemma 24

**Analytic evolution from a terminal value** · p. 119

The endpoint may be finite or infinite. Under the small integral bound in the lemma, the solution and its full spatial and parameter differential are controlled on the half polydisk. At an infinite endpoint the solution converges uniformly to zero. The entrywise bound in the paper is the form used for the reflection equations.

[`Disk.backward`](Tidal/Disk/Terminal.lean#L65), [`Disk.backward_entries`](Tidal/Disk/Entries.lean#L39), [`Disk.Evolution.derivative`](Tidal/Disk/Transport.lean#L57), [`Disk.Evolution.real_solution`](Tidal/Disk/RealData.lean#L71)

**How Section 9 completes Theorem 2.** Select late radial returns for the desired final shape, match the local fields, join the data periodically with the constraint satisfied and propagate them back to the common regular slice. The final selection uses summable bounds on both the missed normal labels and the missed launches.

- Return selection and matching · [`Landing.sample`](Tidal/Landing/Entrance.lean#L37), [`Takeoff.Arc.jets`](Tidal/Takeoff/Arc.lean#L49), [`Takeoff.Arc.slopes`](Tidal/Takeoff/Arc.lean#L71), [`Collar.compensate`](Tidal/Collar/Compensation.lean#L63)
- Periodic solution and backward estimates · [`Mosaic.exists_solution`](Tidal/Mosaic/Assembly.lean#L26), [`Tiling.Replacement.protect`](Tidal/Tiling/Replacement.lean#L40), [`Exposure.linear`](Tidal/Exposure/Pointwise.lean#L15), [`Moor.return_strip`](Tidal/Moor/Sequence.lean#L50), [`Recover.recovery`](Tidal/Recover/Family.lean#L41)
- From local control to measurable targets · [`Prescription.lusin`](Tidal/Prescription/Lusin.lean#L25), [`Prescription.rare`](Tidal/Prescription/Almost.lean#L35), [`Prescription.realized`](Tidal/Prescription/Consequence.lean#L53), [`Prescription.passengers`](Tidal/Prescription/Consequence.lean#L68), [`Preserve.select`](Tidal/Preserve/Selection.lean#L35)

## Equations and figure

The tables use the printed page on which each number appears. A link may supply a component of a calculation, an equivalent formulation or a stronger estimate. The [statement checks](Audit.lean) make the assumptions and order of quantifiers explicit for the main results. The kernel verifies Lean declarations. The explanations here describe their relation to the physical measurements.

[1](#section-1) · [2](#section-2) · [3](#section-3) · [4](#section-4) · [5](#section-5) · [6](#section-6) · [7](#section-7) · [8](#section-8) · [9](#section-9) · [10](#section-10)

### Section 1

**What an observer can count**

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (1.1) | 3 | Speciality index from the quadratic and cubic traces of the measured Weyl matrix | [`Gauge.special_eq`](Tidal/Gauge/Invariants.lean#L30), [`Gauge.eigen_map`](Tidal/Gauge/Invariants.lean#L34), [`Hodge.quadratic`](Tidal/Hodge/Vacuum.lean#L49) |
| (1.2) | 3 | Negative and positive cuts as functions of the incoming Kasner parameter | [`Spectral.calibration`](Tidal/Spectrum/Ratio.lean#L37), [`Taub.Transition.values`](Tidal/Taub/Events.lean#L63) |
| Fig. 1 | 4 | Weyl eigenvalue ratios on two semicircles and the tests for equal moduli | [`Taub.Transition.semicircle`](Tidal/Taub/Semicircle.lean#L55), [`Taub.Transition.decreasing`](Tidal/Taub/Semicircle.lean#L49), [`Taub.Transition.tests`](Tidal/Taub/Events.lean#L15) |
| (1.3) | 4 | Speciality index as a rational function of an eigenvalue ratio | [`Spectral.Sorted.ratios`](Tidal/Spectrum/Triangle.lean#L100) |
| (1.4) | 4 | Factorization of the imaginary part and the zero set of the denominator | [`Pencil.denom`](Tidal/Pencil/Triangle.lean#L34), [`Pencil.factor`](Tidal/Pencil/Triangle.lean#L65), [`Pencil.real`](Tidal/Pencil/Triangle.lean#L97) |
| (1.5) | 4 | Kasner value of the index and normalized quadratic curvature | [`Taub.kasner`](Tidal/Taub/Kasner.lean#L26), [`Taub.range`](Tidal/Taub/Classification.lean#L36), [`Images.reciprocal`](Tidal/Images/Infinity.lean#L21), [`Taub.classify`](Tidal/Taub/Classification.lean#L12), [`Taub.physical`](Tidal/Taub/Electric.lean#L39) |
| (1.6) | 5 | Calibrating the magnetic to electric power ratio at a length maximum | [`Passage.magnetic_formula`](Tidal/Passage/Strong.lean#L14), [`Passage.Peak.normal`](Tidal/Passage/Reading.lean#L36), [`Replica.Copy.peak_ratio`](Tidal/Replica/Peak.lean#L36) |
| (1.7) | 5 | Uniform divergence in area and in remaining normal proper time | [`Invariant.compact`](Tidal/Invariant/Compact.lean#L60), [`Invariant.all_normals`](Tidal/Invariant/Uniform.lean#L48), [`Invariant.Timed.diverges`](Tidal/Invariant/Divergence.lean#L38), [`Radial.compact`](Tidal/Radial/Compact.lean#L38) |
| (1.8) | 6 | Passage counts for a bounded interval of shapes on the two clocks | [`Chronicles.normal`](Tidal/Chronicles/Frequency.lean#L46), [`Chronicles.flight`](Tidal/Chronicles/Frequency.lean#L68), [`Paths.Route.Runs.single`](Tidal/Paths/OneBin.lean#L42), [`Paths.achieves`](Tidal/Paths/Range.lean#L34) |
| (1.9) | 6 | Joint law of the two Kasner readings and the integrated spatial curvature | [`Replica.Path.predicted`](Tidal/Replica/Triple.lean#L36), [`Chronicles.histogram`](Tidal/Chronicles/Histogram.lean#L39), [`Images.Tracks.law`](Tidal/Images/Law.lean#L60) |
| (1.10) | 6 | Gauss law for blocks sampled once per era | [`Transits.optional_blocks`](Tidal/Transits/Optional.lean#L50), [`Transits.entire`](Tidal/Transits/Uniformity.lean#L27), [`Chronicles.retained`](Tidal/Chronicles/Enumeration.lean#L54) |
| (1.11) | 8 | Uniform tidal limits on each region of termination | [`Island.Ends.kasner`](Tidal/Island/Normal.lean#L89), [`Island.destination`](Tidal/Island/Causal.lean#L22) |
| (1.12) | 8 | Almost everywhere convergence to a prescribed measurable Kasner parameter | [`Prescription.limits`](Tidal/Prescription/Geometry.lean#L71), [`Prescription.Tracks.limit`](Tidal/Prescription/Result.lean#L30), [`Preserve.outcome`](Tidal/Preserve/Observers.lean#L44) |
| (1.13) | 9 | Exceptional lengths and areas for observers chosen before the profiles | [`Universal.audience`](Tidal/Universal/Audience.lean#L61), [`Universal.Selects.pieces`](Tidal/Universal/Roster.lean#L71), [`Universal.Selects.roster`](Tidal/Universal/Roster.lean#L42), [`Universal.Family.both`](Tidal/Universal/Both.lean#L27), [`Universal.Family.residual_set`](Tidal/Universal/Residual.lean#L46) |
| (1.14) | 10 | Uniform absolute errors in elapsed time, remaining time and lifetime at all launch speeds | [`ClockLimit.radial`](Tidal/ClockLimit/Radial.lean#L40), [`ClockLimit.homogeneous`](Tidal/ClockLimit/Homogeneous.lean#L26), [`ClockLimit.records`](Tidal/ClockLimit/Signal.lean#L18), [`ClockLimit.comoving`](Tidal/ClockLimit/Observer.lean#L16), [`ClockLimit.vanishing`](Tidal/ClockLimit/Infinity.lean#L20), [`ClockLimit.observation`](Tidal/ClockLimit/Observer.lean#L48) |

### Section 2

**Area normals and the vacuum equations**

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (2.1) | 11 | The marked metric and its orthonormal coframe | [`Geometry.Model.spatial`](Tidal/Geometry/Coframe.lean#L42), [`Geometry.Model.orthonormal`](Tidal/Geometry/Coframe.lean#L36), [`Geometry.Model.area`](Tidal/Geometry/Model.lean#L45), [`Hodge.killing`](Tidal/Hodge/Killing.lean#L42), [`Hodge.normal_area`](Tidal/Hodge/Twist.lean#L18) |
| (2.2) | 11 | Area density, twist variable and transverse light speed | [`Marked.identities`](Tidal/Marked/Metric.lean#L79), [`Geometry.Model.light`](Tidal/Geometry/Model.lean#L58) |
| (2.3) | 11 | Divergence equation for the first polarization and evolution of the shear | [`Conservation.polarizations`](Tidal/Conservation/Equations.lean#L22), [`Conservation.shear_rate`](Tidal/Conservation/Equations.lean#L12) |
| (2.4) | 11 | Evolution of the shear gradient and its conjugate momentum | [`Conservation.closed`](Tidal/Conservation/Current.lean#L54), [`Conservation.mixed_q`](Tidal/Conservation/Exchange.lean#L14), [`Conservation.polarizations`](Tidal/Conservation/Equations.lean#L22) |
| (2.5) | 11 | Logarithmic evolution of density and twist | [`Geometry.Model.logarithms`](Tidal/Geometry/Evolution.lean#L43) |
| (2.6) | 11 | Momentum constraint on an area slice | [`Quadrature.Solution.momentum`](Tidal/Quadrature/Read.lean#L36), [`Conservation.orthogonal`](Tidal/Conservation/Exchange.lean#L40) |
| (2.7) | 11 | Evolution from arbitrary initial connections and the orientation of twist | [`Marked.data`](Tidal/Marked/Connection.lean#L36), [`Marked.derivative`](Tidal/Marked/Connection.lean#L40), [`Hodge.oriented`](Tidal/Hodge/Twist.lean#L45), [`Hodge.rate`](Tidal/Hodge/Twist.lean#L59) |
| (2.8) | 11 | Conservation of the constraint residual before imposing the constraint | [`Quadrature.World.factorized`](Tidal/Quadrature/Constraint.lean#L17), [`Quadrature.World.conserved`](Tidal/Quadrature/Constraint.lean#L39), [`Quadrature.World.propagation`](Tidal/Quadrature/Constraint.lean#L54) |
| (2.9) | 11 | Dual potential on the cover and the condition for periodicity | [`Conservation.dual`](Tidal/Conservation/Dual.lean#L15), [`Conservation.swap`](Tidal/Conservation/Dual.lean#L35), [`Conservation.single_valued`](Tidal/Conservation/Dual.lean#L31) |
| (2.10) | 12 | Wave map into the hyperbolic plane and the spatial constraint | [`Conservation.wave_f`](Tidal/Conservation/Wave.lean#L41), [`Conservation.wave_χ`](Tidal/Conservation/Exchange.lean#L34), [`Conservation.orthogonal`](Tidal/Conservation/Exchange.lean#L40) |
| (2.11) | 12 | First order system for velocities and gradients | [`Geometry.Model.Tw`](Tidal/Geometry/Evolution.lean#L13), [`Geometry.Model.Tu`](Tidal/Geometry/Evolution.lean#L23), [`Geometry.Model.Ty`](Tidal/Geometry/Evolution.lean#L33), [`Geometry.Model.Tz`](Tidal/Geometry/Evolution.lean#L38) |
| (2.12) | 14 | Volume time and the expansion of the area normals | [`Geometry.Model.expansion_clock`](Tidal/Geometry/Energy.lean#L22), [`Geometry.Model.L`](Tidal/Geometry/Model.lean#L78), [`Geometry.Model.positive_expansion`](Tidal/Geometry/Expansion.lean#L76) |
| (2.13) | 14 | Normalized expansion matrix and intrinsic scalar curvature | [`Geometry.Model.shape_eq`](Tidal/Geometry/Expansion.lean#L53), [`Geometry.Model.pi_eq`](Tidal/Geometry/Expansion.lean#L78), [`Geometry.Model.hamiltonian`](Tidal/Geometry/Intrinsic.lean#L60) |
| (2.14) | 14 | Spatial frame brackets and connection | [`Geometry.Model.bracket_eq`](Tidal/Geometry/Curvature.lean#L62), [`Geometry.Model.connection_eq`](Tidal/Geometry/Curvature.lean#L69) |
| (2.15) | 15 | Electric and magnetic tides from the intrinsic metric and second fundamental form | [`Geometry.Model.gauss`](Tidal/Geometry/Gauss.lean#L17), [`Geometry.Model.codazzi`](Tidal/Geometry/Gauss.lean#L28), [`Geometry.Model.tidal_eq`](Tidal/Geometry/Observation.lean#L30) |

### Section 3

**A radial motion and its return map**

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (3.1) | 17 | A rotating meridian of the hyperbolic plane | [`Dual.hyperboloid`](Tidal/Dual/Polar.lean#L26), [`Dual.pullback`](Tidal/Dual/Tangent.lean#L35), [`Dual.once`](Tidal/Dual/Circle.lean#L41) |
| (3.2) | 17 | Radial time, momentum, wave energy and the constraint | [`Turn.State.start`](Tidal/Return/Initial.lean#L146), [`Turn.Orbit.dT`](Tidal/Return/Flow.lean#L64), [`Turn.Orbit.constraint`](Tidal/Return/Flow.lean#L82) |
| (3.3) | 17 | Radial reduction of the wave map | [`Dual.wave_iff`](Tidal/Dual/Wave.lean#L27), [`Dual.wave`](Tidal/Dual/Wave.lean#L44), [`Turn.State.radial`](Tidal/Return/Initial.lean#L44), [`Returns.Initial.deriv`](Tidal/Returns/AxisTime.lean#L40), [`Returns.Evolves.smooth`](Tidal/Returns/AxisLaw.lean#L20) |
| (3.4) | 17 | Evolution of density, twist and both energies | [`Turn.State.radial`](Tidal/Return/Initial.lean#L44), [`Turn.Orbit.dh`](Tidal/Return/Flow.lean#L74), [`Turn.Orbit.de`](Tidal/Return/Flow.lean#L69) |
| (3.5) | 17 | Unit circle identity for the angular variables | [`Frame.angle_unit`](Tidal/Frame/Angle.lean#L37), [`Meridian.dh`](Tidal/Meridian/Angle.lean#L26), [`Meridian.dz`](Tidal/Meridian/Angle.lean#L31) |
| (3.6) | 17 | Reconstructing the physical shear and the two polarizations | [`Dual.reconstruct`](Tidal/Dual/Exchange.lean#L42), [`Meridian.driven`](Tidal/Meridian/Sheet.lean#L45), [`Replica.Copy.rates`](Tidal/Replica/Rates.lean#L41), [`Returns.Initial.reconstruct`](Tidal/Returns/AxisTime.lean#L27), [`Returns.one_pole`](Tidal/Returns/OnePole.lean#L32) |
| (3.7) | 18 | Sharp common constant for the kinetic fraction and amplitude growth | [`Returns.optimal_fraction`](Tidal/Returns/LocalGain.lean#L40), [`Returns.Initial.measured`](Tidal/Returns/Coefficient.lean#L27), [`Kinetic.Critical.growth`](Tidal/Kinetic/Estimate.lean#L100), [`Kinetic.sharp`](Tidal/Kinetic/Minimum.lean#L79) |
| (3.8) | 19 | Two-sided bounds on logarithmic amplitude and total energy | [`Mild.polynomial`](Tidal/Mild/Subexponential.lean#L23), [`Returns.two_sided`](Tidal/Returns/Uniform.lean#L107) |
| (3.9) | 19 | Monotonicity of the squared amplitude and the two signed transport identities | [`Turn.Orbit.damp`](Tidal/Return/Flow.lean#L76), [`Turn.Orbit.drift`](Tidal/Return/Zeros.lean#L8), [`Turn.Orbit.zero_later`](Tidal/Return/Zeros.lean#L54) |
| (3.10) | 19 | Decreasing quantity that gives a uniform upper bound on compact parameter sets | [`Turn.Orbit.dV`](Tidal/Return/Virial.lean#L78), [`Turn.Orbit.virial`](Tidal/Return/Virial.lean#L106), [`Returns.compact_decay`](Tidal/Returns/Decay.lean#L77) |
| (3.11) | 21 | Crossing speed and phase at a simple zero | [`Turn.Orbit.simple`](Tidal/Return/Flow.lean#L150), [`Turn.phase_eq`](Tidal/Return/Endpoint.lean#L16), [`Turn.Orbit.amp_eq`](Tidal/Return/Flow.lean#L144) |
| (3.12) | 21 | Error in the energy balance across one sweep | [`Turn.impulse`](Tidal/Return/Impulse.lean#L137), [`Turn.arc_estimate`](Tidal/Return/ArcEstimate.lean#L17) |
| (3.13) | 21 | Recovering the outgoing speed without a separation hypothesis | [`Turn.scalar_change`](Tidal/Return/Scalar.lean#L91), [`Turn.recover`](Tidal/Return/Endpoint.lean#L66) |
| (3.14) | 21 | Error in one iteration of the phase map | [`Turn.shape_inverse`](Tidal/Return/PhaseStep.lean#L17), [`Turn.phase_bound`](Tidal/Return/PhaseStep.lean#L62), [`Turn.Orbit.Crossing.bound`](Tidal/Return/Zeros.lean#L137) |
| (3.15) | 21 | Golden ratio limit or recurrent large phase | [`Surge.strong`](Tidal/Surge/Golden.lean#L73), [`Surge.gap`](Tidal/Surge/Gap.lean#L38), [`Surge.alternative`](Tidal/Surge/Gap.lean#L72) |
| (3.16) | 21 | Bounding the impulse across both sides of a turn | [`Turn.impulse_bound`](Tidal/Return/Impulse.lean#L115), [`Turn.impulse`](Tidal/Return/Impulse.lean#L137) |
| (3.17) | 21 | Positive scalar transported through the turning point | [`Turn.identity`](Tidal/Return/Scalar.lean#L24), [`Turn.scalar_deriv`](Tidal/Return/Scalar.lean#L31) |
| (3.18) | 22 | Energy ratio for a single return and its error | [`Shadow.gain_eq`](Tidal/Phase/Energy.lean#L42), [`Shadow.energy_step`](Tidal/Phase/Energy.lean#L48) |
| (3.19) | 22 | Expansion matrix in the outer part of a sweep | [`Turn.characteristic`](Tidal/Return/Away.lean#L18) |

### Section 4

**From a crossing to a tidal record**

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (4.1) | 22 | Expansion along the first Killing direction and its derivative at the maximum | [`Passage.axial_rate`](Tidal/Passage/Axial.lean#L20), [`Replica.Copy.axial`](Tidal/Replica/Impulse.lean#L24) |
| (4.2) | 23 | Variation of speed and total energy away from a central crossing | [`Surge.energy_change`](Tidal/Surge/Drift.lean#L17), [`Surge.speed_upper`](Tidal/Surge/Drift.lean#L40), [`Surge.speed_change`](Tidal/Surge/Drift.lean#L64), [`Semicircle.Sector.spectrum`](Tidal/Semicircle/Sector.lean#L45), [`Semicircle.Sector.clock`](Tidal/Semicircle/Sector.lean#L80) |
| (4.3) | 23 | The complex tidal matrix as a function of phase | [`Tides.pencil_eq`](Tidal/Matrix/Affine.lean#L74), [`Tides.physical_eq`](Tidal/Matrix/Invariant.lean#L36) |
| (4.4) | 24 | Recovering the radial variables with a strictly positive denominator | [`Snapshot.Fits.denominator`](Tidal/Snapshot/Determinant.lean#L62), [`Snapshot.Fits.nonzero`](Tidal/Snapshot/Determinant.lean#L71), [`Snapshot.Fits.recover`](Tidal/Snapshot/Determinant.lean#L79), [`Snapshot.Exposure.read`](Tidal/Snapshot/Fit.lean#L46) |
| (4.5) | 24 | Smooth area and circle coordinates from a single tidal matrix | [`Snapshot.observed`](Tidal/Snapshot/Smooth.lean#L47), [`Snapshot.invertible`](Tidal/Snapshot/Smooth.lean#L52), [`Snapshot.event`](Tidal/Snapshot/Event.lean#L39), [`Snapshot.onto`](Tidal/Snapshot/Event.lean#L55), [`Snapshot.reconstruct`](Tidal/Snapshot/Rigidity.lean#L23), [`Snapshot.unique`](Tidal/Snapshot/Rigidity.lean#L56) |
| (4.6) | 24 | The three real coefficients of the complex quadratic trace | [`Rigidity.trace_quad`](Tidal/Rigidity/Quadratic.lean#L67), [`Rigidity.scalar_eq`](Tidal/Rigidity/Quadratic.lean#L78) |
| (4.7) | 24 | Electric tide at a length maximum | [`Surge.tensors`](Tidal/Surge/Tensors.lean#L30), [`Passage.projected`](Tidal/Passage/Projection.lean#L40) |
| (4.8) | 24 | Magnetic tide at the same maximum | [`Surge.tensors`](Tidal/Surge/Tensors.lean#L30), [`Replica.Copy.magnetic`](Tidal/Replica/Peak.lean#L26) |
| (4.9) | 25 | Axial acceleration and normalized electric tide | [`Passage.axial_rate`](Tidal/Passage/Axial.lean#L20), [`Passage.reading`](Tidal/Passage/Axial.lean#L38), [`Replica.Copy.peak_curved`](Tidal/Replica/Impulse.lean#L47) |
| (4.10) | 25 | Amplitude and logarithmic growth from one pair of tensors | [`Passage.from_matrices`](Tidal/Passage/Projection.lean#L67), [`Replica.Reference.amp_rate`](Tidal/Replica/Amplitude.lean#L55), [`Replica.Copy.instantaneous`](Tidal/Replica/Amplitude.lean#L105) |
| (4.11) | 25 | Recovering amplitude from length, kinematics and tidal powers | [`Passage.recover_amplitude`](Tidal/Passage/Amplitude.lean#L50), [`Passage.equator`](Tidal/Passage/Amplitude.lean#L30) |
| (4.12) | 25 | Strict magnetic dominance at a maximum | [`Surge.peak_powers`](Tidal/Surge/Magnetic.lean#L30), [`Surge.peak_balance`](Tidal/Surge/Magnetic.lean#L55) |
| (4.13) | 25 | Decomposition of the positive power gap | [`Surge.squares`](Tidal/Surge/Excess.lean#L20), [`Surge.margin`](Tidal/Surge/Excess.lean#L29), [`Surge.separation`](Tidal/Surge/Excess.lean#L55) |
| (4.14) | 26 | A lower bound on the quadratic trace at every phase | [`Invariant.test`](Tidal/Invariant/Free.lean#L14), [`Invariant.free`](Tidal/Invariant/Free.lean#L27) |
| (4.15) | 26 | Monotone calibration of the ratio of the two real curvature invariants | [`Passage.Peak.measurable`](Tidal/Passage/Reading.lean#L45), [`Panorama.calibration`](Tidal/Panorama/Accuracy.lean#L99), [`Panorama.uniqueness`](Tidal/Panorama/Accuracy.lean#L117) |
| (4.16) | 26 | The mixed contraction and the sign of the oriented phase | [`Surge.peak_scalar`](Tidal/Surge/Magnetic.lean#L19), [`Replica.Copy.pseudoscalar`](Tidal/Replica/Proper.lean#L21) |
| (4.17) | 26 | Error in the power ratio at a maximum | [`Passage.Peak.normal`](Tidal/Passage/Reading.lean#L36) |
| (4.18) | 26 | Error in the scalar calibration at a maximum | [`Passage.Peak.invariant`](Tidal/Passage/Reading.lean#L64) |
| (4.19) | 26 | A consistency test using the measured acceleration | [`Passage.Peak.agreement`](Tidal/Passage/Agreement.lean#L28), [`Replica.Normal.agreement`](Tidal/Replica/Amplitude.lean#L82) |
| (4.20) | 26 | Relative errors in the inferred parameters for weak passages | [`Panorama.measured`](Tidal/Panorama/Readings.lean#L57), [`Panorama.Estimate.relative`](Tidal/Panorama/Accuracy.lean#L61) |
| (4.21) | 27 | Monotonicity of the transverse rates and accuracy of the local shape | [`Semicircle.slopes`](Tidal/Semicircle/Roots.lean#L46), [`Semicircle.variation`](Tidal/Semicircle/Roots.lean#L76), [`Semicircle.cost`](Tidal/Semicircle/Shape.lean#L40), [`Semicircle.Sector.clock`](Tidal/Semicircle/Sector.lean#L80), [`Snapshot.accuracy`](Tidal/Snapshot/Shape.lean#L43) |
| (4.22) | 27 | Simultaneous estimates for expansion and the tidal spectrum | [`Prism.comparison`](Tidal/Prism/Twin.lean#L60), [`Prism.throughout`](Tidal/Prism/Bounds.lean#L14), [`Prism.windows`](Tidal/Prism/Bounds.lean#L37) |
| (4.23) | 28 | Normalized curvature in both Kasner windows | [`Prism.invariants`](Tidal/Prism/Invariants.lean#L40), [`Prism.limit_power`](Tidal/Prism/LimitPower.lean#L52), [`Prism.limits`](Tidal/Prism/Kasner.lean#L39) |
| (4.24) | 28 | Speciality index and power ratio in the two windows | [`Prism.readings`](Tidal/Prism/Window.lean#L50), [`Prism.departure`](Tidal/Prism/Departure.lean#L39) |
| (4.25) | 28 | Integrated spatial curvature in expansion units | [`Passage.ideal`](Tidal/Passage/Ends.lean#L14), [`Passage.Band.normal`](Tidal/Passage/Moving.lean#L81), [`Replica.Path.integrated`](Tidal/Replica/Record.lean#L49) |
| (4.26) | 29 | Local coordinates and spatial periods in expansion units | [`Zoom.Rotation.pull`](Tidal/Rotate/Turn.lean#L78), [`Zoom.Chart.periods`](Tidal/Zoom/Inject.lean#L50), [`Replica.Cylinder.boxes`](Tidal/Replica/Reach.lean#L50) |
| (4.27) | 29 | Local comparison in each fixed differentiability class | [`Zoom.comparison`](Tidal/Rotate/Boxes.lean#L37), [`Replica.Cylinder.profile`](Tidal/Replica/Profiles.lean#L38) |
| (4.28) | 30 | Selecting a comparison metric from one maximum | [`Panorama.Estimate.axis`](Tidal/Panorama/Parameters.lean#L81), [`Panorama.maximum`](Tidal/Panorama/Windows.lean#L65), [`Panorama.windows`](Tidal/Panorama/Windows.lean#L45) |
| (4.29) | 30 | Frame, volume and expansion of the Taub metric | [`Taub.Profile.volume`](Tidal/Taub/Coframe.lean#L34), [`Taub.Profile.frame`](Tidal/Taub/Coframe.lean#L104), [`Taub.Profile.expansion`](Tidal/Taub/Tide.lean#L16) |
| (4.30) | 30 | Lower and upper bounds on the time left on a normal | [`Surge.lifetime`](Tidal/Surge/Lifetime.lean#L45), [`Replica.Normal.lifetime`](Tidal/Replica/Proper.lean#L40) |
| (4.31) | 31 | Curvature drop across a transition and power ratio at its maximum | [`Returns.thresholds`](Tidal/Returns/Threshold.lean#L56), [`Returns.center_limit`](Tidal/Returns/Intensity.lean#L36), [`Returns.gap`](Tidal/Returns/Gap.lean#L57) |
| (4.32) | 31 | Lower bound on the whole spatial circle | [`Invariant.lower`](Tidal/Invariant/Lower.lean#L25), [`Invariant.factor_le`](Tidal/Invariant/Lower.lean#L41), [`Invariant.absolute`](Tidal/Invariant/Compact.lean#L30) |
| (4.33) | 32 | Dimensionless bound in remaining proper time on every area slice | [`Invariant.mixed`](Tidal/Invariant/Reserve.lean#L14), [`Invariant.cube`](Tidal/Invariant/Reserve.lean#L31), [`Invariant.absolute`](Tidal/Invariant/Compact.lean#L30) |
| (4.34) | 32 | Jacobian of the two real curvature invariants and the six-point bound | [`SliceRank.jacobian`](Tidal/SliceRank/Jacobian.lean#L23), [`SliceRank.selected`](Tidal/SliceRank/Exceptions.lean#L47), [`SliceRank.Cubic.bound`](Tidal/SliceRank/Polynomial.lean#L49), [`SliceRank.exceptions`](Tidal/SliceRank/Exceptions.lean#L62), [`SliceRank.physical`](Tidal/SliceRank/Physical.lean#L16), [`SliceRank.patch`](Tidal/SliceRank/Arc.lean#L32) |

### Section 5

**From transverse flux to a law in proper time**

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (5.1) | 33 | Estimates on density, twist and crossing speed for typical parameters | [`Flux.rough_ae`](Tidal/Flux/Tail.lean#L162), [`BandFlux.deep`](Tidal/BandFlux/Depth.lean#L47) |
| (5.2) | 33 | Integrated crossing count on a dyadic time interval | [`BandFlux.exact_count`](Tidal/BandFlux/Count.lean#L17), [`BandFlux.countflux`](Tidal/BandFlux/Count.lean#L47) |
| (5.3) | 33 | Flux through zero, including multiplicities | [`Areal.crossing_flux`](Tidal/Areal/Flux.lean#L22), [`BandFlux.volume_jet`](Tidal/BandFlux/Volume.lean#L41), [`BandFlux.flux`](Tidal/BandFlux/Volume.lean#L56) |
| (5.4) | 34 | Normalized equations in area time | [`ArealCost.dshear`](Tidal/ArealCost/Flow.lean#L12), [`ArealCost.dP`](Tidal/ArealCost/Flow.lean#L17), [`ArealCost.dlog_n`](Tidal/ArealCost/Flow.lean#L29), [`ArealCost.dlog_D`](Tidal/ArealCost/Flow.lean#L35) |
| (5.5) | 34 | Pointwise and integrated bounds for the variational equations | [`ArealCost.Bound.amplitude`](Tidal/ArealCost/Slab.lean#L41), [`ArealCost.Bound.rate_bound`](Tidal/ArealCost/Balance.lean#L46), [`ArealCost.integral`](Tidal/ArealCost/Integral.lean#L30) |
| (5.6) | 34 | Time offset and reading error between a maximum and the center of its sweep | [`Summits.precise`](Tidal/Summits/Precision.lean#L17), [`Summits.accurate`](Tidal/Summits/Precision.lean#L54), [`Sharp.endpoint`](Tidal/Sharp/Endpoint.lean#L33) |
| (5.7) | 35 | Exact phase orbit close to the observed one | [`Shadow.Train.Late.shadow`](Tidal/Phase/Train.lean#L206), [`PhaseRate.accuracy`](Tidal/PhaseRate/Clock.lean#L23) |
| (5.8) | 35 | Successive shapes in an era and the corresponding Gauss digit | [`Shadow.Regular.era`](Tidal/Phase/Eras.lean#L100), [`Timing.Chain.members`](Tidal/Timing/Events.lean#L119) |
| (5.9) | 35 | Energy ratio across an era and summable errors | [`Shadow.Regular.era_clock`](Tidal/Phase/Energy.lean#L121), [`PhaseRate.whole`](Tidal/PhaseRate/Clock.lean#L45), [`PhaseRate.era`](Tidal/PhaseRate/Clock.lean#L59) |
| (5.10) | 35 | Separation from rational thresholds | [`Sharp.diophantine`](Tidal/Sharp/Diophantine.lean#L83) |
| (5.11) | 36 | Derivative of the crossing phase with respect to log density | [`Flux.dreading`](Tidal/Flux/Twist.lean#L119), [`Flux.contrast_tanh`](Tidal/Flux/Twist.lean#L143) |
| (5.12) | 36 | Lipschitz estimate for the correction from observed to exact phase | [`Section.Late.lip`](Tidal/Section/Late.lean#L36), [`Transverse.Strong.lipschitz`](Tidal/Transverse/Comparison.lean#L130) |
| (5.13) | 37 | Weighted comparison of nearby orbits | [`Transverse.growth`](Tidal/Transverse/Gronwall.lean#L35), [`Transverse.Window.local_estimate`](Tidal/Transverse/Window.lean#L114), [`Transverse.Window.close`](Tidal/Transverse/Window.lean#L147) |
| (5.14) | 37 | Difference between their errors over one return | [`Transverse.defect_fit`](Tidal/Transverse/Landing.lean#L180), [`Transverse.near_step`](Tidal/Transverse/Comparison.lean#L30), [`Transverse.Strong.step`](Tidal/Transverse/Comparison.lean#L103) |
| (5.15) | 38 | Inverse branch derivative and continued fraction cylinder lengths | [`WordEnergy.cylinder`](Tidal/WordEnergy/Density.lean#L14), [`WordEnergy.evaluate`](Tidal/WordEnergy/Density.lean#L34), [`Entropy.Point.exact`](Tidal/Entropy/Cylinders.lean#L96) |
| (5.16) | 38 | Gauss mean of the logarithmic phase and the ergodic limit | [`Entropy.mean`](Tidal/Entropy/Mean.lean#L105), [`Entropy.typical`](Tidal/Entropy/Mean.lean#L125) |
| (5.17) | 38 | Growth of log area time per era | [`Timing.Chain.close`](Tidal/Timing/Slices.lean#L97), [`Timing.limit`](Tidal/Timing/Inverse.lean#L41) |
| (5.18) | 38 | Information in a word of era lengths and logarithmic energy loss | [`WordEnergy.split`](Tidal/WordEnergy/Density.lean#L52), [`WordEnergy.words`](Tidal/WordEnergy/Eras.lean#L24), [`PhaseRate.bit`](Tidal/PhaseRate/Clock.lean#L69) |
| (5.19) | 38 | Sharp interval of width one bit for the residual | [`WordEnergy.interval`](Tidal/WordEnergy/Density.lean#L43), [`WordEnergy.bit`](Tidal/WordEnergy/Bit.lean#L43), [`WordEnergy.one_bit`](Tidal/WordEnergy/Eras.lean#L38) |
| (5.20) | 39 | Infinite measure for individual passages | [`Polarity.by_era`](Tidal/Polarity/Band.lean#L47), [`Polarity.Law.full`](Tidal/Polarity/Intervals.lean#L48), [`Summits.rate`](Tidal/Summits/Precision.lean#L70) |
| (5.21) | 40 | Remaining normal proper time and integrated expansion | [`Summits.bracket_log`](Tidal/Summits/Remaining.lean#L17), [`Summits.elapsed`](Tidal/Summits/Remaining.lean#L49) |

### Section 6

**Tidal clocks in free fall**

#### Weyl spectrum and crossing values

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (6.1) | 41 | Approximation to the Weyl spectrum across the central interval, including the poles | [`Semicircle.uniform`](Tidal/Semicircle/Circle.lean#L50), [`Semicircle.central`](Tidal/Semicircle/Interval.lean#L60), [`Semicircle.Sharp.physical`](Tidal/Semicircle/Physical.lean#L38) |
| (6.2) | 41 | Time span and suppression of twist in that interval | [`Belt.Central.offset`](Tidal/Belt/Depth.lean#L45), [`Belt.Central.cool`](Tidal/Belt/Depth.lean#L17) |
| (6.3) | 42 | Semicircle for the ratio of two eigenvalues and direction of travel | [`Taub.Transition.quotients`](Tidal/Taub/Axes.lean#L43), [`Taub.Transition.semicircle`](Tidal/Taub/Semicircle.lean#L55), [`Taub.Transition.falling`](Tidal/Taub/Arc.lean#L54) |
| (6.4) | 42 | Where each cut occurs on a sweep | [`Sharp.transverse`](Tidal/Sharp/Lengths.lean#L62), [`Sharp.sharp_position`](Tidal/Sharp/Order.lean#L74), [`Taub.Transition.values`](Tidal/Taub/Events.lean#L63) |
| (6.5) | 42 | Three lower bounds on eigenvalue separations | [`Sundial.gaps`](Tidal/Sundial/Distances.lean#L15) |
| (6.6) | 43 | Joint error in the inferred shape and crossing position | [`Sharp.sharp_ratio`](Tidal/Sharp/Order.lean#L56), [`Sharp.sharp_position`](Tidal/Sharp/Order.lean#L74), [`Sharp.combined`](Tidal/Sharp/Calibration.lean#L77) |
| (6.7) | 44 | Recovering the phase throughout the interval between the two cuts | [`Ranging.Point.polynomial`](Tidal/Ranging/Noise.lean#L49), [`Ranging.along`](Tidal/Ranging/Curves.lean#L40) |
| (6.8) | 44 | Reconstructing the normalized cubic from the complex index | [`Letter.Tilt.spread_eq`](Tidal/Plateau/Spread.lean#L41), [`Ranging.conditioning`](Tidal/Ranging/Gain.lean#L15) |
| (6.9) | 45 | Curvature threshold and the expansion clock | [`Cutoff.curvature`](Tidal/Cutoff/Crests.lean#L74), [`Cutoff.log_scale`](Tidal/Cutoff/Depth.lean#L56) |

#### A passage in free fall

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (6.10) | 49 | Shape and scalar errors at a length maximum in free fall | [`MotionPeak.accurate`](Tidal/MotionPeak/Accuracy.lean#L55), [`Tetrad.calibration`](Tidal/Tetrad/Calibration.lean#L33) |
| (6.11) | 49 | Frame invariant tests for the end of an era and the bit | [`MotionPeak.thresholds`](Tidal/MotionPeak/Levels.lean#L42), [`MotionPeak.decisions`](Tidal/MotionPeak/Tests.lean#L23), [`MotionPeak.rational`](Tidal/MotionPeak/Tests.lean#L53) |
| (6.12) | 50 | Logarithmic slope of the Killing length along a geodesic | [`MotionPeak.first`](Tidal/MotionPeak/Derivative.lean#L30), [`MotionPeak.second`](Tidal/MotionPeak/Derivative.lean#L36) |
| (6.13) | 51 | Bounds on remaining geodesic proper time | [`Duration.bound`](Tidal/Duration/Proper.lean#L76), [`Duration.lower_time`](Tidal/Duration/Proper.lean#L84), [`Duration.finishes`](Tidal/Duration/Proper.lean#L14) |

#### Momentum and the limiting geodesic flow

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (6.14) | 52 | Distribution of terminal mechanical momentum at fixed Killing momenta | [`Impulses.cylinder_law`](Tidal/Impulses/Cylinder.lean#L33), [`Impulses.distribution`](Tidal/Impulses/Law.lean#L23) |
| (6.15) | 52 | Leading correction to the limiting transverse light direction | [`Optical.scaled`](Tidal/Optical/Beam.lean#L57), [`Optical.deficit`](Tidal/Optical/Beam.lean#L69), [`Transport.Radial.axial`](Tidal/Transport/Axial.lean#L63) |
| (6.16) | 53 | Equalization of the two tidal powers in a moving frame | [`Belt.growing`](Tidal/Belt/Width.lean#L33), [`Belt.power`](Tidal/Belt/Power.lean#L53), [`Belt.simultaneous`](Tidal/Belt/Tracks.lean#L49) |
| (6.17) | 53 | Hamiltonian from the mass shell and the canonical evolution | [`Pilot.Form.sq`](Tidal/Pilot/Shape.lean#L53), [`Pilot.Form.momentum`](Tidal/Pilot/Hamilton.lean#L27), [`FreeFall.derivative`](Tidal/FreeFall/Momentum.lean#L35), [`FreeFall.clock_rate`](Tidal/FreeFall/Momentum.lean#L55) |
| (6.18) | 53 | Bound on the rate of change of mechanical momentum | [`Pilot.Form.project`](Tidal/Pilot/Norm.lean#L13), [`Pilot.Form.geobound`](Tidal/Pilot/Norm.lean#L23), [`Pilot.Flight.geobound`](Tidal/Pilot/Norm.lean#L40) |
| (6.19) | 53 | Angular mean of the connection tail, joint energy estimate and momentum error | [`Scattering.dmean`](Tidal/Scattering/Mean.lean#L27), [`Scattering.FinalGauge.mean_identity`](Tidal/Scattering/Memory.lean#L33), [`Memory.value`](Tidal/Memory/Mean.lean#L17), [`Scattering.FinalGauge.wave_square`](Tidal/Scattering/FinalGauge.lean#L66), [`Scattering.coupled`](Tidal/Scattering/Impulse.lean#L43), [`Scattering.impulse`](Tidal/Scattering/Impulse.lean#L72), [`Transport.Radial.estimate`](Tidal/Transport/Momentum.lean#L60) |
| (6.20) | 55 | Momentum control for trajectories ending at rest | [`Still.finite`](Tidal/Still/Zero.lean#L39), [`Still.rest`](Tidal/Still/End.lean#L25) |
| (6.21) | 55 | Comparison of two such trajectories | [`Still.compare`](Tidal/Still/Pair.lean#L28), [`Still.amplified`](Tidal/Still/Monotone.lean#L17), [`Still.unique`](Tidal/Still/Unique.lean#L46) |
| (6.22) | 57 | Bounding the accumulated force by a single optical length weight | [`Memory.tail_bounds`](Tidal/Memory/Weight.lean#L37), [`Memory.dtail`](Tidal/Memory/Weight.lean#L50), [`Memory.weighted`](Tidal/Memory/Bounds.lean#L24) |
| (6.23) | 57 | Separation from zero for nonzero Killing momenta in the indicated regime | [`Bend.charge`](Tidal/Bend/Charge.lean#L23), [`Bend.near`](Tidal/Bend/Gain.lean#L45), [`Uniqueness.momentum_lower`](Tidal/Uniqueness/Momentum.lean#L18) |

#### Counting passages and transitions

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (6.24) | 59 | Accuracy of the proper time clock throughout a sweep | [`Tally.directly`](Tidal/Tally/Direct.lean#L26), [`Tally.restarted`](Tidal/Tally/Direct.lean#L39) |
| (6.25) | 59 | Reading the era number at an arbitrary stopping time | [`Tally.Estimate.limit`](Tidal/Tally/Rates.lean#L29), [`Tally.reverse`](Tidal/Tally/Hand.lean#L57) |
| (6.26) | 62 | Counting all transitions with and without the longest era | [`Trim.Census.law`](Tidal/Trim/Record.lean#L44), [`Trim.Result.deletion`](Tidal/Trim/Record.lean#L54), [`Trim.double`](Tidal/Trim/Schedule.lean#L46) |

#### Proper time from one event

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (6.27) | 63 | Norms of spectral projectors and the observer boost | [`Principal.projector`](Tidal/Principal/Norm.lean#L16), [`Principal.weights`](Tidal/Principal/Norm.lean#L24), [`Principal.gain_eq`](Tidal/Principal/Norm.lean#L31) |
| (6.28) | 63 | Curvature length and the frozen comparison solution | [`Instant.decompose`](Tidal/Instant/Beam.lean#L42), [`Instant.local_scale`](Tidal/Instant/Estimate.lean#L31) |
| (6.29) | 63 | Time left from one measurement on the slow and fast branches | [`Sundial.both`](Tidal/Sundial/Both.lean#L31), [`Tetrad.timer`](Tidal/Tetrad/Clock.lean#L50), [`Tetrad.normal_clock`](Tidal/Tetrad/Stationary.lean#L35) |
| (6.30) | 63 | Algebraic clock and branch selection for fast observers | [`Principal.fractions`](Tidal/Principal/Norm.lean#L58), [`Sundial.falling`](Tidal/Sundial/All.lean#L42), [`Rest.Forecast.threshold`](Tidal/Rest/Regime.lean#L28) |
| (6.31) | 65 | Sum of squares controlling decay in both directions | [`Instant.identity`](Tidal/Instant/Beam.lean#L71), [`Instant.strict`](Tidal/Instant/Beam.lean#L80) |

#### Precision, amplification and sampling

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (6.32) | 66 | Distance to a vanishing quadratic trace and dependence on the boost | [`Precision.formula`](Tidal/Precision/Distance.lean#L95), [`Precision.geodesic`](Tidal/Precision/Frame.lean#L53), [`Tetrad.pole`](Tidal/Tetrad/Pole.lean#L53) |
| (6.33) | 67 | Relative error bound for the speciality index | [`Guard.digit`](Tidal/Guard/Digit.lean#L20), [`Guard.protects`](Tidal/Guard/Observer.lean#L40), [`Tetrad.stability`](Tidal/Tetrad/Protection.lean#L67) |
| (6.34) | 67 | Choosing the forecasting precision from the reported matrix | [`Readout.adaptive`](Tidal/Readout/Selector.lean#L34), [`Tetrad.snapshot`](Tidal/Tetrad/Snapshot.lean#L46) |
| (6.35) | 69 | Cubic amplification at large index uniformly in the error radius | [`Guard.Moments.high`](Tidal/Guard/Amplification.lean#L65), [`Tetrad.stability`](Tidal/Tetrad/Protection.lean#L67) |
| (6.36) | 69 | Coefficient of the cubic pole at a fixed measurement | [`Critical.limit_worst`](Tidal/Critical/Worst.lean#L29), [`Tetrad.pole`](Tidal/Tetrad/Pole.lean#L53) |
| (6.37) | 70 | Exact quadratic divergence in the degenerate case | [`Tangent.optimal`](Tidal/Tangent/Limit.lean#L20), [`Tangent.formula`](Tidal/Tangent/Example.lean#L36), [`Tangent.classification`](Tidal/Tangent/Dichotomy.lean#L20) |
| (6.38) | 72 | Waiting time after the negative crossing and tolerance to timing error | [`Tetrad.trigger`](Tidal/Tetrad/Appointment.lean#L85), [`Tetrad.noisy_trigger`](Tidal/Tetrad/Appointment.lean#L110) |
| (6.39) | 72 | Relative duration of the sampling interval and its frequency law | [`Letter.Span.read_ratio`](Tidal/Window/Compare.lean#L77), [`Letter.Span.widths`](Tidal/Window/Frequency.lean#L63), [`Tetrad.widths`](Tidal/Tetrad/Widths.lean#L42) |
| (6.40) | 73 | Estimating both times from five real numbers | [`Tetrad.instrument_five`](Tidal/Tetrad/Instrument.lean#L79), [`Tetrad.noisy_shape`](Tidal/Tetrad/Shape.lean#L80) |
| (6.41) | 73 | Recovering the pole coefficient from the same five numbers | [`Projection.noisy`](Tidal/Projection/Accuracy.lean#L22), [`Tetrad.noisy_shape`](Tidal/Tetrad/Shape.lean#L80) |
| (6.42) | 73 | Relating instrumental tolerance to the width of the sampling interval | [`Tolerance.fits`](Tidal/Tolerance/Budget.lean#L21), [`Tolerance.phase_bounds`](Tidal/Tolerance/Fraction.lean#L16), [`Tetrad.tolerance_band`](Tidal/Tetrad/Fraction.lean#L52) |

#### Prediction from two readings

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (6.43) | 76 | Matrix error budget with the initial Lorentz factor | [`Letter.Sensor.capture`](Tidal/Sensor/Read.lean#L57), [`Letter.Sensor.resolution`](Tidal/Sensor/Resolution.lean#L14) |
| (6.44) | 79 | Outer measure of changes for which the bit disagreement comes much later | [`Scale.Calibrated.late_bits`](Tidal/Scale/Lag.lean#L46), [`Letter.Assembly.Aligned.lag`](Tidal/Assembly/Lag.lean#L39) |

#### Price and minimum failure density

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (6.45) | 82 | Logarithmic precision and its second order correction | [`Budget.warning_limit`](Tidal/Assembly/Threshold.lean#L14), [`Deadline.table`](Tidal/Deadline/Price.lean#L37) |
| (6.46) | 82 | Critical failure rates from alternating strings and the next bit | [`Balance.error_eq`](Tidal/Balance/Fan.lean#L76), [`Balance.at_critical`](Tidal/Balance/Critical.lean#L62) |
| (6.47) | 82 | Open range of attainable costs and the exact one percent threshold | [`Letter.Assembly.ForecastLaw.critical`](Tidal/Assembly/ForecastLaw.lean#L51), [`Letter.Assembly.ExactPrice.costs`](Tidal/Assembly/Steps.lean#L22), [`Letter.Assembly.ForecastLaw.percent`](Tidal/Assembly/PriceScale.lean#L62) |
| (6.48) | 82 | Minimum failure density on each interval, including the upper endpoint | [`Letter.Assembly.ForecastLaw.step`](Tidal/Assembly/ForecastLaw.lean#L43), [`Letter.Assembly.ForecastLaw.minimum`](Tidal/Assembly/ForecastLaw.lean#L64) |
| (6.49) | 83 | Logarithmic cost as tolerance tends to zero and a uniform remainder | [`Letter.Assembly.ForecastLaw.remainder`](Tidal/Assembly/PriceScale.lean#L56), [`Alternation.digits`](Tidal/Alternation/Constant.lean#L42) |
| (6.50) | 83 | Recovering the exponential rate from word frequencies and the longest alternating run | [`Spelling.stationary_rate`](Tidal/Spelling/Reading.lean#L65), [`Alternation.Times.error`](Tidal/Alternation/Record.lean#L21), [`Alternation.typical`](Tidal/Alternation/Record.lean#L66) |

#### Frequencies of finite words

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (6.51) | 84 | Pooling phase lengths after fixing the initial bit | [`Balance.zone_law`](Tidal/Balance/Fan.lean#L67), [`Balance.error_eq`](Tidal/Balance/Fan.lean#L76) |
| (6.52) | 84 | Alternating strings maximize the relevant masses at fixed number of ones | [`Alternation.insert`](Tidal/Alternation/Insert.lean#L100), [`Alternation.maximal`](Tidal/Alternation/Start.lean#L74), [`Balance.extremal`](Tidal/Balance/Word.lean#L120) |
| (6.53) | 84 | Elementary exponential bounds for the maximal mass | [`Spelling.bounds`](Tidal/Spelling/Peak.lean#L35), [`Spelling.sharp_bounds`](Tidal/Spelling/Flip.lean#L115) |
| (6.54) | 85 | Comparison of initial densities and near multiplicativity | [`Alternation.relative`](Tidal/Alternation/Overlap.lean#L26), [`Alternation.overlap`](Tidal/Alternation/Overlap.lean#L45), [`Alternation.calibrated_succ`](Tidal/Alternation/Overlap.lean#L82) |
| (6.55) | 86 | Two-sided exponential bounds for the length of an alternating cylinder | [`Alternation.calibrated_succ`](Tidal/Alternation/Overlap.lean#L82), [`Alternation.calibrated`](Tidal/Alternation/Overlap.lean#L98) |
| (6.56) | 86 | Comparing stationary frequency with phase length | [`Spelling.density`](Tidal/Spelling/Density.lean#L72), [`Spelling.next_frequency`](Tidal/Spelling/Density.lean#L104) |
| (6.57) | 87 | Weighted budget for a fixed past and control of exceptional phases | [`Budget.discount`](Tidal/Budget/Charge.lean#L140), [`Budget.control`](Tidal/Budget/Series.lean#L83), [`Budget.cover`](Tidal/Budget/Cover.lean#L13) |
| (6.58) | 87 | Sufficient finite budget uniform in the lead | [`Budget.pays`](Tidal/Budget/Price.lean#L66), [`Budget.choose_scale`](Tidal/Budget/Cover.lean#L34), [`Budget.Protocol.predict`](Tidal/Budget/Protocol.lean#L76) |
| (6.59) | 88 | Allowance for the last block and the integer cutoff | [`Deadline.table`](Tidal/Deadline/Price.lean#L37), [`Deadline.pay_with`](Tidal/Deadline/Payment.lean#L115), [`Deadline.Clear.report_with`](Tidal/Deadline/Final.lean#L82) |

#### A rule attaining the minimum

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (6.60) | 89 | Choosing how many ones to test using the two split digits | [`Balance.threshold_top`](Tidal/Balance/Predict.lean#L99), [`Balance.tests_stable`](Tidal/Balance/Stable.lean#L91), [`Balance.read_pair`](Tidal/Balance/Readings.lean#L76) |
| (6.61) | 89 | Deterministic allocation of errors among three indistinguishable continuations | [`Balance.quota_eq`](Tidal/Balance/Quantile.lean#L70), [`Balance.equalize`](Tidal/Balance/Equalizer.lean#L77), [`Balance.correct`](Tidal/Balance/Equalizer.lean#L98) |
| (6.62) | 90 | Comparing pooled and uniform densities | [`Balance.pool_lower`](Tidal/Balance/Kernel.lean#L26), [`Balance.series_lower`](Tidal/Balance/Kernel.lean#L43), [`Balance.density`](Tidal/Balance/Kernel.lean#L86) |
| (6.63) | 90 | Margins at the two edges of a branch | [`Balance.first_edge`](Tidal/Balance/Kernel.lean#L97), [`Balance.high_edge`](Tidal/Balance/Kernel.lean#L113), [`Balance.low_edge`](Tidal/Balance/Kernel.lean#L127) |
| (6.64) | 90 | Upper and lower bounds on each failure level | [`Balance.price_range`](Tidal/Balance/Maximum.lean#L115), [`Balance.price_step`](Tidal/Balance/Light.lean#L22) |
| (6.65) | 91 | Local outer measure of failures at a fixed base | [`Balance.phase_rate`](Tidal/Balance/Danger.lean#L74), [`Balance.exceptional`](Tidal/Balance/Danger.lean#L132), [`Balance.spatial`](Tidal/Balance/Transfer.lean#L58) |
| (6.66) | 91 | Comparing interval lengths under inverse branches | [`Spelling.pull`](Tidal/Spelling/Metric.lean#L38), [`Spelling.fixed_rate`](Tidal/Spelling/Metric.lean#L76) |
| (6.67) | 92 | Margin for rounding within one branch | [`Balance.Bundle.room_bound`](Tidal/Balance/Room.lean#L77), [`Balance.Bundle.allow`](Tidal/Balance/Room.lean#L105) |
| (6.68) | 92 | Mass on a truncated interval after two inverse steps | [`Balance.dispersed`](Tidal/Balance/Shape.lean#L77), [`Balance.small_density`](Tidal/Balance/Shape.lean#L57), [`Balance.clip_lower`](Tidal/Balance/Slice.lean#L99) |
| (6.69) | 92 | Bounds on sections in both directions | [`Balance.lower_side`](Tidal/Balance/Sides.lean#L24), [`Balance.upper_side`](Tidal/Balance/Sides.lean#L25), [`Balance.Side.bound`](Tidal/Balance/Partial.lean#L131) |
| (6.70) | 93 | Error bound across several branches | [`Balance.Shape.density`](Tidal/Balance/Density.lean#L68), [`Balance.cap_pair`](Tidal/Balance/Split.lean#L49), [`Balance.Bundle.cap`](Tidal/Balance/Pooled.lean#L19) |

#### Indistinguishable histories and sharp lower bounds

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (6.71) | 96 | Cost of all rounding boundaries on one prefix | [`Cluster.fringe`](Tidal/Cluster/Fringe.lean#L53), [`Cluster.Room.loss`](Tidal/Cluster/Room.lean#L52) |
| (6.72) | 96 | Recurrence of fast growth blocks with prescribed bits | [`Cluster.Block.large`](Tidal/Cluster/Block.lean#L33), [`Cluster.step`](Tidal/Cluster/Harmonic.lean#L71), [`Cluster.visits`](Tidal/Cluster/Visit.lean#L47) |
| (6.73) | 97 | Precision compatible with indistinguishability at equality | [`Cluster.Ready.price`](Tidal/Cluster/Display.lean#L30), [`Cluster.fine`](Tidal/Cluster/Size.lean#L54) |
| (6.74) | 97 | Keeping the entire history of rounded readings unchanged | [`Cluster.Ready.fits`](Tidal/Cluster/Dates.lean#L24), [`Cluster.Ready.display`](Tidal/Cluster/Display.lean#L51), [`Letter.Scan.Transcript.tape`](Tidal/Assembly/Tape.lean#L32) |
| (6.75) | 98 | Multiple bit disagreement dates compatible with one history | [`Cluster.dates`](Tidal/Cluster/Dates.lean#L35), [`Cluster.many`](Tidal/Cluster/Many.lean#L74), [`Warning.choices`](Tidal/Warning/Trials.lean#L36) |
| (6.76) | 100 | Necessary bound at each endpoint of the precision budget | [`Letter.Assembly.Aligned.lower_price`](Tidal/Assembly/Third.lean#L104), [`Letter.Assembly.Aligned.sharpLoss`](Tidal/Assembly/ForecastLaw.lean#L101) |
| (6.77) | 101 | Explicit constants for the exponential decay of the failure levels | [`Letter.Assembly.error_scale`](Tidal/Assembly/PriceScale.lean#L16) |

#### Agreement between records

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (6.78) | 104 | Joint rank frequencies when the choice of cut is hidden | [`Percentile.Blind.error`](Tidal/Percentile/Blind.lean#L92), [`Letter.Assembly.Aligned.unlabelled`](Tidal/Percentile/Inspection.lean#L13) |
| (6.79) | 109 | Sharp upper limit for the length of a run of opposite bits | [`Streak.law`](Tidal/Streak/Reports.lean#L46), [`Streak.full_fibre`](Tidal/Streak/Slip.lean#L39), [`Letter.Assembly.Aligned.slips`](Tidal/Assembly/Slips.lean#L27) |
| (6.80) | 112 | Disagreement in a window before and after a one-bit shift | [`Streak.Law.slip`](Tidal/Streak/Slip.lean#L30), [`Fan.all_curves`](Tidal/Fan/Curves.lean#L93), [`Fan.exists_spectrum`](Tidal/Fan/Signals.lean#L25) |

### Section 7

**Starting from a homogeneous universe**

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (7.1) | 116 | Constant Kasner directions on the universal cover | [`KasnerChart.decomposition`](Tidal/KasnerChart/Metric.lean#L34), [`KasnerChart.weights`](Tidal/KasnerChart/Scale.lean#L69), [`KasnerChart.pullback`](Tidal/KasnerChart/Differential.lean#L40), [`KasnerChart.complete`](Tidal/KasnerChart/Global.lean#L30) |
| (7.2) | 116 | Exceptional volume for the excess of radial over homogeneous light travel | [`Ribbon.exceptional`](Tidal/Ribbon/Entry.lean#L47), [`Ribbon.horizon`](Tidal/Ribbon/Result.lean#L71) |
| (7.3) | 117 | Uniform lower bound on density along the indicated initial section | [`Ribbon.fixed`](Tidal/Ribbon/Spread.lean#L39), [`Ribbon.power`](Tidal/Ribbon/Power.lean#L47) |
| (7.4) | 118 | Local insertion preserving the momentum constraint | [`Insertion.vary`](Tidal/Insertion/Patch.lean#L45), [`Insertion.valid`](Tidal/Insertion/Patch.lean#L62), [`Insertion.interior`](Tidal/Insertion/Coat.lean#L56), [`Insertion.unchanged`](Tidal/Insertion/Rim.lean#L27) |

### Section 8

**Prescribing a finite jet from a final Kasner state**

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (8.1) | 119 | Margins in the central values for a chain of reflections | [`Track.Inside.next`](Tidal/Track/Geometry.lean#L74), [`Track.Start.aligned`](Tidal/Track/Ladder.lean#L45), [`Singular.Central.margins`](Tidal/Singular/Central.lean#L38) |
| (8.2) | 119 | Recursion for slopes from the prescribed spatial derivatives | [`Jets.complete`](Tidal/Jets/Complete.lean#L36), [`Jets.prescription`](Tidal/Jets/Prescription.lean#L41), [`Takeoff.Active.forward_value`](Tidal/Takeoff/Encode.lean#L81) |
| (8.3) | 119 | Accuracy of the final Kasner shape to any prescribed inverse power | [`Realize.Input.small_error`](Tidal/Realize/Correction.lean#L37), [`Realize.Solved.prescribed`](Tidal/Realize/Physical.lean#L60), [`Realize.Solved.close`](Tidal/Realize/Endstate.lean#L31) |
| (8.4) | 119 | Analytic evolution from zero terminal data | [`Disk.Evolution.integral_eq`](Tidal/Disk/Contract.lean#L81), [`Disk.Evolution.derivative`](Tidal/Disk/Transport.lean#L57), [`Disk.Evolution.real_solution`](Tidal/Disk/RealData.lean#L71) |
| (8.5) | 120 | Integral estimates for loss of radius in a shrinking complex disk | [`Disk.Clock.integrate_cost`](Tidal/Disk/Weights.lean#L26), [`Disk.Clock.integrate_slopeCost`](Tidal/Disk/Weights.lean#L36) |
| (8.6) | 120 | Gaining one order of contact by backward integration | [`Jets.Pass.preserves`](Tidal/Jets/Stabilize.lean#L59), [`Jets.Approx.matching`](Tidal/Jets/Reverse.lean#L49), [`Jets.differentiate_primitive`](Tidal/Jets/Primitive.lean#L11) |
| (8.7) | 121 | Two choices of reflection variables in the original equations | [`Leg.change_rhs`](Tidal/Leg/Change.lean#L22), [`Leg.Flow.physical`](Tidal/Leg/Change.lean#L69) |
| (8.8) | 121 | Elementary reflection and its asymptotic lines | [`Soliton.Good.energy`](Tidal/Soliton/Energy.lean#L61), [`Soliton.Good.orbit`](Tidal/Soliton/Orbit.lean#L71), [`Soliton.Good.asymptote`](Tidal/Soliton/Asymptotes.lean#L68) |
| (8.9) | 121 | Updating height and twist between successive lines | [`Soliton.Parameters.next_height`](Tidal/Soliton/Update.lean#L47), [`Soliton.Parameters.next_twist`](Tidal/Soliton/Update.lean#L53), [`Soliton.Parameters.exchange`](Tidal/Soliton/Update.lean#L70) |
| (8.10) | 122 | Wave equations in the terminal region | [`Singular.Weighted.flow`](Tidal/Singular/Recover.lean#L58), [`Singular.Weighted.inverse`](Tidal/Singular/Terminal.lean#L26) |
| (8.11) | 122 | Evolution of slopes and propagation of the spatial constraint | [`Singular.Weighted.flow`](Tidal/Singular/Recover.lean#L58), [`LocalWave.Flow.exact_of_decay`](Tidal/LocalWave/Constraint.lean#L33) |
| (8.12) | 122 | Weighted unknowns for the problem on the infinite interval | [`Singular.Margins.solve`](Tidal/Singular/Ray.lean#L65), [`Singular.Weighted.accurate`](Tidal/Singular/Weighted.lean#L64), [`Singular.Weighted.exact`](Tidal/Singular/Balance.lean#L95) |
| (8.13) | 123 | Full evolution equations during a single reflection | [`Leg.Correction.flow`](Tidal/Leg/Recover.lean#L72), [`Leg.Flow.physical`](Tidal/Leg/Change.lean#L69) |
| (8.14) | 123 | Removing the leading variation along the reflection | [`Leg.align`](Tidal/Leg/Perturbation.lean#L70), [`Leg.Frame.acc_var`](Tidal/Leg/Frame.lean#L75), [`Leg.speed_rate`](Tidal/Leg/Jacobi.lean#L25) |
| (8.15) | 125 | Nonflat Kasner exponents in the terminal region | [`Endpoint.actual`](Tidal/Endpoint/Frame.lean#L41), [`Endpoint.exponents_eq`](Tidal/Endpoint/Kasner.lean#L23), [`Endpoint.Settles.nonflat`](Tidal/Endpoint/Uniform.lean#L30) |

### Section 9

**Ending the oscillations of a given solution**

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (9.1) | 125 | A sequence of returns selected for a target shape | [`Landing.visits`](Tidal/Landing/Origin.lean#L90), [`Landing.choose`](Tidal/Landing/Chosen.lean#L72), [`Landing.prescribe`](Tidal/Landing/Uniform.lean#L53) |
| (9.2) | 125 | Energy and speed at the two ends of the selected return | [`Landing.Series.return_energy`](Tidal/Landing/Series.lean#L68), [`Landing.Series.energy`](Tidal/Landing/End.lean#L21) |
| (9.3) | 125 | Momentum estimate on the return | [`Landing.work`](Tidal/Landing/Work.lean#L24), [`Landing.OnLeg.upper`](Tidal/Landing/Leg.lean#L66) |
| (9.4) | 125 | Limiting density ratio, speed and twist on the chosen leg | [`Landing.Series.density`](Tidal/Landing/Limits.lean#L59), [`Landing.Series.ratio`](Tidal/Landing/Limits.lean#L81), [`Landing.Series.decay`](Tidal/Landing/End.lean#L32) |
| (9.5) | 126 | Radial slice expressed in the local jet variables | [`Takeoff.circle_eq`](Tidal/Takeoff/Polar.lean#L61), [`Takeoff.Arc.jets`](Tidal/Takeoff/Arc.lean#L49), [`Takeoff.Arc.slopes`](Tidal/Takeoff/Arc.lean#L71) |
| (9.6) | 126 | From the selected radial phase to the prescribed terminal shape | [`Takeoff.Slice.target`](Tidal/Takeoff/Slice.lean#L58), [`Takeoff.Departure.select`](Tidal/Takeoff/Departure.lean#L73), [`Landing.Chosen.tracking`](Tidal/Landing/Accuracy.lean#L16) |
| (9.7) | 126 | Solving the constraint for momentum while retaining contact | [`Collar.Piece.join_valid`](Tidal/Collar/Blend.lean#L48), [`Collar.Compatible.change_M`](Tidal/Collar/Cancel.lean#L40) |
| (9.8) | 127 | Derivative bounds in the transition regions and periodic gluing | [`Collar.Matching.patch`](Tidal/Collar/Patch.lean#L35), [`Collar.unweight`](Tidal/Collar/Patch.lean#L60), [`Tiling.prescribe`](Tidal/Tiling/Actual.lean#L44) |
| (9.9) | 127 | Integral bounds for the normalized radial energy | [`ArealCost.integral`](Tidal/ArealCost/Integral.lean#L30), [`ArealCost.area`](Tidal/ArealCost/Integral.lean#L62), [`Exposure.bounded`](Tidal/Exposure/Charge.lean#L77) |
| (9.10) | 127 | Linear bound on the integrated growth in the variational equations | [`Exposure.linear`](Tidal/Exposure/Pointwise.lean#L15), [`Exposure.Strip.integral`](Tidal/Exposure/Total.lean#L34) |
| (9.11) | 127 | Spatial derivative estimates for the background | [`Meridian.wave`](Tidal/Meridian/Wave.lean#L24), [`Meridian.gradient`](Tidal/Meridian/Gradient.lean#L19), [`Meridian.reference`](Tidal/Meridian/Gradient.lean#L55) |
| (9.12) | 128 | Backward comparison along characteristics | [`Barrier.propagate`](Tidal/Barrier/Return.lean#L49), [`Evolve.compare`](Tidal/Evolve/Return.lean#L37) |
| (9.13) | 128 | Order of contact needed for the return to the initial slice | [`Barrier.choose`](Tidal/Barrier/Order.lean#L21), [`Exposure.choose`](Tidal/Exposure/Total.lean#L51), [`Tiling.floor_width`](Tidal/Tiling/Scale.lean#L62) |
| (9.14) | 128 | Uniform closeness in the original field variables | [`Moor.return_strip`](Tidal/Moor/Sequence.lean#L50), [`Recover.recovery`](Tidal/Recover/Family.lean#L41) |
| (9.15) | 129 | Compactness for bounded launch momenta | [`Impulse.compact`](Tidal/Impulse/Compact.lean#L50), [`Impulse.drift`](Tidal/Impulse/Drift.lean#L32) |

### Section 10

**Discussion**

| Item | Page | Mathematical content | Selected theorems |
| --- | ---: | --- | --- |
| (10.1) | 133 | Tail probability for a large value of the speciality index | [`Ranks.excursion_prob`](Tidal/Ranks/Calibration.lean#L175), [`Ranks.cubic`](Tidal/Ranks/Calibration.lean#L115), [`Ranks.one_third`](Tidal/Ranks/Calibration.lean#L143) |
